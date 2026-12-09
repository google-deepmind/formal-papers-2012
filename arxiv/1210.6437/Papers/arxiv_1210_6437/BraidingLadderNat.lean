/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingTensor
public import Papers.arxiv_1210_6437.QuantumSkewHoweLadder
public import Papers.arxiv_1210_6437.SpiderPadding

import Mathlib.Tactic.Linarith

/-!
# Naturality of Tensor-Product Braiding for Ladder Operators and `0`/`n`-Padding

Proves that `fundTensorBraidRight` and `fundTensorBraidOne` commute with:
1. Single-rung adjacent ladder operators `repTensorLadderE` and `repTensorLadderF` (when the source
   entry being decremented is at least `1`).
2. `0`- and `n`-strand left-padding isomorphisms `repPad0nIso` (when `(v : K) ^ n = q`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section MonoidalLadderHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Polymorphic helper for left-naturality of a 2-strand braiding across a `repLadderE`-shaped
composite `(Δ ▷ B) ≫ α ≫ (A' ◁ M)`. -/
private theorem monoidal_ladderE_braid_left {A A' S B BS C₀ : C}
    (Δ : A ⟶ A' ⊗ S) (M : S ⊗ B ⟶ BS)
    (bAC : A ⊗ C₀ ⟶ C₀ ⊗ A) (bA'C : A' ⊗ C₀ ⟶ C₀ ⊗ A') (bSC : S ⊗ C₀ ⟶ C₀ ⊗ S)
    (bBC : B ⊗ C₀ ⟶ C₀ ⊗ B) (bBSC : BS ⊗ C₀ ⟶ C₀ ⊗ BS)
    (hΔ : (Δ ▷ C₀) ≫ (α_ A' S C₀).hom ≫ (A' ◁ bSC) ≫ (α_ A' C₀ S).inv ≫
        (bA'C ▷ S) ≫ (α_ C₀ A' S).hom = bAC ≫ (C₀ ◁ Δ))
    (hM : (M ▷ C₀) ≫ bBSC = (α_ S B C₀).hom ≫ (S ◁ bBC) ≫ (α_ S C₀ B).inv ≫
        (bSC ▷ B) ≫ (α_ C₀ S B).hom ≫ (C₀ ◁ M)) :
    (((Δ ▷ B) ≫ (α_ A' S B).hom ≫ (A' ◁ M)) ▷ C₀) ≫
      (α_ A' BS C₀).hom ≫ (A' ◁ bBSC) ≫ (α_ A' C₀ BS).inv ≫ (bA'C ▷ BS) ≫ (α_ C₀ A' BS).hom =
    (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫
      (C₀ ◁ ((Δ ▷ B) ≫ (α_ A' S B).hom ≫ (A' ◁ M))) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  -- Push `M` through `bBSC` and then past `bA'C` on the LHS
  have hL : ((A' ◁ M) ▷ C₀) ≫ (α_ A' BS C₀).hom ≫ (A' ◁ bBSC) ≫ (α_ A' C₀ BS).inv ≫
      (bA'C ▷ BS) ≫ (α_ C₀ A' BS).hom =
      (α_ A' (S ⊗ B) C₀).hom ≫
      (A' ◁ ((α_ S B C₀).hom ≫ (S ◁ bBC) ≫ (α_ S C₀ B).inv ≫ (bSC ▷ B) ≫ (α_ C₀ S B).hom)) ≫
      (α_ A' C₀ (S ⊗ B)).inv ≫ (bA'C ▷ (S ⊗ B)) ≫ (α_ C₀ A' (S ⊗ B)).hom ≫
      (C₀ ◁ (A' ◁ M)) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hM]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  rw [hL]
  -- Push `Δ` left past `bAC` and `bBC` on the RHS
  have hR : (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫
      (C₀ ◁ (Δ ▷ B)) =
      ((Δ ▷ B) ▷ C₀) ≫ (α_ (A' ⊗ S) B C₀).hom ≫ ((A' ⊗ S) ◁ bBC) ≫ (α_ (A' ⊗ S) C₀ B).inv ≫
      (((α_ A' S C₀).hom ≫ (A' ◁ bSC) ≫ (α_ A' C₀ S).inv ≫ (bA'C ▷ S) ≫ (α_ C₀ A' S).hom) ▷ B) ≫
      (α_ C₀ (A' ⊗ S) B).hom := by
    have h1 : (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫ (C₀ ◁ (Δ ▷ B)) =
        ((Δ ▷ C₀) ▷ B) ≫
        (((α_ A' S C₀).hom ≫ (A' ◁ bSC) ≫ (α_ A' C₀ S).inv ≫ (bA'C ▷ S) ≫ (α_ C₀ A' S).hom) ▷ B) ≫
        (α_ C₀ (A' ⊗ S) B).hom := by
      rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ← hΔ]
      simp only [comp_whiskerRight, Category.assoc]
    have h1' := congrArg (fun φ ↦ (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ φ) h1
    rw [h1']
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc]
  have hR' := congrArg (· ≫ (C₀ ◁ (α_ A' S B).hom) ≫ (C₀ ◁ (A' ◁ M))) hR
  simp only [Category.assoc] at hR'
  rw [hR']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  congr 1
  -- Pure associator coherence for `bBC`, `bSC`, `bA'C`
  have h4 : ((α_ A' S B).hom ▷ C₀) ≫ (α_ A' (S ⊗ B) C₀).hom ≫ (A' ◁ (α_ S B C₀).hom) ≫
      (A' ◁ (S ◁ bBC)) =
      (α_ (A' ⊗ S) B C₀).hom ≫ ((A' ⊗ S) ◁ bBC) ≫ (α_ A' S (C₀ ⊗ B)).hom := by
    rw [associator_naturality_right, ← Category.assoc ((α_ A' S B).hom ▷ C₀),
      ← Category.assoc _ (A' ◁ (α_ S B C₀).hom), ← Category.assoc (α_ (A' ⊗ S) B C₀).hom]
    congr 1; monoidal_coherence
  have h5 : (α_ A' S (C₀ ⊗ B)).hom ≫ (A' ◁ (α_ S C₀ B).inv) ≫ (A' ◁ (bSC ▷ B)) =
      (α_ (A' ⊗ S) C₀ B).inv ≫ ((α_ A' S C₀).hom ▷ B) ≫ ((A' ◁ bSC) ▷ B) ≫
        (α_ A' (C₀ ⊗ S) B).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ A' S (C₀ ⊗ B)).hom,
      ← Category.assoc (α_ (A' ⊗ S) C₀ B).inv, ← Category.assoc _ (α_ A' (S ⊗ C₀) B).hom]
    congr 1; monoidal_coherence
  have h6 : (α_ A' (C₀ ⊗ S) B).hom ≫ (A' ◁ (α_ C₀ S B).hom) ≫ (α_ A' C₀ (S ⊗ B)).inv ≫
      (bA'C ▷ (S ⊗ B)) ≫ (α_ C₀ A' (S ⊗ B)).hom =
      ((α_ A' C₀ S).inv ▷ B) ≫ ((bA'C ▷ S) ▷ B) ≫ ((α_ C₀ A' S).hom ▷ B) ≫
        (α_ C₀ (A' ⊗ S) B).hom ≫ (C₀ ◁ (α_ A' S B).hom) := by
    have ha : (α_ A' (C₀ ⊗ S) B).hom ≫ (A' ◁ (α_ C₀ S B).hom) ≫ (α_ A' C₀ (S ⊗ B)).inv ≫
        (bA'C ▷ (S ⊗ B)) =
        ((α_ A' C₀ S).inv ▷ B) ≫ ((bA'C ▷ S) ▷ B) ≫ (α_ (C₀ ⊗ A') S B).hom := by
      rw [associator_naturality_left, ← Category.assoc (α_ A' (C₀ ⊗ S) B).hom,
        ← Category.assoc _ (α_ A' C₀ (S ⊗ B)).inv, ← Category.assoc ((α_ A' C₀ S).inv ▷ B)]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (α_ C₀ A' (S ⊗ B)).hom) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1; monoidal_coherence
  calc _ = (((α_ A' S B).hom ▷ C₀) ≫ (α_ A' (S ⊗ B) C₀).hom ≫ (A' ◁ (α_ S B C₀).hom) ≫
            (A' ◁ (S ◁ bBC))) ≫
          (A' ◁ (α_ S C₀ B).inv) ≫ (A' ◁ (bSC ▷ B)) ≫ (A' ◁ (α_ C₀ S B).hom) ≫
          (α_ A' C₀ (S ⊗ B)).inv ≫ (bA'C ▷ (S ⊗ B)) ≫ (α_ C₀ A' (S ⊗ B)).hom ≫
          (C₀ ◁ (A' ◁ M)) := by simp only [Category.assoc]
    _ = (α_ (A' ⊗ S) B C₀).hom ≫ ((A' ⊗ S) ◁ bBC) ≫
          ((α_ A' S (C₀ ⊗ B)).hom ≫ (A' ◁ (α_ S C₀ B).inv) ≫ (A' ◁ (bSC ▷ B))) ≫
          (A' ◁ (α_ C₀ S B).hom) ≫ (α_ A' C₀ (S ⊗ B)).inv ≫ (bA'C ▷ (S ⊗ B)) ≫
          (α_ C₀ A' (S ⊗ B)).hom ≫ (C₀ ◁ (A' ◁ M)) := by
        rw [h4]; simp only [Category.assoc]
    _ = (α_ (A' ⊗ S) B C₀).hom ≫ ((A' ⊗ S) ◁ bBC) ≫ (α_ (A' ⊗ S) C₀ B).inv ≫
          ((α_ A' S C₀).hom ▷ B) ≫ ((A' ◁ bSC) ▷ B) ≫
          ((α_ A' (C₀ ⊗ S) B).hom ≫ (A' ◁ (α_ C₀ S B).hom) ≫ (α_ A' C₀ (S ⊗ B)).inv ≫
            (bA'C ▷ (S ⊗ B)) ≫ (α_ C₀ A' (S ⊗ B)).hom) ≫
          (C₀ ◁ (A' ◁ M)) := by
        rw [h5]; simp only [Category.assoc]
    _ = _ := by rw [h6]; simp only [Category.assoc]

/-- Polymorphic helper for left-naturality of a 2-strand braiding across a `repLadderF`-shaped
composite `(A ◁ Δ) ≫ α⁻¹ ≫ (M ▷ B')`. -/
private theorem monoidal_ladderF_braid_left {A R B B' AR C₀ : C}
    (Δ : B ⟶ R ⊗ B') (M : A ⊗ R ⟶ AR)
    (bAC : A ⊗ C₀ ⟶ C₀ ⊗ A) (bRC : R ⊗ C₀ ⟶ C₀ ⊗ R) (bBC : B ⊗ C₀ ⟶ C₀ ⊗ B)
    (bB'C : B' ⊗ C₀ ⟶ C₀ ⊗ B') (bARC : AR ⊗ C₀ ⟶ C₀ ⊗ AR)
    (hΔ : (Δ ▷ C₀) ≫ (α_ R B' C₀).hom ≫ (R ◁ bB'C) ≫ (α_ R C₀ B').inv ≫
        (bRC ▷ B') ≫ (α_ C₀ R B').hom = bBC ≫ (C₀ ◁ Δ))
    (hM : (M ▷ C₀) ≫ bARC = (α_ A R C₀).hom ≫ (A ◁ bRC) ≫ (α_ A C₀ R).inv ≫
        (bAC ▷ R) ≫ (α_ C₀ A R).hom ≫ (C₀ ◁ M)) :
    (((A ◁ Δ) ≫ (α_ A R B').inv ≫ (M ▷ B')) ▷ C₀) ≫
      (α_ AR B' C₀).hom ≫ (AR ◁ bB'C) ≫ (α_ AR C₀ B').inv ≫ (bARC ▷ B') ≫ (α_ C₀ AR B').hom =
    (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫
      (C₀ ◁ ((A ◁ Δ) ≫ (α_ A R B').inv ≫ (M ▷ B'))) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hL : ((M ▷ B') ▷ C₀) ≫ (α_ AR B' C₀).hom ≫ (AR ◁ bB'C) ≫ (α_ AR C₀ B').inv ≫
      (bARC ▷ B') ≫ (α_ C₀ AR B').hom =
      (α_ (A ⊗ R) B' C₀).hom ≫ ((A ⊗ R) ◁ bB'C) ≫ (α_ (A ⊗ R) C₀ B').inv ≫
      (((α_ A R C₀).hom ≫ (A ◁ bRC) ≫ (α_ A C₀ R).inv ≫ (bAC ▷ R) ≫ (α_ C₀ A R).hom) ▷ B') ≫
      (α_ C₀ (A ⊗ R) B').hom ≫ (C₀ ◁ (M ▷ B')) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hM]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle]
  rw [hL]
  have hR : (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫
      (C₀ ◁ (A ◁ Δ)) =
      ((A ◁ Δ) ▷ C₀) ≫ (α_ A (R ⊗ B') C₀).hom ≫
      (A ◁ ((α_ R B' C₀).hom ≫ (R ◁ bB'C) ≫ (α_ R C₀ B').inv ≫ (bRC ▷ B') ≫ (α_ C₀ R B').hom)) ≫
      (α_ A C₀ (R ⊗ B')).inv ≫ (bAC ▷ (R ⊗ B')) ≫ (α_ C₀ A (R ⊗ B')).hom := by
    have h1 : (bAC ▷ B) ≫ (α_ C₀ A B).hom ≫ (C₀ ◁ (A ◁ Δ)) =
        ((A ⊗ C₀) ◁ Δ) ≫ (bAC ▷ (R ⊗ B')) ≫ (α_ C₀ A (R ⊗ B')).hom := by
      rw [← associator_naturality_right, ← whisker_exchange_assoc]
    have h1' := congrArg (fun φ ↦ (α_ A B C₀).hom ≫ (A ◁ bBC) ≫ (α_ A C₀ B).inv ≫ φ) h1
    rw [h1', ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← hΔ]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_middle_assoc]
  have hR' := congrArg (· ≫ (C₀ ◁ (α_ A R B').inv) ≫ (C₀ ◁ (M ▷ B'))) hR
  simp only [Category.assoc] at hR'
  rw [hR']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  congr 1
  have h4 : ((α_ A R B').inv ▷ C₀) ≫ (α_ (A ⊗ R) B' C₀).hom ≫ ((A ⊗ R) ◁ bB'C) =
      (α_ A (R ⊗ B') C₀).hom ≫ (A ◁ (α_ R B' C₀).hom) ≫ (A ◁ (R ◁ bB'C)) ≫
        (α_ A R (C₀ ⊗ B')).inv := by
    rw [associator_inv_naturality_right, ← Category.assoc ((α_ A R B').inv ▷ C₀),
      ← Category.assoc (α_ A (R ⊗ B') C₀).hom, ← Category.assoc _ (α_ A R (B' ⊗ C₀)).inv]
    congr 1; monoidal_coherence
  have h5 : (α_ A R (C₀ ⊗ B')).inv ≫ (α_ (A ⊗ R) C₀ B').inv ≫ ((α_ A R C₀).hom ▷ B') ≫
      ((A ◁ bRC) ▷ B') =
      (A ◁ (α_ R C₀ B').inv) ≫ (A ◁ (bRC ▷ B')) ≫ (α_ A (C₀ ⊗ R) B').inv := by
    rw [associator_inv_naturality_middle, ← Category.assoc (α_ A R (C₀ ⊗ B')).inv,
      ← Category.assoc _ ((α_ A R C₀).hom ▷ B'), ← Category.assoc (A ◁ (α_ R C₀ B').inv)]
    congr 1; monoidal_coherence
  have h6 : (α_ A (C₀ ⊗ R) B').inv ≫ ((α_ A C₀ R).inv ▷ B') ≫ ((bAC ▷ R) ▷ B') ≫
      ((α_ C₀ A R).hom ▷ B') ≫ (α_ C₀ (A ⊗ R) B').hom =
      (A ◁ (α_ C₀ R B').hom) ≫ (α_ A C₀ (R ⊗ B')).inv ≫ (bAC ▷ (R ⊗ B')) ≫
        (α_ C₀ A (R ⊗ B')).hom ≫ (C₀ ◁ (α_ A R B').inv) := by
    have ha : (α_ A (C₀ ⊗ R) B').inv ≫ ((α_ A C₀ R).inv ▷ B') ≫ ((bAC ▷ R) ▷ B') =
        (A ◁ (α_ C₀ R B').hom) ≫ (α_ A C₀ (R ⊗ B')).inv ≫ (bAC ▷ (R ⊗ B')) ≫
          (α_ (C₀ ⊗ A) R B').inv := by
      rw [associator_inv_naturality_left, ← Category.assoc (α_ A (C₀ ⊗ R) B').inv,
        ← Category.assoc (A ◁ (α_ C₀ R B').hom), ← Category.assoc _ (α_ (A ⊗ C₀) R B').inv]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ ((α_ C₀ A R).hom ▷ B') ≫ (α_ C₀ (A ⊗ R) B').hom) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1; congr 1; monoidal_coherence
  calc _ = (((α_ A R B').inv ▷ C₀) ≫ (α_ (A ⊗ R) B' C₀).hom ≫ ((A ⊗ R) ◁ bB'C)) ≫
          (α_ (A ⊗ R) C₀ B').inv ≫ ((α_ A R C₀).hom ▷ B') ≫ ((A ◁ bRC) ▷ B') ≫
          ((α_ A C₀ R).inv ▷ B') ≫ ((bAC ▷ R) ▷ B') ≫ ((α_ C₀ A R).hom ▷ B') ≫
          (α_ C₀ (A ⊗ R) B').hom ≫ (C₀ ◁ (M ▷ B')) := by simp only [Category.assoc]
    _ = (α_ A (R ⊗ B') C₀).hom ≫ (A ◁ (α_ R B' C₀).hom) ≫ (A ◁ (R ◁ bB'C)) ≫
          ((α_ A R (C₀ ⊗ B')).inv ≫ (α_ (A ⊗ R) C₀ B').inv ≫ ((α_ A R C₀).hom ▷ B') ≫
            ((A ◁ bRC) ▷ B')) ≫
          ((α_ A C₀ R).inv ▷ B') ≫ ((bAC ▷ R) ▷ B') ≫ ((α_ C₀ A R).hom ▷ B') ≫
          (α_ C₀ (A ⊗ R) B').hom ≫ (C₀ ◁ (M ▷ B')) := by
        rw [h4]; simp only [Category.assoc]
    _ = (α_ A (R ⊗ B') C₀).hom ≫ (A ◁ (α_ R B' C₀).hom) ≫ (A ◁ (R ◁ bB'C)) ≫
          (A ◁ (α_ R C₀ B').inv) ≫ (A ◁ (bRC ▷ B')) ≫
          ((α_ A (C₀ ⊗ R) B').inv ≫ ((α_ A C₀ R).inv ▷ B') ≫ ((bAC ▷ R) ▷ B') ≫
            ((α_ C₀ A R).hom ▷ B') ≫ (α_ C₀ (A ⊗ R) B').hom) ≫
          (C₀ ◁ (M ▷ B')) := by
        rw [h5]; simp only [Category.assoc]
    _ = _ := by rw [h6]; simp only [Category.assoc]

/-- Polymorphic helper for right-naturality of a 2-strand braiding across a `repLadderE`-shaped
composite `(Δ ▷ B) ≫ α ≫ (A' ◁ M)`. -/
private theorem monoidal_ladderE_braid_right {C₀ A A' S B BS : C}
    (Δ : A ⟶ A' ⊗ S) (M : S ⊗ B ⟶ BS)
    (bCA : C₀ ⊗ A ⟶ A ⊗ C₀) (bCA' : C₀ ⊗ A' ⟶ A' ⊗ C₀) (bCS : C₀ ⊗ S ⟶ S ⊗ C₀)
    (bCB : C₀ ⊗ B ⟶ B ⊗ C₀) (bCBS : C₀ ⊗ BS ⟶ BS ⊗ C₀)
    (hΔ : (C₀ ◁ Δ) ≫ (α_ C₀ A' S).inv ≫ (bCA' ▷ S) ≫ (α_ A' C₀ S).hom ≫
        (A' ◁ bCS) ≫ (α_ A' S C₀).inv = bCA ≫ (Δ ▷ C₀))
    (hM : (C₀ ◁ M) ≫ bCBS = (α_ C₀ S B).inv ≫ (bCS ▷ B) ≫ (α_ S C₀ B).hom ≫
        (S ◁ bCB) ≫ (α_ S B C₀).inv ≫ (M ▷ C₀)) :
    (C₀ ◁ ((Δ ▷ B) ≫ (α_ A' S B).hom ≫ (A' ◁ M))) ≫
      (α_ C₀ A' BS).inv ≫ (bCA' ▷ BS) ≫ (α_ A' C₀ BS).hom ≫ (A' ◁ bCBS) ≫ (α_ A' BS C₀).inv =
    (α_ C₀ A B).inv ≫ (bCA ▷ B) ≫ (α_ A C₀ B).hom ≫ (A ◁ bCB) ≫ (α_ A B C₀).inv ≫
      (((Δ ▷ B) ≫ (α_ A' S B).hom ≫ (A' ◁ M)) ▷ C₀) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hL : (C₀ ◁ (A' ◁ M)) ≫ (α_ C₀ A' BS).inv ≫ (bCA' ▷ BS) ≫ (α_ A' C₀ BS).hom ≫
      (A' ◁ bCBS) ≫ (α_ A' BS C₀).inv =
      (α_ C₀ A' (S ⊗ B)).inv ≫ (bCA' ▷ (S ⊗ B)) ≫ (α_ A' C₀ (S ⊗ B)).hom ≫
      (A' ◁ ((α_ C₀ S B).inv ≫ (bCS ▷ B) ≫ (α_ S C₀ B).hom ≫ (S ◁ bCB) ≫ (α_ S B C₀).inv)) ≫
      (α_ A' (S ⊗ B) C₀).inv ≫ ((A' ◁ M) ▷ C₀) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hM]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle]
  rw [hL]
  have hR : (α_ C₀ A B).inv ≫ (bCA ▷ B) ≫ (α_ A C₀ B).hom ≫ (A ◁ bCB) ≫ (α_ A B C₀).inv ≫
      ((Δ ▷ B) ▷ C₀) =
      (C₀ ◁ (Δ ▷ B)) ≫ (α_ C₀ (A' ⊗ S) B).inv ≫
      (((α_ C₀ A' S).inv ≫ (bCA' ▷ S) ≫ (α_ A' C₀ S).hom ≫ (A' ◁ bCS) ≫ (α_ A' S C₀).inv) ▷ B) ≫
      (α_ (A' ⊗ S) C₀ B).hom ≫ ((A' ⊗ S) ◁ bCB) ≫ (α_ (A' ⊗ S) B C₀).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ← hΔ]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_middle_assoc]
  have hR' := congrArg (· ≫ ((α_ A' S B).hom ▷ C₀) ≫ ((A' ◁ M) ▷ C₀)) hR
  simp only [Category.assoc] at hR'
  rw [hR']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  congr 1
  have h1 : (C₀ ◁ (α_ A' S B).hom) ≫ (α_ C₀ A' (S ⊗ B)).inv ≫ (bCA' ▷ (S ⊗ B)) =
      (α_ C₀ (A' ⊗ S) B).inv ≫ ((α_ C₀ A' S).inv ▷ B) ≫ ((bCA' ▷ S) ▷ B) ≫
        (α_ (A' ⊗ C₀) S B).hom := by
    rw [associator_naturality_left, ← Category.assoc (C₀ ◁ (α_ A' S B).hom),
      ← Category.assoc (α_ C₀ (A' ⊗ S) B).inv, ← Category.assoc _ (α_ (C₀ ⊗ A') S B).hom]
    congr 1; monoidal_coherence
  have h2 : (α_ (A' ⊗ C₀) S B).hom ≫ (α_ A' C₀ (S ⊗ B)).hom ≫ (A' ◁ (α_ C₀ S B).inv) ≫
      (A' ◁ (bCS ▷ B)) =
      ((α_ A' C₀ S).hom ▷ B) ≫ ((A' ◁ bCS) ▷ B) ≫ (α_ A' (S ⊗ C₀) B).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ (A' ⊗ C₀) S B).hom,
      ← Category.assoc _ (A' ◁ (α_ C₀ S B).inv), ← Category.assoc ((α_ A' C₀ S).hom ▷ B)]
    congr 1; monoidal_coherence
  have h3 : (α_ A' (S ⊗ C₀) B).hom ≫ (A' ◁ (α_ S C₀ B).hom) ≫ (A' ◁ (S ◁ bCB)) ≫
      (A' ◁ (α_ S B C₀).inv) ≫ (α_ A' (S ⊗ B) C₀).inv =
      ((α_ A' S C₀).inv ▷ B) ≫ (α_ (A' ⊗ S) C₀ B).hom ≫ ((A' ⊗ S) ◁ bCB) ≫
        (α_ (A' ⊗ S) B C₀).inv ≫ ((α_ A' S B).hom ▷ C₀) := by
    have ha : (α_ A' (S ⊗ C₀) B).hom ≫ (A' ◁ (α_ S C₀ B).hom) ≫ (A' ◁ (S ◁ bCB)) =
        ((α_ A' S C₀).inv ▷ B) ≫ (α_ (A' ⊗ S) C₀ B).hom ≫ ((A' ⊗ S) ◁ bCB) ≫
          (α_ A' S (B ⊗ C₀)).hom := by
      rw [associator_naturality_right, ← Category.assoc (α_ A' (S ⊗ C₀) B).hom,
        ← Category.assoc ((α_ A' S C₀).inv ▷ B), ← Category.assoc _ (α_ A' S (C₀ ⊗ B)).hom]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (A' ◁ (α_ S B C₀).inv) ≫ (α_ A' (S ⊗ B) C₀).inv) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1; congr 1; monoidal_coherence
  calc _ = ((C₀ ◁ (α_ A' S B).hom) ≫ (α_ C₀ A' (S ⊗ B)).inv ≫ (bCA' ▷ (S ⊗ B))) ≫
          (α_ A' C₀ (S ⊗ B)).hom ≫ (A' ◁ (α_ C₀ S B).inv) ≫ (A' ◁ (bCS ▷ B)) ≫
          (A' ◁ (α_ S C₀ B).hom) ≫ (A' ◁ (S ◁ bCB)) ≫ (A' ◁ (α_ S B C₀).inv) ≫
          (α_ A' (S ⊗ B) C₀).inv ≫ ((A' ◁ M) ▷ C₀) := by simp only [Category.assoc]
    _ = (α_ C₀ (A' ⊗ S) B).inv ≫ ((α_ C₀ A' S).inv ▷ B) ≫ ((bCA' ▷ S) ▷ B) ≫
          ((α_ (A' ⊗ C₀) S B).hom ≫ (α_ A' C₀ (S ⊗ B)).hom ≫ (A' ◁ (α_ C₀ S B).inv) ≫
            (A' ◁ (bCS ▷ B))) ≫
          (A' ◁ (α_ S C₀ B).hom) ≫ (A' ◁ (S ◁ bCB)) ≫ (A' ◁ (α_ S B C₀).inv) ≫
          (α_ A' (S ⊗ B) C₀).inv ≫ ((A' ◁ M) ▷ C₀) := by
        rw [h1]; simp only [Category.assoc]
    _ = (α_ C₀ (A' ⊗ S) B).inv ≫ ((α_ C₀ A' S).inv ▷ B) ≫ ((bCA' ▷ S) ▷ B) ≫
          ((α_ A' C₀ S).hom ▷ B) ≫ ((A' ◁ bCS) ▷ B) ≫
          ((α_ A' (S ⊗ C₀) B).hom ≫ (A' ◁ (α_ S C₀ B).hom) ≫ (A' ◁ (S ◁ bCB)) ≫
            (A' ◁ (α_ S B C₀).inv) ≫ (α_ A' (S ⊗ B) C₀).inv) ≫
          ((A' ◁ M) ▷ C₀) := by
        rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

/-- Polymorphic helper for right-naturality of a 2-strand braiding across a `repLadderF`-shaped
composite `(A ◁ Δ) ≫ α⁻¹ ≫ (M ▷ B')`. -/
private theorem monoidal_ladderF_braid_right {C₀ A R B B' AR : C}
    (Δ : B ⟶ R ⊗ B') (M : A ⊗ R ⟶ AR)
    (bCA : C₀ ⊗ A ⟶ A ⊗ C₀) (bCR : C₀ ⊗ R ⟶ R ⊗ C₀) (bCB : C₀ ⊗ B ⟶ B ⊗ C₀)
    (bCB' : C₀ ⊗ B' ⟶ B' ⊗ C₀) (bCAR : C₀ ⊗ AR ⟶ AR ⊗ C₀)
    (hΔ : (C₀ ◁ Δ) ≫ (α_ C₀ R B').inv ≫ (bCR ▷ B') ≫ (α_ R C₀ B').hom ≫
        (R ◁ bCB') ≫ (α_ R B' C₀).inv = bCB ≫ (Δ ▷ C₀))
    (hM : (C₀ ◁ M) ≫ bCAR = (α_ C₀ A R).inv ≫ (bCA ▷ R) ≫ (α_ A C₀ R).hom ≫
        (A ◁ bCR) ≫ (α_ A R C₀).inv ≫ (M ▷ C₀)) :
    (C₀ ◁ ((A ◁ Δ) ≫ (α_ A R B').inv ≫ (M ▷ B'))) ≫
      (α_ C₀ AR B').inv ≫ (bCAR ▷ B') ≫ (α_ AR C₀ B').hom ≫ (AR ◁ bCB') ≫ (α_ AR B' C₀).inv =
    (α_ C₀ A B).inv ≫ (bCA ▷ B) ≫ (α_ A C₀ B).hom ≫ (A ◁ bCB) ≫ (α_ A B C₀).inv ≫
      (((A ◁ Δ) ≫ (α_ A R B').inv ≫ (M ▷ B')) ▷ C₀) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hL : (C₀ ◁ (M ▷ B')) ≫ (α_ C₀ AR B').inv ≫ (bCAR ▷ B') ≫ (α_ AR C₀ B').hom ≫
      (AR ◁ bCB') ≫ (α_ AR B' C₀).inv =
      (α_ C₀ (A ⊗ R) B').inv ≫
      (((α_ C₀ A R).inv ≫ (bCA ▷ R) ≫ (α_ A C₀ R).hom ≫ (A ◁ bCR) ≫ (α_ A R C₀).inv) ▷ B') ≫
      (α_ (A ⊗ R) C₀ B').hom ≫ ((A ⊗ R) ◁ bCB') ≫ (α_ (A ⊗ R) B' C₀).inv ≫
      ((M ▷ B') ▷ C₀) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hM]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  rw [hL]
  have hR : (α_ C₀ A B).inv ≫ (bCA ▷ B) ≫ (α_ A C₀ B).hom ≫ (A ◁ bCB) ≫ (α_ A B C₀).inv ≫
      ((A ◁ Δ) ▷ C₀) =
      (C₀ ◁ (A ◁ Δ)) ≫ (α_ C₀ A (R ⊗ B')).inv ≫ (bCA ▷ (R ⊗ B')) ≫ (α_ A C₀ (R ⊗ B')).hom ≫
      (A ◁ ((α_ C₀ R B').inv ≫ (bCR ▷ B') ≫ (α_ R C₀ B').hom ≫ (R ◁ bCB') ≫ (α_ R B' C₀).inv)) ≫
      (α_ A (R ⊗ B') C₀).inv := by
    rw [← associator_inv_naturality_middle, ← whiskerLeft_comp_assoc, ← hΔ]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc]
  have hR' := congrArg (· ≫ ((α_ A R B').inv ▷ C₀) ≫ ((M ▷ B') ▷ C₀)) hR
  simp only [Category.assoc] at hR'
  rw [hR']
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  congr 1
  have h1 : (C₀ ◁ (α_ A R B').inv) ≫ (α_ C₀ (A ⊗ R) B').inv ≫ ((α_ C₀ A R).inv ▷ B') ≫
      ((bCA ▷ R) ▷ B') =
      (α_ C₀ A (R ⊗ B')).inv ≫ (bCA ▷ (R ⊗ B')) ≫ (α_ (A ⊗ C₀) R B').inv := by
    rw [associator_inv_naturality_left, ← Category.assoc (C₀ ◁ (α_ A R B').inv),
      ← Category.assoc _ ((α_ C₀ A R).inv ▷ B'), ← Category.assoc (α_ C₀ A (R ⊗ B')).inv]
    congr 1; monoidal_coherence
  have h2 : (α_ (A ⊗ C₀) R B').inv ≫ ((α_ A C₀ R).hom ▷ B') ≫ ((A ◁ bCR) ▷ B') =
      (α_ A C₀ (R ⊗ B')).hom ≫ (A ◁ (α_ C₀ R B').inv) ≫ (A ◁ (bCR ▷ B')) ≫
        (α_ A (R ⊗ C₀) B').inv := by
    rw [associator_inv_naturality_middle, ← Category.assoc (α_ (A ⊗ C₀) R B').inv,
      ← Category.assoc (α_ A C₀ (R ⊗ B')).hom, ← Category.assoc _ (α_ A (C₀ ⊗ R) B').inv]
    congr 1; monoidal_coherence
  have h3 : (α_ A (R ⊗ C₀) B').inv ≫ ((α_ A R C₀).inv ▷ B') ≫ (α_ (A ⊗ R) C₀ B').hom ≫
      ((A ⊗ R) ◁ bCB') ≫ (α_ (A ⊗ R) B' C₀).inv =
      (A ◁ (α_ R C₀ B').hom) ≫ (A ◁ (R ◁ bCB')) ≫ (A ◁ (α_ R B' C₀).inv) ≫
        (α_ A (R ⊗ B') C₀).inv ≫ ((α_ A R B').inv ▷ C₀) := by
    have ha : (α_ A (R ⊗ C₀) B').inv ≫ ((α_ A R C₀).inv ▷ B') ≫ (α_ (A ⊗ R) C₀ B').hom ≫
        ((A ⊗ R) ◁ bCB') =
        (A ◁ (α_ R C₀ B').hom) ≫ (A ◁ (R ◁ bCB')) ≫ (α_ A R (B' ⊗ C₀)).inv := by
      rw [associator_inv_naturality_right, ← Category.assoc (α_ A (R ⊗ C₀) B').inv,
        ← Category.assoc _ (α_ (A ⊗ R) C₀ B').hom, ← Category.assoc (A ◁ (α_ R C₀ B').hom)]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (α_ (A ⊗ R) B' C₀).inv) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1; monoidal_coherence
  calc _ = ((C₀ ◁ (α_ A R B').inv) ≫ (α_ C₀ (A ⊗ R) B').inv ≫ ((α_ C₀ A R).inv ▷ B') ≫
            ((bCA ▷ R) ▷ B')) ≫
          ((α_ A C₀ R).hom ▷ B') ≫ ((A ◁ bCR) ▷ B') ≫ ((α_ A R C₀).inv ▷ B') ≫
          (α_ (A ⊗ R) C₀ B').hom ≫ ((A ⊗ R) ◁ bCB') ≫ (α_ (A ⊗ R) B' C₀).inv ≫
          ((M ▷ B') ▷ C₀) := by simp only [Category.assoc]
    _ = (α_ C₀ A (R ⊗ B')).inv ≫ (bCA ▷ (R ⊗ B')) ≫
          ((α_ (A ⊗ C₀) R B').inv ≫ ((α_ A C₀ R).hom ▷ B') ≫ ((A ◁ bCR) ▷ B')) ≫
          ((α_ A R C₀).inv ▷ B') ≫ (α_ (A ⊗ R) C₀ B').hom ≫ ((A ⊗ R) ◁ bCB') ≫
          (α_ (A ⊗ R) B' C₀).inv ≫ ((M ▷ B') ▷ C₀) := by
        rw [h1]; simp only [Category.assoc]
    _ = (α_ C₀ A (R ⊗ B')).inv ≫ (bCA ▷ (R ⊗ B')) ≫ (α_ A C₀ (R ⊗ B')).hom ≫
          (A ◁ (α_ C₀ R B').inv) ≫ (A ◁ (bCR ▷ B')) ≫
          ((α_ A (R ⊗ C₀) B').inv ≫ ((α_ A R C₀).inv ▷ B') ≫ (α_ (A ⊗ R) C₀ B').hom ≫
            ((A ⊗ R) ◁ bCB') ≫ (α_ (A ⊗ R) B' C₀).inv) ≫
          ((M ▷ B') ▷ C₀) := by
        rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]; simp only [Category.assoc]

/-- Polymorphic helper factoring a right-braiding past `X ⊗ (Y ⊗ T)` through `(X ⊗ Y) ⊗ T`. -/
private theorem monoidal_braidRight_head2_factor {X Y T C₀ : C}
    (bX : X ⊗ C₀ ⟶ C₀ ⊗ X) (bY : Y ⊗ C₀ ⟶ C₀ ⊗ Y) (bT : T ⊗ C₀ ⟶ C₀ ⊗ T) :
    (α_ X (Y ⊗ T) C₀).hom ≫
      (X ◁ ((α_ Y T C₀).hom ≫ (Y ◁ bT) ≫ (α_ Y C₀ T).inv ≫ (bY ▷ T) ≫ (α_ C₀ Y T).hom)) ≫
      (α_ X C₀ (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) ≫ (α_ C₀ X (Y ⊗ T)).hom =
    ((α_ X Y T).inv ▷ C₀) ≫ (α_ (X ⊗ Y) T C₀).hom ≫ ((X ⊗ Y) ◁ bT) ≫ (α_ (X ⊗ Y) C₀ T).inv ≫
      (((α_ X Y C₀).hom ≫ (X ◁ bY) ≫ (α_ X C₀ Y).inv ≫ (bX ▷ Y) ≫ (α_ C₀ X Y).hom) ▷ T) ≫
      (α_ C₀ (X ⊗ Y) T).hom ≫ (C₀ ◁ (α_ X Y T).hom) := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have h1 : (α_ X (Y ⊗ T) C₀).hom ≫ (X ◁ (α_ Y T C₀).hom) ≫ (X ◁ (Y ◁ bT)) =
      ((α_ X Y T).inv ▷ C₀) ≫ (α_ (X ⊗ Y) T C₀).hom ≫ ((X ⊗ Y) ◁ bT) ≫
        (α_ X Y (C₀ ⊗ T)).hom := by
    rw [associator_naturality_right, ← Category.assoc (α_ X (Y ⊗ T) C₀).hom,
      ← Category.assoc ((α_ X Y T).inv ▷ C₀), ← Category.assoc _ (α_ X Y (T ⊗ C₀)).hom]
    congr 1; monoidal_coherence
  have h2 : (α_ X Y (C₀ ⊗ T)).hom ≫ (X ◁ (α_ Y C₀ T).inv) ≫ (X ◁ (bY ▷ T)) =
      (α_ (X ⊗ Y) C₀ T).inv ≫ ((α_ X Y C₀).hom ▷ T) ≫ ((X ◁ bY) ▷ T) ≫
        (α_ X (C₀ ⊗ Y) T).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ X Y (C₀ ⊗ T)).hom,
      ← Category.assoc (α_ (X ⊗ Y) C₀ T).inv, ← Category.assoc _ (α_ X (Y ⊗ C₀) T).hom]
    congr 1; monoidal_coherence
  have h3 : (α_ X (C₀ ⊗ Y) T).hom ≫ (X ◁ (α_ C₀ Y T).hom) ≫ (α_ X C₀ (Y ⊗ T)).inv ≫
      (bX ▷ (Y ⊗ T)) ≫ (α_ C₀ X (Y ⊗ T)).hom =
      ((α_ X C₀ Y).inv ▷ T) ≫ ((bX ▷ Y) ▷ T) ≫ ((α_ C₀ X Y).hom ▷ T) ≫
        (α_ C₀ (X ⊗ Y) T).hom ≫ (C₀ ◁ (α_ X Y T).hom) := by
    have ha : (α_ X (C₀ ⊗ Y) T).hom ≫ (X ◁ (α_ C₀ Y T).hom) ≫ (α_ X C₀ (Y ⊗ T)).inv ≫
        (bX ▷ (Y ⊗ T)) =
        ((α_ X C₀ Y).inv ▷ T) ≫ ((bX ▷ Y) ▷ T) ≫ (α_ (C₀ ⊗ X) Y T).hom := by
      rw [associator_naturality_left, ← Category.assoc (α_ X (C₀ ⊗ Y) T).hom,
        ← Category.assoc _ (α_ X C₀ (Y ⊗ T)).inv, ← Category.assoc ((α_ X C₀ Y).inv ▷ T)]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (α_ C₀ X (Y ⊗ T)).hom) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1
    monoidal_coherence
  calc _ = ((α_ X (Y ⊗ T) C₀).hom ≫ (X ◁ (α_ Y T C₀).hom) ≫ (X ◁ (Y ◁ bT))) ≫
          (X ◁ (α_ Y C₀ T).inv) ≫ (X ◁ (bY ▷ T)) ≫ (X ◁ (α_ C₀ Y T).hom) ≫
          (α_ X C₀ (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) ≫ (α_ C₀ X (Y ⊗ T)).hom := by
        simp only [Category.assoc]
    _ = ((α_ X Y T).inv ▷ C₀) ≫ (α_ (X ⊗ Y) T C₀).hom ≫ ((X ⊗ Y) ◁ bT) ≫
          ((α_ X Y (C₀ ⊗ T)).hom ≫ (X ◁ (α_ Y C₀ T).inv) ≫ (X ◁ (bY ▷ T))) ≫
          (X ◁ (α_ C₀ Y T).hom) ≫ (α_ X C₀ (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) ≫
          (α_ C₀ X (Y ⊗ T)).hom := by
        rw [h1]; simp only [Category.assoc]
    _ = ((α_ X Y T).inv ▷ C₀) ≫ (α_ (X ⊗ Y) T C₀).hom ≫ ((X ⊗ Y) ◁ bT) ≫
          (α_ (X ⊗ Y) C₀ T).inv ≫ ((α_ X Y C₀).hom ▷ T) ≫ ((X ◁ bY) ▷ T) ≫
          ((α_ X (C₀ ⊗ Y) T).hom ≫ (X ◁ (α_ C₀ Y T).hom) ≫ (α_ X C₀ (Y ⊗ T)).inv ≫
            (bX ▷ (Y ⊗ T)) ≫ (α_ C₀ X (Y ⊗ T)).hom) := by
        rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]

/-- Polymorphic helper factoring a left-braiding past `X ⊗ (Y ⊗ T)` through `(X ⊗ Y) ⊗ T`. -/
private theorem monoidal_braidOne_head2_factor {C₀ X Y T : C}
    (bX : C₀ ⊗ X ⟶ X ⊗ C₀) (bY : C₀ ⊗ Y ⟶ Y ⊗ C₀) (bT : C₀ ⊗ T ⟶ T ⊗ C₀) :
    (α_ C₀ X (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) ≫ (α_ X C₀ (Y ⊗ T)).hom ≫
      (X ◁ ((α_ C₀ Y T).inv ≫ (bY ▷ T) ≫ (α_ Y C₀ T).hom ≫ (Y ◁ bT) ≫ (α_ Y T C₀).inv)) ≫
      (α_ X (Y ⊗ T) C₀).inv =
    (C₀ ◁ (α_ X Y T).inv) ≫ (α_ C₀ (X ⊗ Y) T).inv ≫
      (((α_ C₀ X Y).inv ≫ (bX ▷ Y) ≫ (α_ X C₀ Y).hom ≫ (X ◁ bY) ≫ (α_ X Y C₀).inv) ▷ T) ≫
      (α_ (X ⊗ Y) C₀ T).hom ≫ ((X ⊗ Y) ◁ bT) ≫ (α_ (X ⊗ Y) T C₀).inv ≫
      ((α_ X Y T).hom ▷ C₀) := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have h1 : (α_ C₀ X (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) =
      (C₀ ◁ (α_ X Y T).inv) ≫ (α_ C₀ (X ⊗ Y) T).inv ≫ ((α_ C₀ X Y).inv ▷ T) ≫
        ((bX ▷ Y) ▷ T) ≫ (α_ (X ⊗ C₀) Y T).hom := by
    rw [associator_naturality_left, ← Category.assoc (C₀ ◁ (α_ X Y T).inv),
      ← Category.assoc _ ((α_ C₀ X Y).inv ▷ T), ← Category.assoc _ (α_ (C₀ ⊗ X) Y T).hom]
    congr 1; monoidal_coherence
  have h2 : (α_ (X ⊗ C₀) Y T).hom ≫ (α_ X C₀ (Y ⊗ T)).hom ≫ (X ◁ (α_ C₀ Y T).inv) ≫
      (X ◁ (bY ▷ T)) =
      ((α_ X C₀ Y).hom ▷ T) ≫ ((X ◁ bY) ▷ T) ≫ (α_ X (Y ⊗ C₀) T).hom := by
    rw [associator_naturality_middle, ← Category.assoc (α_ (X ⊗ C₀) Y T).hom,
      ← Category.assoc _ (X ◁ (α_ C₀ Y T).inv), ← Category.assoc ((α_ X C₀ Y).hom ▷ T)]
    congr 1; monoidal_coherence
  have h3 : (α_ X (Y ⊗ C₀) T).hom ≫ (X ◁ (α_ Y C₀ T).hom) ≫ (X ◁ (Y ◁ bT)) ≫
      (X ◁ (α_ Y T C₀).inv) ≫ (α_ X (Y ⊗ T) C₀).inv =
      ((α_ X Y C₀).inv ▷ T) ≫ (α_ (X ⊗ Y) C₀ T).hom ≫ ((X ⊗ Y) ◁ bT) ≫
        (α_ (X ⊗ Y) T C₀).inv ≫ ((α_ X Y T).hom ▷ C₀) := by
    have ha : (α_ X (Y ⊗ C₀) T).hom ≫ (X ◁ (α_ Y C₀ T).hom) ≫ (X ◁ (Y ◁ bT)) =
        ((α_ X Y C₀).inv ▷ T) ≫ (α_ (X ⊗ Y) C₀ T).hom ≫ ((X ⊗ Y) ◁ bT) ≫
          (α_ X Y (T ⊗ C₀)).hom := by
      rw [associator_naturality_right, ← Category.assoc (α_ X (Y ⊗ C₀) T).hom,
        ← Category.assoc ((α_ X Y C₀).inv ▷ T), ← Category.assoc _ (α_ X Y (C₀ ⊗ T)).hom]
      congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (X ◁ (α_ Y T C₀).inv) ≫ (α_ X (Y ⊗ T) C₀).inv) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1; congr 1; congr 1; monoidal_coherence
  calc _ = ((α_ C₀ X (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T))) ≫ (α_ X C₀ (Y ⊗ T)).hom ≫
          (X ◁ (α_ C₀ Y T).inv) ≫ (X ◁ (bY ▷ T)) ≫ (X ◁ (α_ Y C₀ T).hom) ≫
          (X ◁ (Y ◁ bT)) ≫ (X ◁ (α_ Y T C₀).inv) ≫ (α_ X (Y ⊗ T) C₀).inv := by
        simp only [Category.assoc]
    _ = (C₀ ◁ (α_ X Y T).inv) ≫ (α_ C₀ (X ⊗ Y) T).inv ≫ ((α_ C₀ X Y).inv ▷ T) ≫
          ((bX ▷ Y) ▷ T) ≫
          ((α_ (X ⊗ C₀) Y T).hom ≫ (α_ X C₀ (Y ⊗ T)).hom ≫ (X ◁ (α_ C₀ Y T).inv) ≫
            (X ◁ (bY ▷ T))) ≫
          (X ◁ (α_ Y C₀ T).hom) ≫ (X ◁ (Y ◁ bT)) ≫ (X ◁ (α_ Y T C₀).inv) ≫
          (α_ X (Y ⊗ T) C₀).inv := by
        rw [h1]; simp only [Category.assoc]
    _ = (C₀ ◁ (α_ X Y T).inv) ≫ (α_ C₀ (X ⊗ Y) T).inv ≫ ((α_ C₀ X Y).inv ▷ T) ≫
          ((bX ▷ Y) ▷ T) ≫ ((α_ X C₀ Y).hom ▷ T) ≫ ((X ◁ bY) ▷ T) ≫
          ((α_ X (Y ⊗ C₀) T).hom ≫ (X ◁ (α_ Y C₀ T).hom) ≫ (X ◁ (Y ◁ bT)) ≫
            (X ◁ (α_ Y T C₀).inv) ≫ (α_ X (Y ⊗ T) C₀).inv) := by
        rw [h2]; simp only [Category.assoc]
    _ = _ := by rw [h3]

end MonoidalLadderHelpers

section LadderAndPaddingNaturality

variable {K : Type u} [Field K] {q : K}

private theorem fundBraid_natural_eqToIso_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a₁ a₂ b : ℕ} (h : a₁ = a₂) :
    ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) h)).hom ▷
        fundObj hq.sub_inv_ne_zero n b) ≫
      (fundBraid hq v n a₂ b).hom =
    (fundBraid hq v n a₁ b).hom ≫
      (fundObj hq.sub_inv_ne_zero n b ◁
        (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) h)).hom) := by
  subst h; simp

private theorem fundBraid_natural_eqToIso_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a b₁ b₂ : ℕ} (h : b₁ = b₂) :
    (fundObj hq.sub_inv_ne_zero n a ◁
        (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) h)).hom) ≫
      (fundBraid hq v n a b₂).hom =
    (fundBraid hq v n a b₁).hom ≫
      ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) h)).hom ▷
        fundObj hq.sub_inv_ne_zero n a) := by
  subst h; simp

theorem fundTensorBraidRight_natural_eqToIso (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} {k₁ k₂ : Fin m → ℕ} (h : k₁ = k₂) (b : ℕ) :
    ((eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom ▷
        fundObj hq.sub_inv_ne_zero n b) ≫
      (fundTensorBraidRight hq v n k₂ b).hom =
    (fundTensorBraidRight hq v n k₁ b).hom ≫
      (fundObj hq.sub_inv_ne_zero n b ◁
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom) := by
  subst h; simp

theorem fundTensorBraidOne_natural_eqToIso (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} (a : ℕ) {l₁ l₂ : Fin m → ℕ} (h : l₁ = l₂) :
    (fundObj hq.sub_inv_ne_zero n a ◁
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom) ≫
      (fundTensorBraidOne hq v n a l₂).hom =
    (fundTensorBraidOne hq v n a l₁).hom ≫
      ((eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom ▷
        fundObj hq.sub_inv_ne_zero n a) := by
  subst h; simp

private theorem fundTensorBraidRight_natural_tensor (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} {k₁ k₂ : Fin (m + 1) → ℕ} {c : ℕ}
    (f : fundObj hq.sub_inv_ne_zero n (k₁ 0) ⟶ fundObj hq.sub_inv_ne_zero n (k₂ 0))
    (g : fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k₁ j.succ) ⟶
      fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k₂ j.succ))
    (hf : (f ▷ fundObj hq.sub_inv_ne_zero n c) ≫ (fundBraid hq v n (k₂ 0) c).hom =
      (fundBraid hq v n (k₁ 0) c).hom ≫ (fundObj hq.sub_inv_ne_zero n c ◁ f))
    (hg : (g ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (fundTensorBraidRight hq v n (fun j : Fin m ↦ k₂ j.succ) c).hom =
      (fundTensorBraidRight hq v n (fun j : Fin m ↦ k₁ j.succ) c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ g)) :
    ((f ⊗ₘ g) ▷ fundObj hq.sub_inv_ne_zero n c) ≫ (fundTensorBraidRight hq v n k₂ c).hom =
      (fundTensorBraidRight hq v n k₁ c).hom ≫ (fundObj hq.sub_inv_ne_zero n c ◁ (f ⊗ₘ g)) := by
  rw [fundTensorBraidRight_succ_hom, fundTensorBraidRight_succ_hom]
  change ((f ⊗ₘ g) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (fundTensorBraidRight hq v n (fun j : Fin m ↦ k₂ j.succ) c).hom) ≫
      (α_ _ _ _).inv ≫ ((fundBraid hq v n (k₂ 0) c).hom ▷ _) ≫ (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫ (_ ◁ (fundTensorBraidRight hq v n (fun j : Fin m ↦ k₁ j.succ) c).hom) ≫
      (α_ _ _ _).inv ≫ ((fundBraid hq v n (k₁ 0) c).hom ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ (f ⊗ₘ g))
  rw [tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, hg, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right,
    ← Category.assoc ((f ▷ _) ▷ _), Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, ← tensorHom_def]

private theorem fundTensorBraidOne_natural_tensor (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} {c : ℕ} {l₁ l₂ : Fin (m + 1) → ℕ}
    (f : fundObj hq.sub_inv_ne_zero n (l₁ 0) ⟶ fundObj hq.sub_inv_ne_zero n (l₂ 0))
    (g : fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l₁ j.succ) ⟶
      fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ l₂ j.succ))
    (hf : (fundObj hq.sub_inv_ne_zero n c ◁ f) ≫ (fundBraid hq v n c (l₂ 0)).hom =
      (fundBraid hq v n c (l₁ 0)).hom ≫ (f ▷ fundObj hq.sub_inv_ne_zero n c))
    (hg : (fundObj hq.sub_inv_ne_zero n c ◁ g) ≫
        (fundTensorBraidOne hq v n c (fun j : Fin m ↦ l₂ j.succ)).hom =
      (fundTensorBraidOne hq v n c (fun j : Fin m ↦ l₁ j.succ)).hom ≫
        (g ▷ fundObj hq.sub_inv_ne_zero n c)) :
    (fundObj hq.sub_inv_ne_zero n c ◁ (f ⊗ₘ g)) ≫ (fundTensorBraidOne hq v n c l₂).hom =
      (fundTensorBraidOne hq v n c l₁).hom ≫ ((f ⊗ₘ g) ▷ fundObj hq.sub_inv_ne_zero n c) := by
  rw [fundTensorBraidOne_succ_hom, fundTensorBraidOne_succ_hom]
  change (_ ◁ (f ⊗ₘ g)) ≫ (α_ _ _ _).inv ≫ ((fundBraid hq v n c (l₂ 0)).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (fundTensorBraidOne hq v n c (fun j : Fin m ↦ l₂ j.succ)).hom) ≫ (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫ ((fundBraid hq v n c (l₁ 0)).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (fundTensorBraidOne hq v n c (fun j : Fin m ↦ l₁ j.succ)).hom) ≫ (α_ _ _ _).inv ≫
      ((f ⊗ₘ g) ▷ _)
  rw [tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, hg, whiskerLeft_comp_assoc, associator_inv_naturality_middle,
    ← Category.assoc (_ ◁ (f ▷ _)), Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, ← tensorHom_def]

private theorem fundTensorBraidRight_natural_head2 (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} (k : Fin (m + 2) → ℕ) {a' b' c : ℕ}
    (f : fundObj hq.sub_inv_ne_zero n (k 0) ⊗ fundObj hq.sub_inv_ne_zero n (k 1) ⟶
      fundObj hq.sub_inv_ne_zero n a' ⊗ fundObj hq.sub_inv_ne_zero n b')
    (hf : (f ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
          (fundObj hq.sub_inv_ne_zero n c)).hom ≫
        (fundObj hq.sub_inv_ne_zero n a' ◁ (fundBraid hq v n b' c).hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n c)
          (fundObj hq.sub_inv_ne_zero n b')).inv ≫
        ((fundBraid hq v n a' c).hom ▷ fundObj hq.sub_inv_ne_zero n b') ≫
        (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a')
          (fundObj hq.sub_inv_ne_zero n b')).hom =
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
        (fundObj hq.sub_inv_ne_zero n c)).hom ≫
      (fundObj hq.sub_inv_ne_zero n (k 0) ◁ (fundBraid hq v n (k 1) c).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (k 1))).inv ≫
      ((fundBraid hq v n (k 0) c).hom ▷ fundObj hq.sub_inv_ne_zero n (k 1)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundObj hq.sub_inv_ne_zero n (k 1))).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ f)) :
    (((α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
        (f ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom) ▷
        fundObj hq.sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight hq v n
        (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ))) c).hom =
    (fundTensorBraidRight hq v n k c).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁
        ((α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (f ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom)) := by
  have hfactor : ∀ (w : Fin (m + 2) → ℕ),
      (fundTensorBraidRight hq v n w c).hom =
        ((α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).inv ▷
            fundObj hq.sub_inv_ne_zero n c) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))
          (fundObj hq.sub_inv_ne_zero n c)).hom ≫
        ((fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1)) ◁
          (fundTensorBraidRight hq v n (fun j : Fin m ↦ w j.succ.succ) c).hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundObj hq.sub_inv_ne_zero n c)
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).inv ≫
        (((α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
            (fundObj hq.sub_inv_ne_zero n c)).hom ≫
          (fundObj hq.sub_inv_ne_zero n (w 0) ◁ (fundBraid hq v n (w 1) c).hom) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n c)
            (fundObj hq.sub_inv_ne_zero n (w 1))).inv ≫
          ((fundBraid hq v n (w 0) c).hom ▷ fundObj hq.sub_inv_ne_zero n (w 1)) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (w 0))
            (fundObj hq.sub_inv_ne_zero n (w 1))).hom) ▷
          fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ)) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n c)
          (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁
          (α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).hom) := by
    intro w
    rw [fundTensorBraidRight_succ_hom, fundTensorBraidRight_succ_hom]
    exact monoidal_braidRight_head2_factor (fundBraid hq v n (w 0) c).hom
      (fundBraid hq v n (w 1) c).hom
      (fundTensorBraidRight hq v n (fun j : Fin m ↦ w j.succ.succ) c).hom
  rw [hfactor (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ))), hfactor k]
  simp only [finCons_zero, finCons_one, finCons_succ]
  change ((((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom) ▷ _) ≫ _) =
    _ ≫ (_ ◁ ((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom))
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc (f := (α_ _ _ _).hom), Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  have hf' := congrArg (· ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) hf
  simp only [comp_whiskerRight] at hf'
  rw [reassoc_of% hf']
  rw [associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (f := (α_ _ _ _).hom) (g := (α_ _ _ _).inv),
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

private theorem fundTensorBraidOne_natural_head2 (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} {c a' b' : ℕ} (k : Fin (m + 2) → ℕ)
    (f : fundObj hq.sub_inv_ne_zero n (k 0) ⊗ fundObj hq.sub_inv_ne_zero n (k 1) ⟶
      fundObj hq.sub_inv_ne_zero n a' ⊗ fundObj hq.sub_inv_ne_zero n b')
    (hf : (fundObj hq.sub_inv_ne_zero n c ◁ f) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a')
          (fundObj hq.sub_inv_ne_zero n b')).inv ≫
        ((fundBraid hq v n c a').hom ▷ fundObj hq.sub_inv_ne_zero n b') ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n c)
          (fundObj hq.sub_inv_ne_zero n b')).hom ≫
        (fundObj hq.sub_inv_ne_zero n a' ◁ (fundBraid hq v n c b').hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
          (fundObj hq.sub_inv_ne_zero n c)).inv =
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundObj hq.sub_inv_ne_zero n (k 1))).inv ≫
      ((fundBraid hq v n c (k 0)).hom ▷ fundObj hq.sub_inv_ne_zero n (k 1)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (k 1))).hom ≫
      (fundObj hq.sub_inv_ne_zero n (k 0) ◁ (fundBraid hq v n c (k 1)).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
        (fundObj hq.sub_inv_ne_zero n c)).inv ≫
      (f ▷ fundObj hq.sub_inv_ne_zero n c)) :
    (fundObj hq.sub_inv_ne_zero n c ◁
        ((α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (f ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom)) ≫
      (fundTensorBraidOne hq v n c
        (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ)))).hom =
    (fundTensorBraidOne hq v n c k).hom ≫
      (((α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (f ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n a') (fundObj hq.sub_inv_ne_zero n b')
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom) ▷
        fundObj hq.sub_inv_ne_zero n c) := by
  have hfactor : ∀ (w : Fin (m + 2) → ℕ),
      (fundTensorBraidOne hq v n c w).hom =
        (fundObj hq.sub_inv_ne_zero n c ◁
          (α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
            (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).inv) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n c)
          (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).inv ≫
        (((α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (w 0))
            (fundObj hq.sub_inv_ne_zero n (w 1))).inv ≫
          ((fundBraid hq v n c (w 0)).hom ▷ fundObj hq.sub_inv_ne_zero n (w 1)) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n c)
            (fundObj hq.sub_inv_ne_zero n (w 1))).hom ≫
          (fundObj hq.sub_inv_ne_zero n (w 0) ◁ (fundBraid hq v n c (w 1)).hom) ≫
          (α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
            (fundObj hq.sub_inv_ne_zero n c)).inv) ▷
          fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ)) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundObj hq.sub_inv_ne_zero n c)
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).hom ≫
        ((fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1)) ◁
          (fundTensorBraidOne hq v n c (fun j : Fin m ↦ w j.succ.succ)).hom) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n (w 0) ⊗ fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))
          (fundObj hq.sub_inv_ne_zero n c)).inv ≫
        ((α_ (fundObj hq.sub_inv_ne_zero n (w 0)) (fundObj hq.sub_inv_ne_zero n (w 1))
          (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ w j.succ.succ))).hom ▷
            fundObj hq.sub_inv_ne_zero n c) := by
    intro w
    rw [fundTensorBraidOne_succ_hom, fundTensorBraidOne_succ_hom]
    exact monoidal_braidOne_head2_factor (fundBraid hq v n c (w 0)).hom
      (fundBraid hq v n c (w 1)).hom
      (fundTensorBraidOne hq v n c (fun j : Fin m ↦ w j.succ.succ)).hom
  rw [hfactor (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ))), hfactor k]
  simp only [finCons_zero, finCons_one, finCons_succ]
  change (_ ◁ ((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom)) ≫ _ =
    _ ≫ (((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom) ▷ _)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc (f := (α_ _ _ _).hom), Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]
  rw [associator_inv_naturality_middle_assoc]
  have hf' := congrArg (· ▷ fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) hf
  simp only [comp_whiskerRight] at hf'
  rw [reassoc_of% hf']
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (f := (α_ _ _ _).hom) (g := (α_ _ _ _).inv),
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

private theorem fundBraid_natural_repLadderE_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a b s : ℕ} (hs : s ≤ a) (c : ℕ) :
    (repLadderE hq.sub_inv_ne_zero n a b s ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a - s)) (fundObj hq.sub_inv_ne_zero n (b + s))
        (fundObj hq.sub_inv_ne_zero n c)).hom ≫
      (fundObj hq.sub_inv_ne_zero n (a - s) ◁ (fundBraid hq v n (b + s) c).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a - s)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (b + s))).inv ≫
      ((fundBraid hq v n (a - s) c).hom ▷ fundObj hq.sub_inv_ne_zero n (b + s)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (a - s))
        (fundObj hq.sub_inv_ne_zero n (b + s))).hom =
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n b)
      (fundObj hq.sub_inv_ne_zero n c)).hom ≫
    (fundObj hq.sub_inv_ne_zero n a ◁ (fundBraid hq v n b c).hom) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n c)
      (fundObj hq.sub_inv_ne_zero n b)).inv ≫
    ((fundBraid hq v n a c).hom ▷ fundObj hq.sub_inv_ne_zero n b) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a)
      (fundObj hq.sub_inv_ne_zero n b)).hom ≫
    (fundObj hq.sub_inv_ne_zero n c ◁ repLadderE hq.sub_inv_ne_zero n a b s) := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderE_of_le hq' hs]
  refine monoidal_ladderE_braid_left _ _ _ _ (fundBraid hq v n s c).hom _ _ ?_ ?_
  · rw [comp_whiskerRight, Category.assoc, fundBraid_natural_qExtComul_left hq v n (a - s) s c,
      ← Category.assoc, fundBraid_natural_eqToIso_left hq v (Nat.sub_add_cancel hs).symm,
      Category.assoc, ← whiskerLeft_comp]
  · rw [comp_whiskerRight, Category.assoc,
      fundBraid_natural_eqToIso_left hq v (Nat.add_comm s b), ← Category.assoc,
      fundBraid_natural_qExtMul_left hq v n s b c, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp]

private theorem fundBraid_natural_repLadderF_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a b r : ℕ} (hr : r ≤ b) (c : ℕ) :
    (repLadderF hq.sub_inv_ne_zero n a b r ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a + r)) (fundObj hq.sub_inv_ne_zero n (b - r))
        (fundObj hq.sub_inv_ne_zero n c)).hom ≫
      (fundObj hq.sub_inv_ne_zero n (a + r) ◁ (fundBraid hq v n (b - r) c).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a + r)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (b - r))).inv ≫
      ((fundBraid hq v n (a + r) c).hom ▷ fundObj hq.sub_inv_ne_zero n (b - r)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (a + r))
        (fundObj hq.sub_inv_ne_zero n (b - r))).hom =
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n b)
      (fundObj hq.sub_inv_ne_zero n c)).hom ≫
    (fundObj hq.sub_inv_ne_zero n a ◁ (fundBraid hq v n b c).hom) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n c)
      (fundObj hq.sub_inv_ne_zero n b)).inv ≫
    ((fundBraid hq v n a c).hom ▷ fundObj hq.sub_inv_ne_zero n b) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a)
      (fundObj hq.sub_inv_ne_zero n b)).hom ≫
    (fundObj hq.sub_inv_ne_zero n c ◁ repLadderF hq.sub_inv_ne_zero n a b r) := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderF_of_le hq' hr]
  refine monoidal_ladderF_braid_left _ _ _ (fundBraid hq v n r c).hom _ _ _ ?_ ?_
  · rw [comp_whiskerRight, Category.assoc, fundBraid_natural_qExtComul_left hq v n r (b - r) c,
      ← Category.assoc, fundBraid_natural_eqToIso_left hq v (Nat.add_sub_of_le hr).symm,
      Category.assoc, ← whiskerLeft_comp]
  · exact fundBraid_natural_qExtMul_left hq v n a r c

private theorem fundBraid_natural_repLadderE_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a b s : ℕ} (hs : s ≤ a) (c : ℕ) :
    (fundObj hq.sub_inv_ne_zero n c ◁ repLadderE hq.sub_inv_ne_zero n a b s) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (a - s))
        (fundObj hq.sub_inv_ne_zero n (b + s))).inv ≫
      ((fundBraid hq v n c (a - s)).hom ▷ fundObj hq.sub_inv_ne_zero n (b + s)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a - s)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (b + s))).hom ≫
      (fundObj hq.sub_inv_ne_zero n (a - s) ◁ (fundBraid hq v n c (b + s)).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a - s)) (fundObj hq.sub_inv_ne_zero n (b + s))
        (fundObj hq.sub_inv_ne_zero n c)).inv =
    (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a)
      (fundObj hq.sub_inv_ne_zero n b)).inv ≫
    ((fundBraid hq v n c a).hom ▷ fundObj hq.sub_inv_ne_zero n b) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n c)
      (fundObj hq.sub_inv_ne_zero n b)).hom ≫
    (fundObj hq.sub_inv_ne_zero n a ◁ (fundBraid hq v n c b).hom) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n b)
      (fundObj hq.sub_inv_ne_zero n c)).inv ≫
    (repLadderE hq.sub_inv_ne_zero n a b s ▷ fundObj hq.sub_inv_ne_zero n c) := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderE_of_le hq' hs]
  refine monoidal_ladderE_braid_right _ _ _ _ (fundBraid hq v n c s).hom _ _ ?_ ?_
  · rw [whiskerLeft_comp, Category.assoc, fundBraid_natural_qExtComul_right hq v n c (a - s) s,
      ← Category.assoc, fundBraid_natural_eqToIso_right hq v (Nat.sub_add_cancel hs).symm,
      Category.assoc, ← comp_whiskerRight]
  · rw [whiskerLeft_comp, Category.assoc,
      fundBraid_natural_eqToIso_right hq v (Nat.add_comm s b), ← Category.assoc,
      fundBraid_natural_qExtMul_right hq v n c s b, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight]

private theorem fundBraid_natural_repLadderF_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n a b r : ℕ} (hr : r ≤ b) (c : ℕ) :
    (fundObj hq.sub_inv_ne_zero n c ◁ repLadderF hq.sub_inv_ne_zero n a b r) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n (a + r))
        (fundObj hq.sub_inv_ne_zero n (b - r))).inv ≫
      ((fundBraid hq v n c (a + r)).hom ▷ fundObj hq.sub_inv_ne_zero n (b - r)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a + r)) (fundObj hq.sub_inv_ne_zero n c)
        (fundObj hq.sub_inv_ne_zero n (b - r))).hom ≫
      (fundObj hq.sub_inv_ne_zero n (a + r) ◁ (fundBraid hq v n c (b - r)).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (a + r)) (fundObj hq.sub_inv_ne_zero n (b - r))
        (fundObj hq.sub_inv_ne_zero n c)).inv =
    (α_ (fundObj hq.sub_inv_ne_zero n c) (fundObj hq.sub_inv_ne_zero n a)
      (fundObj hq.sub_inv_ne_zero n b)).inv ≫
    ((fundBraid hq v n c a).hom ▷ fundObj hq.sub_inv_ne_zero n b) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n c)
      (fundObj hq.sub_inv_ne_zero n b)).hom ≫
    (fundObj hq.sub_inv_ne_zero n a ◁ (fundBraid hq v n c b).hom) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n a) (fundObj hq.sub_inv_ne_zero n b)
      (fundObj hq.sub_inv_ne_zero n c)).inv ≫
    (repLadderF hq.sub_inv_ne_zero n a b r ▷ fundObj hq.sub_inv_ne_zero n c) := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderF_of_le hq' hr]
  refine monoidal_ladderF_braid_right _ _ _ (fundBraid hq v n c r).hom _ _ _ ?_ ?_
  · rw [whiskerLeft_comp, Category.assoc, fundBraid_natural_qExtComul_right hq v n c r (b - r),
      ← Category.assoc, fundBraid_natural_eqToIso_right hq v (Nat.add_sub_of_le hr).symm,
      Category.assoc, ← comp_whiskerRight]
  · exact fundBraid_natural_qExtMul_right hq v n c a r

private theorem eqToIso_fundTensor_cons2 (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {a b : ℕ} {t : Fin m → ℕ} {l : Fin (m + 2) → ℕ}
    (h0 : a = l 0) (h1 : b = l 1) (hT : t = fun j : Fin m ↦ l j.succ.succ)
    (hfun : finCons a (finCons b t) = l) :
    ((eqToIso (congrArg (fundObj hq n) h0)).hom ⊗ₘ
      ((eqToIso (congrArg (fundObj hq n) h1)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq n) hT)).hom)) =
    (eqToIso (congrArg (fundTensorObj hq n) hfun)).hom := by
  subst hfun
  change (eqToIso (rfl : fundObj hq n a = _)).hom ⊗ₘ
      ((eqToIso (rfl : fundObj hq n b = _)).hom ⊗ₘ
        (eqToIso (rfl : fundTensorObj hq n t = _)).hom) =
    (eqToIso (rfl : fundTensorObj hq n (finCons a (finCons b t)) = _)).hom
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, id_whiskerRight]
  rfl

theorem fundTensorBraidRight_natural_repTensorLadderE
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (_hp : 1 ≤ k ⟨p.1, by omega⟩) (c : ℕ),
      (repTensorLadderE hq.sub_inv_ne_zero n k p ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (fundTensorBraidRight hq v n (natWeightSub k p) c).hom =
      (fundTensorBraidRight hq v n k c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ repTensorLadderE hq.sub_inv_ne_zero n k p)
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, p, hp_le, c => by
    let hq' := hq.sub_inv_ne_zero
    by_cases hp : p.1 = 0
    · have hk0 : 1 ≤ k 0 := by
        simpa [show (⟨p.1, by omega⟩ : Fin (m + 2)) = 0 from Fin.ext hp] using hp_le
      let e0 := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_zero_0 k p hp).symm)).hom
      let e1 := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_zero_1 k p hp).symm)).hom
      let eT := (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_zero_tail k p hp).symm)).hom
      let f0 : fundTensorObj hq' n k ⟶
          fundTensorObj hq' n
            (finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ))) :=
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (repLadderE hq' n (k 0) (k 1) 1 ▷
            fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 - 1)) (fundObj hq' n (k 1 + 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).hom
      have hfun : finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ)) =
          natWeightSub k p := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
        · exact (natWeightSub_zero_0 k p hp).symm
        · exact (natWeightSub_zero_1 k p hp).symm
        · exact congrFun (natWeightSub_zero_tail k p hp).symm i''
      have he_eq : (e0 ⊗ₘ (e1 ⊗ₘ eT)) =
          (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom :=
        eqToIso_fundTensor_cons2 hq' (natWeightSub_zero_0 k p hp).symm
          (natWeightSub_zero_1 k p hp).symm (natWeightSub_zero_tail k p hp).symm hfun
      have hhead : (f0 ▷ fundObj hq' n c) ≫
            (fundTensorBraidRight hq v n
              (finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ))) c).hom =
          (fundTensorBraidRight hq v n k c).hom ≫ (fundObj hq' n c ◁ f0) :=
        fundTensorBraidRight_natural_head2 hq v k (repLadderE hq' n (k 0) (k 1) 1)
          (fundBraid_natural_repLadderE_left hq v hk0 c)
      have hcomp : repTensorLadderE hq' n k p =
          f0 ≫ (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom := by
        rw [repTensorLadderE_zero hq' k p hp]
        exact congrArg (f0 ≫ ·) he_eq
      rw [hcomp, comp_whiskerRight, Category.assoc,
        fundTensorBraidRight_natural_eqToIso hq v hfun c, ← Category.assoc, hhead,
        Category.assoc, ← whiskerLeft_comp]
    · rw [repTensorLadderE_succ hq' k p hp]
      have hp_le' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨p.1 - 1, by omega⟩ := by
        have := p.2
        simpa [show (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ from
          Fin.ext (by dsimp; omega)] using hp_le
      exact fundTensorBraidRight_natural_tensor hq v
        (f := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_head_ne k p hp).symm)).hom)
        (g := repTensorLadderE hq' n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_tail k p hp).symm)).hom)
        (fundBraid_natural_eqToIso_left hq v (natWeightSub_head_ne k p hp).symm)
        (by
          rw [comp_whiskerRight, Category.assoc,
            fundTensorBraidRight_natural_eqToIso hq v (natWeightSub_tail k p hp).symm c,
            ← Category.assoc,
            fundTensorBraidRight_natural_repTensorLadderE hq v (fun j ↦ k j.succ)
              ⟨p.1 - 1, by omega⟩ hp_le' c,
            Category.assoc, ← whiskerLeft_comp])

theorem fundTensorBraidRight_natural_repTensorLadderF
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (_hp : 1 ≤ k ⟨p.1 + 1, by omega⟩) (c : ℕ),
      (repTensorLadderF hq.sub_inv_ne_zero n k p ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (fundTensorBraidRight hq v n (natWeightAdd k p) c).hom =
      (fundTensorBraidRight hq v n k c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ repTensorLadderF hq.sub_inv_ne_zero n k p)
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, p, hp_le, c => by
    let hq' := hq.sub_inv_ne_zero
    by_cases hp : p.1 = 0
    · have hk1 : 1 ≤ k 1 := by
        simpa [show (⟨p.1 + 1, by omega⟩ : Fin (m + 2)) = 1 from
          Fin.ext (by simp [hp, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)])] using hp_le
      let e0 := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_zero_0 k p hp).symm)).hom
      let e1 := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_zero_1 k p hp).symm)).hom
      let eT := (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_zero_tail k p hp).symm)).hom
      let f0 : fundTensorObj hq' n k ⟶
          fundTensorObj hq' n
            (finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ))) :=
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (repLadderF hq' n (k 0) (k 1) 1 ▷
            fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 + 1)) (fundObj hq' n (k 1 - 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).hom
      have hfun : finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ)) =
          natWeightAdd k p := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
        · exact (natWeightAdd_zero_0 k p hp).symm
        · exact (natWeightAdd_zero_1 k p hp).symm
        · exact congrFun (natWeightAdd_zero_tail k p hp).symm i''
      have he_eq : (e0 ⊗ₘ (e1 ⊗ₘ eT)) =
          (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom :=
        eqToIso_fundTensor_cons2 hq' (natWeightAdd_zero_0 k p hp).symm
          (natWeightAdd_zero_1 k p hp).symm (natWeightAdd_zero_tail k p hp).symm hfun
      have hhead : (f0 ▷ fundObj hq' n c) ≫
            (fundTensorBraidRight hq v n
              (finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ))) c).hom =
          (fundTensorBraidRight hq v n k c).hom ≫ (fundObj hq' n c ◁ f0) :=
        fundTensorBraidRight_natural_head2 hq v k (repLadderF hq' n (k 0) (k 1) 1)
          (fundBraid_natural_repLadderF_left hq v hk1 c)
      have hcomp : repTensorLadderF hq' n k p =
          f0 ≫ (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom := by
        rw [repTensorLadderF_zero hq' k p hp]
        exact congrArg (f0 ≫ ·) he_eq
      rw [hcomp, comp_whiskerRight, Category.assoc,
        fundTensorBraidRight_natural_eqToIso hq v hfun c, ← Category.assoc, hhead,
        Category.assoc, ← whiskerLeft_comp]
    · rw [repTensorLadderF_succ hq' k p hp]
      have hp2 := p.2
      have hp_le' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨(p.1 - 1) + 1, by omega⟩ := by
        simpa [show (⟨(p.1 - 1) + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] using hp_le
      exact fundTensorBraidRight_natural_tensor hq v
        (f := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_head_ne k p hp).symm)).hom)
        (g := repTensorLadderF hq' n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_tail k p hp).symm)).hom)
        (fundBraid_natural_eqToIso_left hq v (natWeightAdd_head_ne k p hp).symm)
        (by
          rw [comp_whiskerRight, Category.assoc,
            fundTensorBraidRight_natural_eqToIso hq v (natWeightAdd_tail k p hp).symm c,
            ← Category.assoc,
            fundTensorBraidRight_natural_repTensorLadderF hq v (fun j ↦ k j.succ)
              ⟨p.1 - 1, by omega⟩ hp_le' c,
            Category.assoc, ← whiskerLeft_comp])

theorem fundTensorBraidOne_natural_repTensorLadderE
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (c : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (_hp : 1 ≤ k ⟨p.1, by omega⟩),
      (fundObj hq.sub_inv_ne_zero n c ◁ repTensorLadderE hq.sub_inv_ne_zero n k p) ≫
        (fundTensorBraidOne hq v n c (natWeightSub k p)).hom =
      (fundTensorBraidOne hq v n c k).hom ≫
        (repTensorLadderE hq.sub_inv_ne_zero n k p ▷ fundObj hq.sub_inv_ne_zero n c)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, p, hp_le => by
    let hq' := hq.sub_inv_ne_zero
    by_cases hp : p.1 = 0
    · have hk0 : 1 ≤ k 0 := by
        simpa [show (⟨p.1, by omega⟩ : Fin (m + 2)) = 0 from Fin.ext hp] using hp_le
      let e0 := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_zero_0 k p hp).symm)).hom
      let e1 := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_zero_1 k p hp).symm)).hom
      let eT := (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_zero_tail k p hp).symm)).hom
      let f0 : fundTensorObj hq' n k ⟶
          fundTensorObj hq' n
            (finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ))) :=
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (repLadderE hq' n (k 0) (k 1) 1 ▷
            fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 - 1)) (fundObj hq' n (k 1 + 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).hom
      have hfun : finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ)) =
          natWeightSub k p := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
        · exact (natWeightSub_zero_0 k p hp).symm
        · exact (natWeightSub_zero_1 k p hp).symm
        · exact congrFun (natWeightSub_zero_tail k p hp).symm i''
      have he_eq : (e0 ⊗ₘ (e1 ⊗ₘ eT)) =
          (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom :=
        eqToIso_fundTensor_cons2 hq' (natWeightSub_zero_0 k p hp).symm
          (natWeightSub_zero_1 k p hp).symm (natWeightSub_zero_tail k p hp).symm hfun
      have hhead : (fundObj hq' n c ◁ f0) ≫
            (fundTensorBraidOne hq v n c
              (finCons (k 0 - 1) (finCons (k 1 + 1) (fun j : Fin m ↦ k j.succ.succ)))).hom =
          (fundTensorBraidOne hq v n c k).hom ≫ (f0 ▷ fundObj hq' n c) :=
        fundTensorBraidOne_natural_head2 hq v k (repLadderE hq' n (k 0) (k 1) 1)
          (fundBraid_natural_repLadderE_right hq v hk0 c)
      have hcomp : repTensorLadderE hq' n k p =
          f0 ≫ (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom := by
        rw [repTensorLadderE_zero hq' k p hp]
        exact congrArg (f0 ≫ ·) he_eq
      rw [hcomp, whiskerLeft_comp, Category.assoc,
        fundTensorBraidOne_natural_eqToIso hq v c hfun, ← Category.assoc, hhead,
        Category.assoc, ← comp_whiskerRight]
    · rw [repTensorLadderE_succ hq' k p hp]
      have hp_le' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨p.1 - 1, by omega⟩ := by
        have := p.2
        simpa [show (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ from
          Fin.ext (by dsimp; omega)] using hp_le
      exact fundTensorBraidOne_natural_tensor hq v (c := c)
        (f := (eqToIso (congrArg (fundObj hq' n) (natWeightSub_head_ne k p hp).symm)).hom)
        (g := repTensorLadderE hq' n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_tail k p hp).symm)).hom)
        (fundBraid_natural_eqToIso_right hq v (natWeightSub_head_ne k p hp).symm)
        (by
          rw [whiskerLeft_comp, Category.assoc,
            fundTensorBraidOne_natural_eqToIso hq v c (natWeightSub_tail k p hp).symm,
            ← Category.assoc,
            fundTensorBraidOne_natural_repTensorLadderE hq v c (fun j ↦ k j.succ)
              ⟨p.1 - 1, by omega⟩ hp_le',
            Category.assoc, ← comp_whiskerRight])

theorem fundTensorBraidOne_natural_repTensorLadderF
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (c : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (_hp : 1 ≤ k ⟨p.1 + 1, by omega⟩),
      (fundObj hq.sub_inv_ne_zero n c ◁ repTensorLadderF hq.sub_inv_ne_zero n k p) ≫
        (fundTensorBraidOne hq v n c (natWeightAdd k p)).hom =
      (fundTensorBraidOne hq v n c k).hom ≫
        (repTensorLadderF hq.sub_inv_ne_zero n k p ▷ fundObj hq.sub_inv_ne_zero n c)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, p, hp_le => by
    let hq' := hq.sub_inv_ne_zero
    by_cases hp : p.1 = 0
    · have hk1 : 1 ≤ k 1 := by
        simpa [show (⟨p.1 + 1, by omega⟩ : Fin (m + 2)) = 1 from
          Fin.ext (by simp [hp, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)])] using hp_le
      let e0 := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_zero_0 k p hp).symm)).hom
      let e1 := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_zero_1 k p hp).symm)).hom
      let eT := (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_zero_tail k p hp).symm)).hom
      let f0 : fundTensorObj hq' n k ⟶
          fundTensorObj hq' n
            (finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ))) :=
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (repLadderF hq' n (k 0) (k 1) 1 ▷
            fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 + 1)) (fundObj hq' n (k 1 - 1))
            (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).hom
      have hfun : finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ)) =
          natWeightAdd k p := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
        · exact (natWeightAdd_zero_0 k p hp).symm
        · exact (natWeightAdd_zero_1 k p hp).symm
        · exact congrFun (natWeightAdd_zero_tail k p hp).symm i''
      have he_eq : (e0 ⊗ₘ (e1 ⊗ₘ eT)) =
          (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom :=
        eqToIso_fundTensor_cons2 hq' (natWeightAdd_zero_0 k p hp).symm
          (natWeightAdd_zero_1 k p hp).symm (natWeightAdd_zero_tail k p hp).symm hfun
      have hhead : (fundObj hq' n c ◁ f0) ≫
            (fundTensorBraidOne hq v n c
              (finCons (k 0 + 1) (finCons (k 1 - 1) (fun j : Fin m ↦ k j.succ.succ)))).hom =
          (fundTensorBraidOne hq v n c k).hom ≫ (f0 ▷ fundObj hq' n c) :=
        fundTensorBraidOne_natural_head2 hq v k (repLadderF hq' n (k 0) (k 1) 1)
          (fundBraid_natural_repLadderF_right hq v hk1 c)
      have hcomp : repTensorLadderF hq' n k p =
          f0 ≫ (eqToIso (congrArg (fundTensorObj hq' n) hfun)).hom := by
        rw [repTensorLadderF_zero hq' k p hp]
        exact congrArg (f0 ≫ ·) he_eq
      rw [hcomp, whiskerLeft_comp, Category.assoc,
        fundTensorBraidOne_natural_eqToIso hq v c hfun, ← Category.assoc, hhead,
        Category.assoc, ← comp_whiskerRight]
    · rw [repTensorLadderF_succ hq' k p hp]
      have hp2 := p.2
      have hp_le' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨(p.1 - 1) + 1, by omega⟩ := by
        simpa [show (⟨(p.1 - 1) + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] using hp_le
      exact fundTensorBraidOne_natural_tensor hq v (c := c)
        (f := (eqToIso (congrArg (fundObj hq' n) (natWeightAdd_head_ne k p hp).symm)).hom)
        (g := repTensorLadderF hq' n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_tail k p hp).symm)).hom)
        (fundBraid_natural_eqToIso_right hq v (natWeightAdd_head_ne k p hp).symm)
        (by
          rw [whiskerLeft_comp, Category.assoc,
            fundTensorBraidOne_natural_eqToIso hq v c (natWeightAdd_tail k p hp).symm,
            ← Category.assoc,
            fundTensorBraidOne_natural_repTensorLadderF hq v c (fun j ↦ k j.succ)
              ⟨p.1 - 1, by omega⟩ hp_le',
            Category.assoc, ← comp_whiskerRight])

/-! ### 2. Padding isomorphisms on `fundTensorObj` and their braiding compatibility -/

/-- Canonical isomorphism eliminating a single leading `0`-strand in `fundTensorObj`. -/
def repElimZeroIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj hq n (finCons 0 k) ≅ fundTensorObj hq n k :=
  (fundObjZeroIso hq n ⊗ᵢ Iso.refl (fundTensorObj hq n k)) ≪≫ λ_ (fundTensorObj hq n k)

/-- Canonical isomorphism eliminating a single leading `n`-strand in `fundTensorObj`. -/
def repElimTopIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj hq n (finCons n k) ≅ fundTensorObj hq n k :=
  (fundObjTopIso hq n ⊗ᵢ Iso.refl (fundTensorObj hq n k)) ≪≫ λ_ (fundTensorObj hq n k)

private theorem repElimZeroIso_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    (repElimZeroIso hq n k).hom =
      ((fundObjZeroIso hq n).hom ▷ fundTensorObj hq n k) ≫ (λ_ (fundTensorObj hq n k)).hom := by
  change ((fundObjZeroIso hq n).hom ⊗ₘ 𝟙 (fundTensorObj hq n k)) ≫ _ = _
  rw [tensorHom_id]

private theorem repElimTopIso_hom (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    (repElimTopIso hq n k).hom =
      ((fundObjTopIso hq n).hom ▷ fundTensorObj hq n k) ≫ (λ_ (fundTensorObj hq n k)).hom := by
  change ((fundObjTopIso hq n).hom ⊗ₘ 𝟙 (fundTensorObj hq n k)) ≫ _ = _
  rw [tensorHom_id]

/-- Canonical isomorphism eliminating `a` leading `0`-strands in `fundTensorObj`. -/
def repPadZeroIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      fundTensorObj hq n (padZero a k) ≅ fundTensorObj hq n k
  | 0, _, k => Iso.refl (fundTensorObj hq n k)
  | a + 1, _, k => repElimZeroIso hq n (padZero a k) ≪≫ repPadZeroIso hq n a k

/-- Canonical isomorphism eliminating `b` leading `n`-strands in `fundTensorObj`. -/
def repPadTopIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      fundTensorObj hq n (padTop n b k) ≅ fundTensorObj hq n k
  | 0, _, k => Iso.refl (fundTensorObj hq n k)
  | b + 1, _, k => repElimTopIso hq n (padTop n b k) ≪≫ repPadTopIso hq n b k

/-- Canonical isomorphism eliminating `a` leading `0`-strands and `b` leading `n`-strands. -/
def repPad0nIso (hq : q - q⁻¹ ≠ 0) (n a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj hq n (pad0n n a b k) ≅ fundTensorObj hq n k :=
  repPadZeroIso hq n a (padTop n b k) ≪≫ repPadTopIso hq n b k

private theorem fundTensorBraidRight_natural_elimUnit (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} (d : ℕ) (k : Fin m → ℕ) (c : ℕ)
    (e : fundObj hq.sub_inv_ne_zero n d ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)))
    (f : fundTensorObj hq.sub_inv_ne_zero n (finCons d k) ⟶ fundTensorObj hq.sub_inv_ne_zero n k)
    (hf : f = (e.hom ▷ fundTensorObj hq.sub_inv_ne_zero n k) ≫
      (λ_ (fundTensorObj hq.sub_inv_ne_zero n k)).hom)
    (hbraid : (fundBraid hq v n d c).hom =
      (e.hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (λ_ (fundObj hq.sub_inv_ne_zero n c)).hom ≫
      (ρ_ (fundObj hq.sub_inv_ne_zero n c)).inv ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ e.inv)) :
    (f ▷ fundObj hq.sub_inv_ne_zero n c) ≫ (fundTensorBraidRight hq v n k c).hom =
      (fundTensorBraidRight hq v n (finCons d k) c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ f) := by
  subst hf
  let hq' := hq.sub_inv_ne_zero
  let D := fundObj hq' n d
  let K' := fundTensorObj hq' n k
  let C₀ := fundObj hq' n c
  let bK := (fundTensorBraidRight hq v n k c).hom
  rw [fundTensorBraidRight_succ_hom]
  change ((e.hom ▷ K' ≫ (λ_ K').hom) ▷ C₀) ≫ bK =
    (α_ D K' C₀).hom ≫ (D ◁ bK) ≫ (α_ D C₀ K').inv ≫ ((fundBraid hq v n d c).hom ▷ K') ≫
      (α_ C₀ D K').hom ≫ (C₀ ◁ (e.hom ▷ K' ≫ (λ_ K').hom))
  rw [hbraid]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hcancel : ((C₀ ◁ e.inv) ▷ K') ≫ (α_ C₀ D K').hom ≫ (C₀ ◁ (e.hom ▷ K')) =
      (α_ C₀ (𝟙_ _) K').hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  have hcancel' := congrArg (· ≫ (C₀ ◁ (λ_ K').hom)) hcancel
  simp only [Category.assoc] at hcancel'
  rw [hcancel']
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]
  congr 1
  have hunit : (α_ (𝟙_ _) K' C₀).hom ≫ (𝟙_ _ ◁ bK) ≫ (α_ (𝟙_ _) C₀ K').inv ≫
      ((λ_ C₀).hom ▷ K') ≫ ((ρ_ C₀).inv ▷ K') ≫ (α_ C₀ (𝟙_ _) K').hom ≫ (C₀ ◁ (λ_ K').hom) =
      ((λ_ K').hom ▷ C₀) ≫ bK := by
    have ha : (α_ (𝟙_ _) K' C₀).hom ≫ (𝟙_ _ ◁ bK) =
        ((λ_ K').hom ▷ C₀) ≫ (λ_ (K' ⊗ C₀)).inv ≫ (𝟙_ _ ◁ bK) := by
      rw [← Category.assoc]; congr 1; monoidal_coherence
    have ha' := congrArg (· ≫ (α_ (𝟙_ _) C₀ K').inv ≫ ((λ_ C₀).hom ▷ K') ≫
      ((ρ_ C₀).inv ▷ K') ≫ (α_ C₀ (𝟙_ _) K').hom ≫ (C₀ ◁ (λ_ K').hom)) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1
    rw [← leftUnitor_inv_naturality_assoc]
    have hb : (λ_ (C₀ ⊗ K')).inv ≫ (α_ (𝟙_ _) C₀ K').inv ≫ ((λ_ C₀).hom ▷ K') ≫
        ((ρ_ C₀).inv ▷ K') ≫ (α_ C₀ (𝟙_ _) K').hom ≫ (C₀ ◁ (λ_ K').hom) = 𝟙 (C₀ ⊗ K') := by
      monoidal_coherence
    rw [hb, Category.comp_id]
  exact hunit.symm

private theorem fundTensorBraidOne_natural_elimUnit (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {n m : ℕ} (c d : ℕ) (l : Fin m → ℕ)
    (e : fundObj hq.sub_inv_ne_zero n d ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)))
    (f : fundTensorObj hq.sub_inv_ne_zero n (finCons d l) ⟶ fundTensorObj hq.sub_inv_ne_zero n l)
    (hf : f = (e.hom ▷ fundTensorObj hq.sub_inv_ne_zero n l) ≫
      (λ_ (fundTensorObj hq.sub_inv_ne_zero n l)).hom)
    (hbraid : (fundBraid hq v n c d).hom =
      (fundObj hq.sub_inv_ne_zero n c ◁ e.hom) ≫
      (ρ_ (fundObj hq.sub_inv_ne_zero n c)).hom ≫
      (λ_ (fundObj hq.sub_inv_ne_zero n c)).inv ≫
      (e.inv ▷ fundObj hq.sub_inv_ne_zero n c)) :
    (fundObj hq.sub_inv_ne_zero n c ◁ f) ≫ (fundTensorBraidOne hq v n c l).hom =
      (fundTensorBraidOne hq v n c (finCons d l)).hom ≫
        (f ▷ fundObj hq.sub_inv_ne_zero n c) := by
  subst hf
  let hq' := hq.sub_inv_ne_zero
  let D := fundObj hq' n d
  let L := fundTensorObj hq' n l
  let C₀ := fundObj hq' n c
  let bL := (fundTensorBraidOne hq v n c l).hom
  rw [fundTensorBraidOne_succ_hom]
  change (C₀ ◁ (e.hom ▷ L ≫ (λ_ L).hom)) ≫ bL =
    (α_ C₀ D L).inv ≫ ((fundBraid hq v n c d).hom ▷ L) ≫ (α_ D C₀ L).hom ≫ (D ◁ bL) ≫
      (α_ D L C₀).inv ≫ ((e.hom ▷ L ≫ (λ_ L).hom) ▷ C₀)
  rw [hbraid]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have h1 : (α_ C₀ D L).inv ≫ ((C₀ ◁ e.hom) ▷ L) =
      (C₀ ◁ (e.hom ▷ L)) ≫ (α_ C₀ (𝟙_ _) L).inv := by
    rw [← associator_inv_naturality_middle]
  have h2 : ((e.inv ▷ C₀) ▷ L) ≫ (α_ D C₀ L).hom ≫ (D ◁ bL) ≫ (α_ D L C₀).inv ≫
      ((e.hom ▷ L) ▷ C₀) =
      (α_ (𝟙_ _) C₀ L).hom ≫ (𝟙_ _ ◁ bL) ≫ (α_ (𝟙_ _) L C₀).inv := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.comp_id]
  have h1' := congrArg (· ≫ ((ρ_ C₀).hom ▷ L) ≫ ((λ_ C₀).inv ▷ L) ≫ ((e.inv ▷ C₀) ▷ L) ≫
    (α_ D C₀ L).hom ≫ (D ◁ bL) ≫ (α_ D L C₀).inv ≫ ((e.hom ▷ L) ▷ C₀) ≫ ((λ_ L).hom ▷ C₀)) h1
  simp only [Category.assoc] at h1'
  rw [h1']
  congr 1
  have h2' := congrArg (· ≫ ((λ_ L).hom ▷ C₀)) h2
  simp only [Category.assoc] at h2'
  rw [h2']
  have hunit : (α_ C₀ (𝟙_ _) L).inv ≫ ((ρ_ C₀).hom ▷ L) ≫ ((λ_ C₀).inv ▷ L) ≫
      (α_ (𝟙_ _) C₀ L).hom ≫ (𝟙_ _ ◁ bL) ≫ (α_ (𝟙_ _) L C₀).inv ≫ ((λ_ L).hom ▷ C₀) =
      (C₀ ◁ (λ_ L).hom) ≫ bL := by
    have ha : (α_ C₀ (𝟙_ _) L).inv ≫ ((ρ_ C₀).hom ▷ L) ≫ ((λ_ C₀).inv ▷ L) ≫
        (α_ (𝟙_ _) C₀ L).hom = (C₀ ◁ (λ_ L).hom) ≫ (λ_ (C₀ ⊗ L)).inv := by monoidal_coherence
    have ha' := congrArg (· ≫ (𝟙_ _ ◁ bL) ≫ (α_ (𝟙_ _) L C₀).inv ≫ ((λ_ L).hom ▷ C₀)) ha
    simp only [Category.assoc] at ha'
    rw [ha']
    congr 1
    rw [← leftUnitor_inv_naturality_assoc]
    have hb : (λ_ (L ⊗ C₀)).inv ≫ (α_ (𝟙_ _) L C₀).inv ≫ ((λ_ L).hom ▷ C₀) = 𝟙 (L ⊗ C₀) := by
      monoidal_coherence
    rw [hb, Category.comp_id]
  exact hunit.symm

theorem fundTensorBraidRight_natural_repPad0nIso (hq : IsGenericQuantumParameter q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) (c : ℕ) :
    ((repPad0nIso hq.sub_inv_ne_zero n a b k).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight hq v n k c).hom =
    (fundTensorBraidRight hq v n (pad0n n a b k) c).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (repPad0nIso hq.sub_inv_ne_zero n a b k).hom) := by
  have hzero : ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ((repPadZeroIso hq.sub_inv_ne_zero n a k).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (fundTensorBraidRight hq v n k c).hom =
      (fundTensorBraidRight hq v n (padZero a k) c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (repPadZeroIso hq.sub_inv_ne_zero n a k).hom) := by
    intro a; induction a with
    | zero => intro _ _; simp [repPadZeroIso, padZero]
    | succ a ih =>
      intro m k
      change (((repElimZeroIso hq.sub_inv_ne_zero n (padZero a k)).hom ≫
          (repPadZeroIso hq.sub_inv_ne_zero n a k).hom) ▷ _) ≫ _ =
        (fundTensorBraidRight hq v n (finCons 0 (padZero a k)) c).hom ≫
          (fundObj hq.sub_inv_ne_zero n c ◁
            ((repElimZeroIso hq.sub_inv_ne_zero n (padZero a k)).hom ≫
              (repPadZeroIso hq.sub_inv_ne_zero n a k).hom))
      rw [comp_whiskerRight, Category.assoc, ih k, ← Category.assoc,
        fundTensorBraidRight_natural_elimUnit hq v 0 (padZero a k) c
          (fundObjZeroIso hq.sub_inv_ne_zero n)
          (repElimZeroIso hq.sub_inv_ne_zero n (padZero a k)).hom
          (repElimZeroIso_hom hq.sub_inv_ne_zero n (padZero a k))
          (fundBraid_zero_left hq v n c),
        Category.assoc, ← whiskerLeft_comp]
  have htop : ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ((repPadTopIso hq.sub_inv_ne_zero n b k).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (fundTensorBraidRight hq v n k c).hom =
      (fundTensorBraidRight hq v n (padTop n b k) c).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (repPadTopIso hq.sub_inv_ne_zero n b k).hom) := by
    intro b; induction b with
    | zero => intro _ _; simp [repPadTopIso, padTop]
    | succ b ih =>
      intro m k
      change (((repElimTopIso hq.sub_inv_ne_zero n (padTop n b k)).hom ≫
          (repPadTopIso hq.sub_inv_ne_zero n b k).hom) ▷ _) ≫ _ =
        (fundTensorBraidRight hq v n (finCons n (padTop n b k)) c).hom ≫
          (fundObj hq.sub_inv_ne_zero n c ◁
            ((repElimTopIso hq.sub_inv_ne_zero n (padTop n b k)).hom ≫
              (repPadTopIso hq.sub_inv_ne_zero n b k).hom))
      rw [comp_whiskerRight, Category.assoc, ih k, ← Category.assoc,
        fundTensorBraidRight_natural_elimUnit hq v n (padTop n b k) c
          (fundObjTopIso hq.sub_inv_ne_zero n)
          (repElimTopIso hq.sub_inv_ne_zero n (padTop n b k)).hom
          (repElimTopIso_hom hq.sub_inv_ne_zero n (padTop n b k))
          (fundBraid_top_left hq hv c),
        Category.assoc, ← whiskerLeft_comp]
  change (((repPadZeroIso hq.sub_inv_ne_zero n a (padTop n b k)).hom ≫
      (repPadTopIso hq.sub_inv_ne_zero n b k).hom) ▷ _) ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, htop b k, ← Category.assoc, hzero a (padTop n b k),
    Category.assoc, ← whiskerLeft_comp]
  rfl

theorem fundTensorBraidOne_natural_repPad0nIso (hq : IsGenericQuantumParameter q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (c a b : ℕ) {m : ℕ} (l : Fin m → ℕ) :
    (fundObj hq.sub_inv_ne_zero n c ◁ (repPad0nIso hq.sub_inv_ne_zero n a b l).hom) ≫
      (fundTensorBraidOne hq v n c l).hom =
    (fundTensorBraidOne hq v n c (pad0n n a b l)).hom ≫
      ((repPad0nIso hq.sub_inv_ne_zero n a b l).hom ▷ fundObj hq.sub_inv_ne_zero n c) := by
  have hzero : ∀ (a : ℕ) {m : ℕ} (l : Fin m → ℕ),
      (fundObj hq.sub_inv_ne_zero n c ◁ (repPadZeroIso hq.sub_inv_ne_zero n a l).hom) ≫
        (fundTensorBraidOne hq v n c l).hom =
      (fundTensorBraidOne hq v n c (padZero a l)).hom ≫
        ((repPadZeroIso hq.sub_inv_ne_zero n a l).hom ▷ fundObj hq.sub_inv_ne_zero n c) := by
    intro a; induction a with
    | zero => intro _ _; simp [repPadZeroIso, padZero]
    | succ a ih =>
      intro m l
      change (_ ◁ ((repElimZeroIso hq.sub_inv_ne_zero n (padZero a l)).hom ≫
          (repPadZeroIso hq.sub_inv_ne_zero n a l).hom)) ≫ _ =
        (fundTensorBraidOne hq v n c (finCons 0 (padZero a l))).hom ≫
          (((repElimZeroIso hq.sub_inv_ne_zero n (padZero a l)).hom ≫
            (repPadZeroIso hq.sub_inv_ne_zero n a l).hom) ▷ fundObj hq.sub_inv_ne_zero n c)
      rw [whiskerLeft_comp, Category.assoc, ih l, ← Category.assoc,
        fundTensorBraidOne_natural_elimUnit hq v c 0 (padZero a l)
          (fundObjZeroIso hq.sub_inv_ne_zero n)
          (repElimZeroIso hq.sub_inv_ne_zero n (padZero a l)).hom
          (repElimZeroIso_hom hq.sub_inv_ne_zero n (padZero a l))
          (fundBraid_zero_right hq v n c),
        Category.assoc, ← comp_whiskerRight]
  have htop : ∀ (b : ℕ) {m : ℕ} (l : Fin m → ℕ),
      (fundObj hq.sub_inv_ne_zero n c ◁ (repPadTopIso hq.sub_inv_ne_zero n b l).hom) ≫
        (fundTensorBraidOne hq v n c l).hom =
      (fundTensorBraidOne hq v n c (padTop n b l)).hom ≫
        ((repPadTopIso hq.sub_inv_ne_zero n b l).hom ▷ fundObj hq.sub_inv_ne_zero n c) := by
    intro b; induction b with
    | zero => intro _ _; simp [repPadTopIso, padTop]
    | succ b ih =>
      intro m l
      change (_ ◁ ((repElimTopIso hq.sub_inv_ne_zero n (padTop n b l)).hom ≫
          (repPadTopIso hq.sub_inv_ne_zero n b l).hom)) ≫ _ =
        (fundTensorBraidOne hq v n c (finCons n (padTop n b l))).hom ≫
          (((repElimTopIso hq.sub_inv_ne_zero n (padTop n b l)).hom ≫
            (repPadTopIso hq.sub_inv_ne_zero n b l).hom) ▷ fundObj hq.sub_inv_ne_zero n c)
      rw [whiskerLeft_comp, Category.assoc, ih l, ← Category.assoc,
        fundTensorBraidOne_natural_elimUnit hq v c n (padTop n b l)
          (fundObjTopIso hq.sub_inv_ne_zero n)
          (repElimTopIso hq.sub_inv_ne_zero n (padTop n b l)).hom
          (repElimTopIso_hom hq.sub_inv_ne_zero n (padTop n b l))
          (fundBraid_top_right hq hv c),
        Category.assoc, ← comp_whiskerRight]
  change (_ ◁ ((repPadZeroIso hq.sub_inv_ne_zero n a (padTop n b l)).hom ≫
      (repPadTopIso hq.sub_inv_ne_zero n b l).hom)) ≫ _ = _
  rw [whiskerLeft_comp, Category.assoc, htop b l, ← Category.assoc, hzero a (padTop n b l),
    Category.assoc, ← comp_whiskerRight]
  rfl

end LadderAndPaddingNaturality

end Papers.arxiv_1210_6437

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
1. The rungs `qExtRungE`, `qExtRungF` on two strands and `repTensorRungE`, `repTensorRungF` at
   any position of a tensor product of fundamental representations, for all endpoint labels.
2. `0`- and `n`-strand left-padding isomorphisms `repPad0nIso` (when `(v : K) ^ n = q`).

Each statement is proved once, for `fundTensorBraidRightOf` at an arbitrary Hecke Yang–Baxter
operator (`IsHeckeYangBaxter`). The normalized $R$-matrix gives the statements for
`fundTensorBraidRight`; its inverse gives, after inverting the isomorphisms, the statements for
`fundTensorBraidOne` (`fundTensorBraidOne_eq_symm`).

These are the generator cases of the naturality of the braiding on the image of the ladder
functor, which `BraidingRepCat` assembles into the braided structure of Theorem 6.2.1.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section MonoidalLadderHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Polymorphic helper for left-naturality of a 2-strand braiding across a `qExtRungE`-shaped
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
  calc _ = 𝟙 _ ⊗≫ (Δ ▷ B) ▷ C₀ ⊗≫ A' ◁ (M ▷ C₀ ≫ bBSC) ⊗≫ bA'C ▷ BS ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Δ ▷ (B ⊗ C₀) ≫ (A' ⊗ S) ◁ bBC) ⊗≫ A' ◁ (bSC ▷ B) ⊗≫
        ((A' ⊗ C₀) ◁ M ≫ bA'C ▷ BS) ⊗≫ 𝟙 _ := by
      rw [hM]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ bBC ⊗≫ ((Δ ▷ C₀) ≫ (α_ A' S C₀).hom ≫ (A' ◁ bSC) ≫ (α_ A' C₀ S).inv ≫
        (bA'C ▷ S) ≫ (α_ C₀ A' S).hom) ▷ B ⊗≫ C₀ ◁ (A' ◁ M) ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whisker_exchange Δ bBC, MonoidalCategory.whisker_exchange bA'C M]
      monoidal
    _ = _ := by
      rw [hΔ]
      monoidal

/-- Polymorphic helper for left-naturality of a 2-strand braiding across a `qExtRungF`-shaped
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
  calc _ = 𝟙 _ ⊗≫ A ◁ (Δ ▷ C₀) ⊗≫ (M ▷ (B' ⊗ C₀) ≫ AR ◁ bB'C) ⊗≫ bARC ▷ B' ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (Δ ▷ C₀ ≫ (α_ R B' C₀).hom ≫ R ◁ bB'C ≫ (α_ R C₀ B').inv) ⊗≫
        (M ▷ C₀ ≫ bARC) ▷ B' ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whisker_exchange M bB'C]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((Δ ▷ C₀) ≫ (α_ R B' C₀).hom ≫ (R ◁ bB'C) ≫ (α_ R C₀ B').inv ≫
        (bRC ▷ B') ≫ (α_ C₀ R B').hom) ⊗≫ bAC ▷ (R ⊗ B') ⊗≫ C₀ ◁ (M ▷ B') ⊗≫ 𝟙 _ := by
      rw [hM]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ bBC ⊗≫ ((A ⊗ C₀) ◁ Δ ≫ bAC ▷ (R ⊗ B')) ⊗≫ C₀ ◁ (M ▷ B') ⊗≫ 𝟙 _ := by
      rw [hΔ]
      monoidal
    _ = _ := by
      rw [MonoidalCategory.whisker_exchange]
      monoidal

/-- Polymorphic helper factoring a right-braiding past `X ⊗ (Y ⊗ T)` through `(X ⊗ Y) ⊗ T`. -/
private theorem monoidal_braidRight_head2_factor {X Y T C₀ : C}
    (bX : X ⊗ C₀ ⟶ C₀ ⊗ X) (bY : Y ⊗ C₀ ⟶ C₀ ⊗ Y) (bT : T ⊗ C₀ ⟶ C₀ ⊗ T) :
    (α_ X (Y ⊗ T) C₀).hom ≫
      (X ◁ ((α_ Y T C₀).hom ≫ (Y ◁ bT) ≫ (α_ Y C₀ T).inv ≫ (bY ▷ T) ≫ (α_ C₀ Y T).hom)) ≫
      (α_ X C₀ (Y ⊗ T)).inv ≫ (bX ▷ (Y ⊗ T)) ≫ (α_ C₀ X (Y ⊗ T)).hom =
    ((α_ X Y T).inv ▷ C₀) ≫ (α_ (X ⊗ Y) T C₀).hom ≫ ((X ⊗ Y) ◁ bT) ≫ (α_ (X ⊗ Y) C₀ T).inv ≫
      (((α_ X Y C₀).hom ≫ (X ◁ bY) ≫ (α_ X C₀ Y).inv ≫ (bX ▷ Y) ≫ (α_ C₀ X Y).hom) ▷ T) ≫
      (α_ C₀ (X ⊗ Y) T).hom ≫ (C₀ ◁ (α_ X Y T).hom) := by
  monoidal

omit [MonoidalCategory C] in
/-- A naturality square against isomorphisms can be read backwards along their inverses. -/
private theorem comp_symm_hom_of_comp_hom {X Y X' Y' : C} {e : X ≅ Y} {e' : X' ≅ Y'}
    {g : X ⟶ X'} {h : Y ⟶ Y'} (w : g ≫ e'.hom = e.hom ≫ h) :
    h ≫ e'.symm.hom = e.symm.hom ≫ g := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, w]

/-- Naturality of moving two strands past a third one by isomorphisms, read backwards along the
inverse isomorphisms: it is naturality of moving the third strand past the two. -/
private theorem monoidal_braid_two_inv {A B A' B' C₀ : C} {f : A ⊗ B ⟶ A' ⊗ B'}
    {bA : A ⊗ C₀ ≅ C₀ ⊗ A} {bB : B ⊗ C₀ ≅ C₀ ⊗ B}
    {bA' : A' ⊗ C₀ ≅ C₀ ⊗ A'} {bB' : B' ⊗ C₀ ≅ C₀ ⊗ B'}
    (h : (f ▷ C₀) ≫ (α_ A' B' C₀).hom ≫ (A' ◁ bB'.hom) ≫ (α_ A' C₀ B').inv ≫
        (bA'.hom ▷ B') ≫ (α_ C₀ A' B').hom =
      (α_ A B C₀).hom ≫ (A ◁ bB.hom) ≫ (α_ A C₀ B).inv ≫ (bA.hom ▷ B) ≫ (α_ C₀ A B).hom ≫
        (C₀ ◁ f)) :
    (C₀ ◁ f) ≫ (α_ C₀ A' B').inv ≫ (bA'.inv ▷ B') ≫ (α_ A' C₀ B').hom ≫
        (A' ◁ bB'.inv) ≫ (α_ A' B' C₀).inv =
      (α_ C₀ A B).inv ≫ (bA.inv ▷ B) ≫ (α_ A C₀ B).hom ≫ (A ◁ bB.inv) ≫ (α_ A B C₀).inv ≫
        (f ▷ C₀) := by
  let P := α_ A B C₀ ≪≫ whiskerLeftIso A bB ≪≫ (α_ A C₀ B).symm ≪≫ whiskerRightIso bA B ≪≫
    α_ C₀ A B
  let P' := α_ A' B' C₀ ≪≫ whiskerLeftIso A' bB' ≪≫ (α_ A' C₀ B').symm ≪≫
    whiskerRightIso bA' B' ≪≫ α_ C₀ A' B'
  have h' : (f ▷ C₀) ≫ P'.hom = P.hom ≫ (C₀ ◁ f) := by simpa [P, P'] using h
  simpa [P, P'] using comp_symm_hom_of_comp_hom h'


end MonoidalLadderHelpers

section LadderAndPaddingNaturality

variable {K : Type u} [Field K] {q : K}

/-! ### Padding isomorphisms on `fundTensorObj` and their braiding compatibility -/

/-- Canonical isomorphism eliminating a single leading `0`-strand in `fundTensorObj`. -/
def repElimZeroIso (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj K q n (finCons 0 k) ≅ fundTensorObj K q n k :=
  (fundObjZeroIso q n ⊗ᵢ Iso.refl (fundTensorObj K q n k)) ≪≫ λ_ (fundTensorObj K q n k)

/-- Canonical isomorphism eliminating a single leading `n`-strand in `fundTensorObj`. -/
def repElimTopIso (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj K q n (finCons n k) ≅ fundTensorObj K q n k :=
  (fundObjTopIso q n ⊗ᵢ Iso.refl (fundTensorObj K q n k)) ≪≫ λ_ (fundTensorObj K q n k)

private theorem repElimZeroIso_hom (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    (repElimZeroIso q n k).hom =
      ((fundObjZeroIso q n).hom ▷ fundTensorObj K q n k) ≫ (λ_ (fundTensorObj K q n k)).hom := by
  -- Unfold repElimZeroIso, Iso.trans_hom, tensorIso_hom, and finCons 0 k 0 = 0
  change ((fundObjZeroIso q n).hom ⊗ₘ 𝟙 (fundTensorObj K q n k)) ≫ _ = _
  rw [tensorHom_id]

private theorem repElimTopIso_hom (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    (repElimTopIso q n k).hom =
      ((fundObjTopIso q n).hom ▷ fundTensorObj K q n k) ≫ (λ_ (fundTensorObj K q n k)).hom := by
  -- Unfold repElimTopIso, Iso.trans_hom, tensorIso_hom, and finCons n k 0 = n
  change ((fundObjTopIso q n).hom ⊗ₘ 𝟙 (fundTensorObj K q n k)) ≫ _ = _
  rw [tensorHom_id]

/-- Canonical isomorphism eliminating `a` leading `0`-strands in `fundTensorObj`. -/
def repPadZeroIso (q : K) (n : ℕ) :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      fundTensorObj K q n (padZero a k) ≅ fundTensorObj K q n k
  | 0, _, k => Iso.refl (fundTensorObj K q n k)
  | a + 1, _, k => repElimZeroIso q n (padZero a k) ≪≫ repPadZeroIso q n a k

/-- Canonical isomorphism eliminating `b` leading `n`-strands in `fundTensorObj`. -/
def repPadTopIso (q : K) (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      fundTensorObj K q n (padTop n b k) ≅ fundTensorObj K q n k
  | 0, _, k => Iso.refl (fundTensorObj K q n k)
  | b + 1, _, k => repElimTopIso q n (padTop n b k) ≪≫ repPadTopIso q n b k

/-- Canonical isomorphism eliminating `a` leading `0`-strands and `b` leading `n`-strands. -/
def repPad0nIso (q : K) (n a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    fundTensorObj K q n (pad0n n a b k) ≅ fundTensorObj K q n k :=
  repPadZeroIso q n a (padTop n b k) ≪≫ repPadTopIso q n b k

section Of

variable (hq : IsGenericQuantumParameter q) {n : ℕ}
  {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}
  (hR : IsHeckeYangBaxter n R)

private theorem fundTensorBraidRightOf_natural_tensor
    {m : ℕ} {k₁ k₂ : Fin (m + 1) → ℕ} {c : ℕ}
    (f : fundObj K q n (k₁ 0) ⟶ fundObj K q n (k₂ 0))
    (g : fundTensorObj K q n (fun j : Fin m ↦ k₁ j.succ) ⟶
      fundTensorObj K q n (fun j : Fin m ↦ k₂ j.succ))
    (hf : (f ▷ fundObj K q n c) ≫ (fundBraidOf hq hR (k₂ 0) c).hom =
      (fundBraidOf hq hR (k₁ 0) c).hom ≫ (fundObj K q n c ◁ f))
    (hg : (g ▷ fundObj K q n c) ≫
        (fundTensorBraidRightOf hq hR (fun j : Fin m ↦ k₂ j.succ) c).hom =
      (fundTensorBraidRightOf hq hR (fun j : Fin m ↦ k₁ j.succ) c).hom ≫
        (fundObj K q n c ◁ g)) :
    ((f ⊗ₘ g) ▷ fundObj K q n c) ≫ (fundTensorBraidRightOf hq hR k₂ c).hom =
      (fundTensorBraidRightOf hq hR k₁ c).hom ≫ (fundObj K q n c ◁ (f ⊗ₘ g)) := by
  have h := (fundTensor K q n).braidRight_naturality_cons (c := fundBraidOf hq hR) (k := k₁)
    (k' := k₂) c f g hf (by simpa only [fundTensorBraidRightOf_eq_braidRight] using hg)
  have e : ((fundTensor K q n).consIso k₁).hom ≫ (f ⊗ₘ g) ≫ ((fundTensor K q n).consIso k₂).inv =
      f ⊗ₘ g := (Category.id_comp _).trans (Category.comp_id _)
  rw [e] at h
  rw [fundTensorBraidRightOf_eq_braidRight, fundTensorBraidRightOf_eq_braidRight]
  exact h

private theorem fundTensorBraidRightOf_natural_head2
    {m : ℕ} (k : Fin (m + 2) → ℕ) {a' b' c : ℕ}
    (f : fundObj K q n (k 0) ⊗ fundObj K q n (k 1) ⟶
      fundObj K q n a' ⊗ fundObj K q n b')
    (hf : (f ▷ fundObj K q n c) ≫
        (α_ (fundObj K q n a') (fundObj K q n b')
          (fundObj K q n c)).hom ≫
        (fundObj K q n a' ◁ (fundBraidOf hq hR b' c).hom) ≫
        (α_ (fundObj K q n a') (fundObj K q n c)
          (fundObj K q n b')).inv ≫
        ((fundBraidOf hq hR a' c).hom ▷ fundObj K q n b') ≫
        (α_ (fundObj K q n c) (fundObj K q n a')
          (fundObj K q n b')).hom =
      (α_ (fundObj K q n (k 0)) (fundObj K q n (k 1))
        (fundObj K q n c)).hom ≫
      (fundObj K q n (k 0) ◁ (fundBraidOf hq hR (k 1) c).hom) ≫
      (α_ (fundObj K q n (k 0)) (fundObj K q n c)
        (fundObj K q n (k 1))).inv ≫
      ((fundBraidOf hq hR (k 0) c).hom ▷ fundObj K q n (k 1)) ≫
      (α_ (fundObj K q n c) (fundObj K q n (k 0))
        (fundObj K q n (k 1))).hom ≫
      (fundObj K q n c ◁ f)) :
    (((α_ (fundObj K q n (k 0)) (fundObj K q n (k 1))
          (fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
        (f ▷ fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
        (α_ (fundObj K q n a') (fundObj K q n b')
          (fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ))).hom) ▷
        fundObj K q n c) ≫
      (fundTensorBraidRightOf hq hR
        (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ))) c).hom =
    (fundTensorBraidRightOf hq hR k c).hom ≫
      (fundObj K q n c ◁
        ((α_ (fundObj K q n (k 0)) (fundObj K q n (k 1))
            (fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
          (f ▷ fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
          (α_ (fundObj K q n a') (fundObj K q n b')
            (fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ))).hom)) := by
  have hfactor : ∀ (w : Fin (m + 2) → ℕ),
      (fundTensorBraidRightOf hq hR w c).hom =
        ((α_ (fundObj K q n (w 0)) (fundObj K q n (w 1))
          (fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ))).inv ▷
            fundObj K q n c) ≫
        (α_ (fundObj K q n (w 0) ⊗ fundObj K q n (w 1))
          (fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ))
          (fundObj K q n c)).hom ≫
        ((fundObj K q n (w 0) ⊗ fundObj K q n (w 1)) ◁
          (fundTensorBraidRightOf hq hR (fun j : Fin m ↦ w j.succ.succ) c).hom) ≫
        (α_ (fundObj K q n (w 0) ⊗ fundObj K q n (w 1))
          (fundObj K q n c)
          (fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ))).inv ≫
        (((α_ (fundObj K q n (w 0)) (fundObj K q n (w 1))
            (fundObj K q n c)).hom ≫
          (fundObj K q n (w 0) ◁ (fundBraidOf hq hR (w 1) c).hom) ≫
          (α_ (fundObj K q n (w 0)) (fundObj K q n c)
            (fundObj K q n (w 1))).inv ≫
          ((fundBraidOf hq hR (w 0) c).hom ▷ fundObj K q n (w 1)) ≫
          (α_ (fundObj K q n c) (fundObj K q n (w 0))
            (fundObj K q n (w 1))).hom) ▷
          fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ)) ≫
        (α_ (fundObj K q n c)
          (fundObj K q n (w 0) ⊗ fundObj K q n (w 1))
          (fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ))).hom ≫
        (fundObj K q n c ◁
          (α_ (fundObj K q n (w 0)) (fundObj K q n (w 1))
            (fundTensorObj K q n (fun j : Fin m ↦ w j.succ.succ))).hom) := by
    intro w
    rw [fundTensorBraidRightOf_succ_hom, fundTensorBraidRightOf_succ_hom]
    exact monoidal_braidRight_head2_factor (fundBraidOf hq hR (w 0) c).hom
      (fundBraidOf hq hR (w 1) c).hom
      (fundTensorBraidRightOf hq hR (fun j : Fin m ↦ w j.succ.succ) c).hom
  rw [hfactor (finCons a' (finCons b' (fun j : Fin m ↦ k j.succ.succ))), hfactor k]
  simp only [finCons_zero, finCons_one, finCons_succ]
  -- Unfold fundTensorObj on m + 2 length so associators match whiskered f
  change ((((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom) ▷ _) ≫ _) =
    _ ≫ (_ ◁ ((α_ _ _ _).inv ≫ (f ▷ _) ≫ (α_ _ _ _).hom))
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc (f := (α_ _ _ _).hom), Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  have hf' := congrArg (· ▷ fundTensorObj K q n (fun j : Fin m ↦ k j.succ.succ)) hf
  simp only [comp_whiskerRight] at hf'
  rw [reassoc_of% hf']
  rw [associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (f := (α_ _ _ _).hom) (g := (α_ _ _ _).inv),
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- Moving two strands past a third on the right by `fundBraidOf` is natural with respect to the
rung $E^{(s)}$, for all endpoint labels. -/
theorem fundBraidOf_natural_qExtRungE_left
    (s a b a' b' c : ℕ) :
    (qExtRungE q n s a b a' b' ▷ fundObj K q n c) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraidOf hq hR b' c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraidOf hq hR a' c).hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraidOf hq hR b c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraidOf hq hR a c).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n c ◁ qExtRungE q n s a b a' b') :=
  monoidal_ladderE_braid_left _ _ _ _ (fundBraidOf hq hR s c).hom _ _
    (fundBraidOf_natural_qExtSplit_left hq hR a a' s c)
    (fundBraidOf_natural_qExtMerge_left hq hR s b b' c)

/-- Moving two strands past a third on the right by `fundBraidOf` is natural with respect to the
rung $F^{(r)}$, for all endpoint labels. -/
theorem fundBraidOf_natural_qExtRungF_left
    (r a b a' b' c : ℕ) :
    (qExtRungF q n r a b a' b' ▷ fundObj K q n c) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraidOf hq hR b' c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraidOf hq hR a' c).hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraidOf hq hR b c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraidOf hq hR a c).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n c ◁ qExtRungF q n r a b a' b') :=
  monoidal_ladderF_braid_left _ _ _ (fundBraidOf hq hR r c).hom _ _ _
    (fundBraidOf_natural_qExtSplit_left hq hR b r b' c)
    (fundBraidOf_natural_qExtMerge_left hq hR a r a' c)

private theorem fundBraidOf_natural_fundStrandId_left
    (a b c : ℕ) :
    (fundStrandId q n a b ▷ fundObj K q n c) ≫
      (fundBraidOf hq hR b c).hom =
      (fundBraidOf hq hR a c).hom ≫
        (fundObj K q n c ◁ fundStrandId q n a b) := by
  by_cases h : a = b
  · subst h
    rw [fundStrandId_self, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  · rw [fundStrandId_eq_zero h, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

private theorem eq_finCons_finCons {m : ℕ} {k l : Fin (m + 2) → ℕ}
    (h : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ) :
    l = finCons (l 0) (finCons (l 1) (fun j : Fin m ↦ k j.succ.succ)) :=
  funext fun j ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun i ↦ (congrFun h i).symm) j) j

/-- `fundTensorBraidRightOf` is natural with respect to the rung $F^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidRightOf_natural_repTensorRungF :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) (c : ℕ),
      (repTensorRungF q n p r k l ▷ fundObj K q n c) ≫
        (fundTensorBraidRightOf hq hR l c).hom =
      (fundTensorBraidRightOf hq hR k c).hom ≫
        (fundObj K q n c ◁ repTensorRungF q n p r k l)
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, _⟩, r, k, l, c => by
    by_cases ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ
    · have hl := eq_finCons_finCons ht
      generalize l 0 = a' at hl
      generalize l 1 = b' at hl
      subst hl
      have key := fundTensorBraidRightOf_natural_head2 hq hR k
        (qExtRungF q n r (k 0) (k 1) a' b')
        (fundBraidOf_natural_qExtRungF_left hq hR r (k 0) (k 1) a' b' c)
      rw [repTensorRungF_head]
      rw [← tensorHom_id] at key
      exact (fundTensorId_self (q := q) n fun j : Fin m ↦ k j.succ.succ) ▸ key
    · rw [repTensorRungF_eq_zero n _ r (fun hc ↦ ht (funext fun j ↦ by
        simpa [simpleRoot] using (hc j.succ.succ).symm)), MonoidalPreadditive.zero_whiskerRight,
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  | m + 2, ⟨p + 1, hp⟩, r, k, l, c => by
    rw [repTensorRungF_tail]
    exact fundTensorBraidRightOf_natural_tensor hq hR _ _
      (fundBraidOf_natural_fundStrandId_left hq hR (k 0) (l 0) c)
      (fundTensorBraidRightOf_natural_repTensorRungF (m := m + 1) ⟨p, by omega⟩ r
        (fun j ↦ k j.succ) (fun j ↦ l j.succ) c)

/-- `fundTensorBraidRightOf` is natural with respect to the rung $E^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidRightOf_natural_repTensorRungE :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) (c : ℕ),
      (repTensorRungE q n p r k l ▷ fundObj K q n c) ≫
        (fundTensorBraidRightOf hq hR l c).hom =
      (fundTensorBraidRightOf hq hR k c).hom ≫
        (fundObj K q n c ◁ repTensorRungE q n p r k l)
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, _⟩, r, k, l, c => by
    by_cases ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ
    · have hl := eq_finCons_finCons ht
      generalize l 0 = a' at hl
      generalize l 1 = b' at hl
      subst hl
      have key := fundTensorBraidRightOf_natural_head2 hq hR k
        (qExtRungE q n r (k 0) (k 1) a' b')
        (fundBraidOf_natural_qExtRungE_left hq hR r (k 0) (k 1) a' b' c)
      rw [repTensorRungE_head]
      rw [← tensorHom_id] at key
      exact (fundTensorId_self (q := q) n fun j : Fin m ↦ k j.succ.succ) ▸ key
    · rw [repTensorRungE_eq_zero n _ r (fun hc ↦ ht (funext fun j ↦ by
        simpa [simpleRoot] using (hc j.succ.succ).symm)), MonoidalPreadditive.zero_whiskerRight,
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  | m + 2, ⟨p + 1, hp⟩, r, k, l, c => by
    rw [repTensorRungE_tail]
    exact fundTensorBraidRightOf_natural_tensor hq hR _ _
      (fundBraidOf_natural_fundStrandId_left hq hR (k 0) (l 0) c)
      (fundTensorBraidRightOf_natural_repTensorRungE (m := m + 1) ⟨p, by omega⟩ r
        (fun j ↦ k j.succ) (fun j ↦ l j.succ) c)

private theorem fundTensorBraidRightOf_natural_elimUnit
    {m : ℕ} (d : ℕ) (k : Fin m → ℕ) (c : ℕ)
    (e : fundObj K q n d ≅ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)))
    (f : fundTensorObj K q n (finCons d k) ⟶ fundTensorObj K q n k)
    (hf : f = (e.hom ▷ fundTensorObj K q n k) ≫
      (λ_ (fundTensorObj K q n k)).hom)
    (hbraid : (fundBraidOf hq hR d c).hom =
      (e.hom ▷ fundObj K q n c) ≫
      (λ_ (fundObj K q n c)).hom ≫
      (ρ_ (fundObj K q n c)).inv ≫
      (fundObj K q n c ◁ e.inv)) :
    (f ▷ fundObj K q n c) ≫ (fundTensorBraidRightOf hq hR k c).hom =
      (fundTensorBraidRightOf hq hR (finCons d k) c).hom ≫
        (fundObj K q n c ◁ f) := by
  subst hf
  let D := fundObj K q n d
  let K' := fundTensorObj K q n k
  let C₀ := fundObj K q n c
  let bK := (fundTensorBraidRightOf hq hR k c).hom
  rw [fundTensorBraidRightOf_succ_hom]
  -- Unfold fundTensorObj on finCons d k and fold into local abbreviations D, K', C₀, bK
  change ((e.hom ▷ K' ≫ (λ_ K').hom) ▷ C₀) ≫ bK =
    (α_ D K' C₀).hom ≫ (D ◁ bK) ≫ (α_ D C₀ K').inv ≫ ((fundBraidOf hq hR d c).hom ▷ K') ≫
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

/-- `fundTensorBraidRightOf` is natural with respect to padding the sequence with labels $0$ and
$n$, provided the Yang–Baxter operator moves the top exterior power
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past any strand by unitors. -/
theorem fundTensorBraidRightOf_natural_repPad0nIso
    (htop : ∀ c : ℕ, (fundBraidOf hq hR n c).hom =
      ((fundObjTopIso q n).hom ▷ fundObj K q n c) ≫ (λ_ (fundObj K q n c)).hom ≫
        (ρ_ (fundObj K q n c)).inv ≫ (fundObj K q n c ◁ (fundObjTopIso q n).inv))
    (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) (c : ℕ) :
    ((repPad0nIso q n a b k).hom ▷ fundObj K q n c) ≫
      (fundTensorBraidRightOf hq hR k c).hom =
    (fundTensorBraidRightOf hq hR (pad0n n a b k) c).hom ≫
      (fundObj K q n c ◁ (repPad0nIso q n a b k).hom) := by
  have hzero : ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ((repPadZeroIso q n a k).hom ▷ fundObj K q n c) ≫
        (fundTensorBraidRightOf hq hR k c).hom =
      (fundTensorBraidRightOf hq hR (padZero a k) c).hom ≫
        (fundObj K q n c ◁ (repPadZeroIso q n a k).hom) := by
    intro a; induction a with
    | zero => intro _ _; simp [repPadZeroIso, padZero]
    | succ a ih =>
      intro m k
      dsimp only [repPadZeroIso, padZero, Iso.trans_hom]
      rw [comp_whiskerRight, Category.assoc, ih k, ← Category.assoc,
        fundTensorBraidRightOf_natural_elimUnit hq hR 0 (padZero a k) c
          (fundObjZeroIso q n)
          (repElimZeroIso q n (padZero a k)).hom
          (repElimZeroIso_hom n (padZero a k))
          (fundBraidOf_zero_left hq hR c),
        Category.assoc, ← whiskerLeft_comp]
  have htop : ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ((repPadTopIso q n b k).hom ▷ fundObj K q n c) ≫
        (fundTensorBraidRightOf hq hR k c).hom =
      (fundTensorBraidRightOf hq hR (padTop n b k) c).hom ≫
        (fundObj K q n c ◁ (repPadTopIso q n b k).hom) := by
    intro b; induction b with
    | zero => intro _ _; simp [repPadTopIso, padTop]
    | succ b ih =>
      intro m k
      dsimp only [repPadTopIso, padTop, Iso.trans_hom]
      rw [comp_whiskerRight, Category.assoc, ih k, ← Category.assoc,
        fundTensorBraidRightOf_natural_elimUnit hq hR n (padTop n b k) c
          (fundObjTopIso q n)
          (repElimTopIso q n (padTop n b k)).hom
          (repElimTopIso_hom n (padTop n b k))
          (htop c),
        Category.assoc, ← whiskerLeft_comp]
  dsimp only [repPad0nIso, pad0n, Iso.trans_hom]
  rw [comp_whiskerRight, Category.assoc, htop b k, ← Category.assoc, hzero a (padTop n b k),
    Category.assoc, ← whiskerLeft_comp]

end Of

/-! ### The braiding and its inverse

The statements for the braiding are the general ones at the normalized $R$-matrix; the statements
with the single strand on the left are the general ones at its inverse, read backwards. -/

/-- The braiding of two strands past a third on the right is natural with respect to the rung
$E^{(s)}$, for all endpoint labels. -/
theorem fundBraid_natural_qExtRungE_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n s a b a' b' c : ℕ) :
    (qExtRungE q n s a b a' b' ▷ fundObj K q n c) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraid hq v n b' c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n a' c).hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraid hq v n b c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n a c).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n c ◁ qExtRungE q n s a b a' b') := by
  simp only [fundBraid_eq_fundBraidOf]
  exact fundBraidOf_natural_qExtRungE_left hq _ s a b a' b' c

/-- The braiding of two strands past a third on the right is natural with respect to the rung
$F^{(r)}$, for all endpoint labels. -/
theorem fundBraid_natural_qExtRungF_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n r a b a' b' c : ℕ) :
    (qExtRungF q n r a b a' b' ▷ fundObj K q n c) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraid hq v n b' c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n a' c).hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraid hq v n b c).hom) ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n a c).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n c ◁ qExtRungF q n r a b a' b') := by
  simp only [fundBraid_eq_fundBraidOf]
  exact fundBraidOf_natural_qExtRungF_left hq _ r a b a' b' c

/-- The braiding of a strand past two strands on the right is natural with respect to the rung
$E^{(s)}$, for all endpoint labels. -/
theorem fundBraid_natural_qExtRungE_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n s a b a' b' c : ℕ) :
    (fundObj K q n c ◁ qExtRungE q n s a b a' b') ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n c a').hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraid hq v n c b').hom) ≫
      (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫
      ((fundBraid hq v n c a).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraid hq v n c b).hom) ≫
      (α_ _ _ _).inv ≫
      (qExtRungE q n s a b a' b' ▷ fundObj K q n c) := by
  have h := monoidal_braid_two_inv (fundBraidOf_natural_qExtRungE_left hq
    (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) s a b a' b' c)
  simpa only [fundBraidOf_jimboRIso_symm, Iso.symm_inv] using h

/-- The braiding of a strand past two strands on the right is natural with respect to the rung
$F^{(r)}$, for all endpoint labels. -/
theorem fundBraid_natural_qExtRungF_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n r a b a' b' c : ℕ) :
    (fundObj K q n c ◁ qExtRungF q n r a b a' b') ≫
      (α_ _ _ _).inv ≫
      ((fundBraid hq v n c a').hom ▷ fundObj K q n b') ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a' ◁ (fundBraid hq v n c b').hom) ≫
      (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫
      ((fundBraid hq v n c a).hom ▷ fundObj K q n b) ≫
      (α_ _ _ _).hom ≫
      (fundObj K q n a ◁ (fundBraid hq v n c b).hom) ≫
      (α_ _ _ _).inv ≫
      (qExtRungF q n r a b a' b' ▷ fundObj K q n c) := by
  have h := monoidal_braid_two_inv (fundBraidOf_natural_qExtRungF_left hq
    (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) r a b a' b' c)
  simpa only [fundBraidOf_jimboRIso_symm, Iso.symm_inv] using h

/-- `fundTensorBraidRight` is natural with respect to the rung $F^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidRight_natural_repTensorRungF
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) (c : ℕ) :
    (repTensorRungF q n p r k l ▷ fundObj K q n c) ≫
      (fundTensorBraidRight hq v n l c).hom =
    (fundTensorBraidRight hq v n k c).hom ≫
      (fundObj K q n c ◁ repTensorRungF q n p r k l) := by
  simp only [fundTensorBraidRight_eq]
  exact fundTensorBraidRightOf_natural_repTensorRungF hq _ p r k l c

/-- `fundTensorBraidRight` is natural with respect to the rung $E^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidRight_natural_repTensorRungE
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) (c : ℕ) :
    (repTensorRungE q n p r k l ▷ fundObj K q n c) ≫
      (fundTensorBraidRight hq v n l c).hom =
    (fundTensorBraidRight hq v n k c).hom ≫
      (fundObj K q n c ◁ repTensorRungE q n p r k l) := by
  simp only [fundTensorBraidRight_eq]
  exact fundTensorBraidRightOf_natural_repTensorRungE hq _ p r k l c

/-- `fundTensorBraidOne` is natural with respect to the rung $F^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidOne_natural_repTensorRungF
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (c : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) :
    (fundObj K q n c ◁ repTensorRungF q n p r k l) ≫
      (fundTensorBraidOne hq v n c l).hom =
    (fundTensorBraidOne hq v n c k).hom ≫
      (repTensorRungF q n p r k l ▷ fundObj K q n c) := by
  rw [fundTensorBraidOne_eq_symm, fundTensorBraidOne_eq_symm]
  exact comp_symm_hom_of_comp_hom (fundTensorBraidRightOf_natural_repTensorRungF hq _ p r k l c)

/-- `fundTensorBraidOne` is natural with respect to the rung $E^{(r)}$ at any position, for
all endpoint labels. -/
theorem fundTensorBraidOne_natural_repTensorRungE
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (c : ℕ) {m : ℕ} (p : Fin (m - 1)) (r : ℕ)
    (k l : Fin m → ℕ) :
    (fundObj K q n c ◁ repTensorRungE q n p r k l) ≫
      (fundTensorBraidOne hq v n c l).hom =
    (fundTensorBraidOne hq v n c k).hom ≫
      (repTensorRungE q n p r k l ▷ fundObj K q n c) := by
  rw [fundTensorBraidOne_eq_symm, fundTensorBraidOne_eq_symm]
  exact comp_symm_hom_of_comp_hom (fundTensorBraidRightOf_natural_repTensorRungE hq _ p r k l c)

/-- The braiding of a tensor product of fundamental representations with a single one on the right
is natural with respect to padding the sequence with labels $0$ and $n$. -/
theorem fundTensorBraidRight_natural_repPad0nIso (hq : IsGenericQuantumParameter q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) (c : ℕ) :
    ((repPad0nIso q n a b k).hom ▷ fundObj K q n c) ≫
      (fundTensorBraidRight hq v n k c).hom =
    (fundTensorBraidRight hq v n (pad0n n a b k) c).hom ≫
      (fundObj K q n c ◁ (repPad0nIso q n a b k).hom) := by
  simp only [fundTensorBraidRight_eq]
  exact fundTensorBraidRightOf_natural_repPad0nIso hq _
    (fun c ↦ by simpa only [fundBraid_eq_fundBraidOf] using fundBraid_top_left hq hv c) a b k c

/-- The braiding of a single fundamental representation with a tensor product of them is natural
with respect to padding the sequence with labels $0$ and $n$. -/
theorem fundTensorBraidOne_natural_repPad0nIso (hq : IsGenericQuantumParameter q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (c a b : ℕ) {m : ℕ} (l : Fin m → ℕ) :
    (fundObj K q n c ◁ (repPad0nIso q n a b l).hom) ≫
      (fundTensorBraidOne hq v n c l).hom =
    (fundTensorBraidOne hq v n c (pad0n n a b l)).hom ≫
      ((repPad0nIso q n a b l).hom ▷ fundObj K q n c) := by
  have htop : ∀ c : ℕ, (fundBraidOf hq
      (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) n c).hom =
      ((fundObjTopIso q n).hom ▷ fundObj K q n c) ≫
        (λ_ (fundObj K q n c)).hom ≫ (ρ_ (fundObj K q n c)).inv ≫
        (fundObj K q n c ◁ (fundObjTopIso q n).inv) := by
    intro c
    rw [fundBraidOf_jimboRIso_symm, Iso.symm_hom]
    refine Iso.inv_ext ?_
    rw [fundBraid_top_right hq hv c]
    simp
  rw [fundTensorBraidOne_eq_symm, fundTensorBraidOne_eq_symm]
  exact comp_symm_hom_of_comp_hom
    (fundTensorBraidRightOf_natural_repPad0nIso hq _ htop a b l c)

end LadderAndPaddingNaturality

end Papers.arxiv_1210_6437

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Polymorphic Yang–Baxter Tensor Braiding

Constructs the tensor-power braiding `ybBraidOne` and `ybBraid` on right-associated tensor powers
`monTensPow V m` in an arbitrary monoidal category from an invertible Yang–Baxter isomorphism
`R : V ⊗ V ≅ V ⊗ V`, together with hexagon equations and Hecke/YBE intertwining closure lemmas.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_1210_6437

/-! ### 1. Polymorphic Yang–Baxter Tensor Braiding -/

section PolymorphicYB

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Right-associated tensor power $V^{\otimes m}$ in any monoidal category. -/
abbrev monTensPow (V : C) : ℕ → C
  | 0 => 𝟙_ C
  | m + 1 => V ⊗ monTensPow V m

/-- Associator isomorphism $V^{\otimes m} \otimes V^{\otimes p} \cong V^{\otimes (m + p)}$. -/
def monTensPowAppend (V : C) : ∀ m p : ℕ, monTensPow V m ⊗ monTensPow V p ≅ monTensPow V (m + p)
  | 0, p => (λ_ (monTensPow V p)).trans (eqToIso (by rw [Nat.zero_add]))
  | m + 1, p =>
    (α_ V (monTensPow V m) (monTensPow V p)) ≪≫
      (Iso.refl V ⊗ᵢ monTensPowAppend V m p) ≪≫
      eqToIso (by simp [monTensPow, Nat.succ_add])

theorem monTensPowAppend_zero (V : C) (p : ℕ) :
    monTensPowAppend V 0 p = (λ_ (monTensPow V p)).trans (eqToIso (by rw [Nat.zero_add])) := by
  rfl

theorem monTensPowAppend_succ (V : C) (m p : ℕ) :
    monTensPowAppend V (m + 1) p =
      (α_ V (monTensPow V m) (monTensPow V p)) ≪≫
        (Iso.refl V ⊗ᵢ monTensPowAppend V m p) ≪≫
        eqToIso (by simp [monTensPow, Nat.succ_add]) := by
  rfl

/-- Braiding a single $V$ past $V^{\otimes m}$ using $R : V \otimes V \cong V \otimes V$. -/
def ybBraidOne {V : C} (R : V ⊗ V ≅ V ⊗ V) :
    ∀ m : ℕ, V ⊗ monTensPow V m ≅ monTensPow V m ⊗ V
  | 0 => (ρ_ V).trans (λ_ V).symm
  | m + 1 =>
    (α_ V V (monTensPow V m)).symm ≪≫
      (R ⊗ᵢ Iso.refl (monTensPow V m)) ≪≫
      (α_ V V (monTensPow V m)) ≪≫
      (Iso.refl V ⊗ᵢ ybBraidOne R m) ≪≫
      (α_ V (monTensPow V m) V).symm

theorem ybBraidOne_zero {V : C} (R : V ⊗ V ≅ V ⊗ V) :
    ybBraidOne R 0 = (ρ_ V).trans (λ_ V).symm := by
  rfl

theorem ybBraidOne_succ {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    ybBraidOne R (m + 1) =
      (α_ V V (monTensPow V m)).symm ≪≫
        (R ⊗ᵢ Iso.refl (monTensPow V m)) ≪≫
        (α_ V V (monTensPow V m)) ≪≫
        (Iso.refl V ⊗ᵢ ybBraidOne R m) ≪≫
        (α_ V (monTensPow V m) V).symm := by
  rfl

/-- Braiding $V^{\otimes m}$ past $V^{\otimes p}$ using $R : V \otimes V \cong V \otimes V$. -/
def ybBraid {V : C} (R : V ⊗ V ≅ V ⊗ V) :
    ∀ m p : ℕ, monTensPow V m ⊗ monTensPow V p ≅ monTensPow V p ⊗ monTensPow V m
  | 0, p => (λ_ (monTensPow V p)).trans (ρ_ (monTensPow V p)).symm
  | m + 1, p =>
    (α_ V (monTensPow V m) (monTensPow V p)) ≪≫
      (Iso.refl V ⊗ᵢ ybBraid R m p) ≪≫
      (α_ V (monTensPow V p) (monTensPow V m)).symm ≪≫
      (ybBraidOne R p ⊗ᵢ Iso.refl (monTensPow V m)) ≪≫
      (α_ (monTensPow V p) V (monTensPow V m))

theorem ybBraid_zero {V : C} (R : V ⊗ V ≅ V ⊗ V) (p : ℕ) :
    ybBraid R 0 p = (λ_ (monTensPow V p)).trans (ρ_ (monTensPow V p)).symm := by
  rfl

theorem ybBraid_succ {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    ybBraid R (m + 1) p =
      (α_ V (monTensPow V m) (monTensPow V p)) ≪≫
        (Iso.refl V ⊗ᵢ ybBraid R m p) ≪≫
        (α_ V (monTensPow V p) (monTensPow V m)).symm ≪≫
        (ybBraidOne R p ⊗ᵢ Iso.refl (monTensPow V m)) ≪≫
        (α_ (monTensPow V p) V (monTensPow V m)) := by
  rfl

/-- The Yang–Baxter equation on `V ⊗ (V ⊗ V)`. -/
@[expose] def SatisfiesYB {V : C} (f : V ⊗ V ⟶ V ⊗ V) : Prop :=
  ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ≫ (V ◁ f) ≫
      ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) =
    (V ◁ f) ≫ ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ≫ (V ◁ f)

/-- Right-side hexagon for `ybBraidOne`: braiding $V$ past $V^{\otimes m} \otimes V^{\otimes p}$. -/
theorem ybBraidOne_append {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    (V ◁ (monTensPowAppend V m p).hom) ≫ (ybBraidOne R (m + p)).hom =
      (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
        ((ybBraidOne R m).hom ▷ monTensPow V p) ≫
        (α_ (monTensPow V m) V (monTensPow V p)).hom ≫
        (monTensPow V m ◁ (ybBraidOne R p).hom) ≫
        (α_ (monTensPow V m) (monTensPow V p) V).inv ≫
        ((monTensPowAppend V m p).hom ▷ V) := by
  induction m with
  | zero =>
    have h0 : ∀ (k : ℕ) (hk : k = p),
        (V ◁ ((λ_ (monTensPow V p)).hom ≫
            (eqToIso (congrArg (monTensPow V) hk.symm)).hom)) ≫
          (ybBraidOne R k).hom =
        (α_ V (𝟙_ C) (monTensPow V p)).inv ≫
          (((ρ_ V).hom ≫ (λ_ V).inv) ▷ monTensPow V p) ≫
          (α_ (𝟙_ C) V (monTensPow V p)).hom ≫
          (𝟙_ C ◁ (ybBraidOne R p).hom) ≫
          (α_ (𝟙_ C) (monTensPow V p) V).inv ≫
          (((λ_ (monTensPow V p)).hom ≫
            (eqToIso (congrArg (monTensPow V) hk.symm)).hom) ▷ V) := by
      intro k hk
      subst hk
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
      monoidal
    simpa only [monTensPow, monTensPowAppend, ybBraidOne, Iso.trans_hom, Iso.symm_hom] using
      h0 (0 + p) (Nat.zero_add p)
  | succ m ih =>
    have hgoal : ∀ (k : ℕ) (hk : k = (m + p) + 1),
        (V ◁ ((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
            (V ◁ (monTensPowAppend V m p).hom) ≫
            (eqToIso (by rw [hk] :
              V ⊗ monTensPow V (m + p) = monTensPow V k)).hom)) ≫
          (ybBraidOne R k).hom =
        (α_ V (V ⊗ monTensPow V m) (monTensPow V p)).inv ≫
          ((ybBraidOne R (m + 1)).hom ▷ monTensPow V p) ≫
          (α_ (V ⊗ monTensPow V m) V (monTensPow V p)).hom ≫
          ((V ⊗ monTensPow V m) ◁ (ybBraidOne R p).hom) ≫
          (α_ (V ⊗ monTensPow V m) (monTensPow V p) V).inv ≫
          (((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
            (V ◁ (monTensPowAppend V m p).hom) ≫
            (eqToIso (by rw [hk] :
              V ⊗ monTensPow V (m + p) = monTensPow V k)).hom) ▷ V) := by
      intro k hk
      subst hk
      dsimp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        eqToIso_refl]
      simp only [Category.comp_id, tensorHom_id, id_tensorHom]
      have ih' := congrArg (V ◁ ·) ih
      simp only [MonoidalCategory.whiskerLeft_comp] at ih'
      have hw := MonoidalCategory.whisker_exchange R.hom (monTensPowAppend V m p).hom
      have hswap :
          (V ◁ ((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
            (V ◁ (monTensPowAppend V m p).hom))) ≫
          (α_ V V (monTensPow V (m + p))).inv ≫
          (R.hom ▷ monTensPow V (m + p)) =
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
          (R.hom ▷ (monTensPow V m ⊗ monTensPow V p)) ≫
          ((V ⊗ V) ◁ (monTensPowAppend V m p).hom) := by
        have h1 :
            (V ◁ ((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
              (V ◁ (monTensPowAppend V m p).hom))) ≫
            (α_ V V (monTensPow V (m + p))).inv ≫
            (R.hom ▷ monTensPow V (m + p)) =
            (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
            (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
            (((V ⊗ V) ◁ (monTensPowAppend V m p).hom) ≫
              (R.hom ▷ monTensPow V (m + p))) := by monoidal
        rw [h1, hw]
      calc (V ◁ ((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
              (V ◁ (monTensPowAppend V m p).hom))) ≫
            (α_ V V (monTensPow V (m + p))).inv ≫
            (R.hom ▷ monTensPow V (m + p)) ≫
            (α_ V V (monTensPow V (m + p))).hom ≫
            (V ◁ (ybBraidOne R (m + p)).hom) ≫
            (α_ V (monTensPow V (m + p)) V).inv
          = ((V ◁ ((α_ V (monTensPow V m) (monTensPow V p)).hom ≫
              (V ◁ (monTensPowAppend V m p).hom))) ≫
            (α_ V V (monTensPow V (m + p))).inv ≫
            (R.hom ▷ monTensPow V (m + p))) ≫
            (α_ V V (monTensPow V (m + p))).hom ≫
            (V ◁ (ybBraidOne R (m + p)).hom) ≫
            (α_ V (monTensPow V (m + p)) V).inv := by simp only [Category.assoc]
        _ = (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
            (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
            (R.hom ▷ (monTensPow V m ⊗ monTensPow V p)) ≫
            (α_ V V (monTensPow V m ⊗ monTensPow V p)).hom ≫
            (V ◁ (V ◁ (monTensPowAppend V m p).hom) ≫
              V ◁ (ybBraidOne R (m + p)).hom) ≫
            (α_ V (monTensPow V (m + p)) V).inv := by
              rw [hswap]; monoidal
        _ = (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
            (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
            (R.hom ▷ (monTensPow V m ⊗ monTensPow V p)) ≫
            (α_ V V (monTensPow V m ⊗ monTensPow V p)).hom ≫
            ((V ◁ (α_ V (monTensPow V m) (monTensPow V p)).inv) ≫
              (V ◁ ((ybBraidOne R m).hom ▷ monTensPow V p)) ≫
              (V ◁ (α_ (monTensPow V m) V (monTensPow V p)).hom) ≫
              (V ◁ (monTensPow V m ◁ (ybBraidOne R p).hom)) ≫
              (V ◁ (α_ (monTensPow V m) (monTensPow V p) V).inv) ≫
              (V ◁ ((monTensPowAppend V m p).hom ▷ V))) ≫
            (α_ V (monTensPow V (m + p)) V).inv := by rw [ih']
        _ = _ := by monoidal
    simpa only [monTensPowAppend, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      id_tensorHom] using hgoal (m + 1 + p) (Nat.succ_add m p)

private theorem yb_whiskerRight {V : C} {f : V ⊗ V ⟶ V ⊗ V} (hYB : SatisfiesYB f) (X : C) :
    ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) ≫
      (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) ≫
      ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) =
    (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) ≫
      ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) ≫
      (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) := by
  have h := congrArg (· ▷ X) hYB
  have h' :
      (((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X) ≫
        ((V ◁ f) ▷ X) ≫
        (((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X) =
      ((V ◁ f) ▷ X) ≫
        (((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X) ≫
        ((V ◁ f) ▷ X) := by
    simpa only [MonoidalCategory.comp_whiskerRight] using h
  let a : V ⊗ (V ⊗ (V ⊗ X)) ≅ (V ⊗ (V ⊗ V)) ⊗ X :=
    (Iso.refl V ⊗ᵢ (α_ V V X).symm) ≪≫ (α_ V (V ⊗ V) X).symm
  have hL :
      ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) ≫
        (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) ≫
        ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) =
      a.hom ≫
        ((((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X) ≫
          ((V ◁ f) ▷ X) ≫
          (((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X)) ≫
        a.inv := by
    dsimp only [a, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
      tensorIso_inv, Iso.refl_hom, Iso.refl_inv]
    monoidal
  have hR :
      (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) ≫
        ((α_ V V (V ⊗ X)).inv ≫ (f ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom) ≫
        (V ◁ ((α_ V V X).inv ≫ (f ▷ X) ≫ (α_ V V X).hom)) =
      a.hom ≫
        (((V ◁ f) ▷ X) ≫
          (((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ▷ X) ≫
          ((V ◁ f) ▷ X)) ≫
        a.inv := by
    dsimp only [a, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, tensorIso_hom,
      tensorIso_inv, Iso.refl_hom, Iso.refl_inv]
    monoidal
  rw [hL, hR, h']

/-- Sliding `R` on `(V ⊗ V)` past `V^{\otimes m}` using `ybBraidOne`. -/
theorem ybBraidOne_comm_R {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : SatisfiesYB R.hom) (m : ℕ) :
    (R.hom ▷ monTensPow V m) ≫ (α_ V V (monTensPow V m)).hom ≫
      (V ◁ (ybBraidOne R m).hom) ≫ (α_ V (monTensPow V m) V).inv ≫
      ((ybBraidOne R m).hom ▷ V) ≫ (α_ (monTensPow V m) V V).hom =
    (α_ V V (monTensPow V m)).hom ≫
      (V ◁ (ybBraidOne R m).hom) ≫ (α_ V (monTensPow V m) V).inv ≫
      ((ybBraidOne R m).hom ▷ V) ≫ (α_ (monTensPow V m) V V).hom ≫
      (monTensPow V m ◁ R.hom) := by
  induction m with
  | zero =>
    simp only [monTensPow, ybBraidOne, Iso.trans_hom, Iso.symm_hom]
    monoidal
  | succ m ih =>
    let X := monTensPow V m
    let B := (ybBraidOne R m).hom
    let S : V ⊗ (V ⊗ X) ⟶ X ⊗ (V ⊗ V) :=
      (V ◁ B) ≫ (α_ V X V).inv ≫ (B ▷ V) ≫ (α_ X V V).hom
    let R₁ : V ⊗ (V ⊗ (V ⊗ X)) ⟶ V ⊗ (V ⊗ (V ⊗ X)) :=
      (α_ V V (V ⊗ X)).inv ≫ (R.hom ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom
    let R₂ : V ⊗ (V ⊗ (V ⊗ X)) ⟶ V ⊗ (V ⊗ (V ⊗ X)) :=
      V ◁ ((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom)
    have hih : ((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom) ≫ S =
        S ≫ (X ◁ R.hom) := by
      have h := congrArg ((α_ V V (monTensPow V m)).inv ≫ ·) ih
      simpa only [X, B, S, Category.assoc, Iso.inv_hom_id_assoc] using h
    have hih_w : R₂ ≫ (V ◁ S) = (V ◁ S) ≫ (V ◁ (X ◁ R.hom)) := by
      dsimp only [R₂]
      rw [← MonoidalCategory.whiskerLeft_comp, hih, MonoidalCategory.whiskerLeft_comp]
    have hL :
        (R.hom ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom ≫
          (V ◁ (ybBraidOne R (m + 1)).hom) ≫ (α_ V (V ⊗ X) V).inv ≫
          ((ybBraidOne R (m + 1)).hom ▷ V) ≫ (α_ (V ⊗ X) V V).hom =
        (α_ V V (V ⊗ X)).hom ≫ (R₁ ≫ R₂ ≫ R₁) ≫ (V ◁ S) ≫ (α_ V X (V ⊗ V)).inv := by
      dsimp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        R₁, R₂, S, B, X]
      simp only [tensorHom_id, id_tensorHom]
      have hex :
          (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
            (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
            ((R.hom ▷ monTensPow V m) ▷ V) =
          (α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
            ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv := by
        have hw := MonoidalCategory.whisker_exchange R.hom (ybBraidOne R m).hom
        have h1 :
            (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
              (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
              ((R.hom ▷ monTensPow V m) ▷ V) =
            (α_ V V (V ⊗ monTensPow V m)).inv ≫
              ((V ⊗ V) ◁ (ybBraidOne R m).hom ≫ (R.hom ▷ (monTensPow V m ⊗ V))) ≫
              (α_ (V ⊗ V) (monTensPow V m) V).inv := by monoidal
        rw [h1, hw]
        simp only [Category.assoc]
      calc _ = (R.hom ▷ (V ⊗ monTensPow V m)) ≫ (α_ V V (V ⊗ monTensPow V m)).hom ≫
            (V ◁ (α_ V V (monTensPow V m)).inv) ≫ (V ◁ (R.hom ▷ monTensPow V m)) ≫
            (V ◁ (α_ V V (monTensPow V m)).hom) ≫
            ((V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
              (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
              ((R.hom ▷ monTensPow V m) ▷ V)) ≫
            ((α_ V V (monTensPow V m)).hom ▷ V) ≫ ((V ◁ (ybBraidOne R m).hom) ▷ V) ≫
            ((α_ V (monTensPow V m) V).inv ▷ V) ≫ (α_ (V ⊗ monTensPow V m) V V).hom := by
              monoidal
        _ = (R.hom ▷ (V ⊗ monTensPow V m)) ≫ (α_ V V (V ⊗ monTensPow V m)).hom ≫
            (V ◁ (α_ V V (monTensPow V m)).inv) ≫ (V ◁ (R.hom ▷ monTensPow V m)) ≫
            (V ◁ (α_ V V (monTensPow V m)).hom) ≫
            ((α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
              ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv) ≫
            ((α_ V V (monTensPow V m)).hom ▷ V) ≫ ((V ◁ (ybBraidOne R m).hom) ▷ V) ≫
            ((α_ V (monTensPow V m) V).inv ▷ V) ≫ (α_ (V ⊗ monTensPow V m) V V).hom := by
              rw [hex]
        _ = _ := by monoidal
    have hR :
        (α_ V V (V ⊗ X)).hom ≫
          (V ◁ (ybBraidOne R (m + 1)).hom) ≫ (α_ V (V ⊗ X) V).inv ≫
          ((ybBraidOne R (m + 1)).hom ▷ V) ≫ (α_ (V ⊗ X) V V).hom ≫
          ((V ⊗ X) ◁ R.hom) =
        (α_ V V (V ⊗ X)).hom ≫ R₂ ≫ R₁ ≫ (V ◁ S) ≫ (V ◁ (X ◁ R.hom)) ≫
          (α_ V X (V ⊗ V)).inv := by
      dsimp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        R₁, R₂, S, B, X]
      simp only [tensorHom_id, id_tensorHom]
      have hw := MonoidalCategory.whisker_exchange R.hom (ybBraidOne R m).hom
      have hex :
          (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
            (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
            ((R.hom ▷ monTensPow V m) ▷ V) =
          (α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
            ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv := by
        have h1 :
            (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
              (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
              ((R.hom ▷ monTensPow V m) ▷ V) =
            (α_ V V (V ⊗ monTensPow V m)).inv ≫
              ((V ⊗ V) ◁ (ybBraidOne R m).hom ≫ (R.hom ▷ (monTensPow V m ⊗ V))) ≫
              (α_ (V ⊗ V) (monTensPow V m) V).inv := by monoidal
        rw [h1, hw]
        simp only [Category.assoc]
      calc _ = (α_ V V (V ⊗ monTensPow V m)).hom ≫
            (V ◁ (α_ V V (monTensPow V m)).inv) ≫ (V ◁ (R.hom ▷ monTensPow V m)) ≫
            (V ◁ (α_ V V (monTensPow V m)).hom) ≫
            ((V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
              (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
              ((R.hom ▷ monTensPow V m) ▷ V)) ≫
            ((α_ V V (monTensPow V m)).hom ▷ V) ≫ ((V ◁ (ybBraidOne R m).hom) ▷ V) ≫
            ((α_ V (monTensPow V m) V).inv ▷ V) ≫ (α_ (V ⊗ monTensPow V m) V V).hom ≫
            ((V ⊗ monTensPow V m) ◁ R.hom) := by monoidal
        _ = (α_ V V (V ⊗ monTensPow V m)).hom ≫
            (V ◁ (α_ V V (monTensPow V m)).inv) ≫ (V ◁ (R.hom ▷ monTensPow V m)) ≫
            (V ◁ (α_ V V (monTensPow V m)).hom) ≫
            ((α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
              ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv) ≫
            ((α_ V V (monTensPow V m)).hom ▷ V) ≫ ((V ◁ (ybBraidOne R m).hom) ▷ V) ≫
            ((α_ V (monTensPow V m) V).inv ▷ V) ≫ (α_ (V ⊗ monTensPow V m) V V).hom ≫
            ((V ⊗ monTensPow V m) ◁ R.hom) := by rw [hex]
        _ = _ := by monoidal
    calc (R.hom ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom ≫
          (V ◁ (ybBraidOne R (m + 1)).hom) ≫ (α_ V (V ⊗ X) V).inv ≫
          ((ybBraidOne R (m + 1)).hom ▷ V) ≫ (α_ (V ⊗ X) V V).hom
        = (α_ V V (V ⊗ X)).hom ≫ (R₁ ≫ R₂ ≫ R₁) ≫ (V ◁ S) ≫ (α_ V X (V ⊗ V)).inv := hL
      _ = (α_ V V (V ⊗ X)).hom ≫ (R₂ ≫ R₁ ≫ R₂) ≫ (V ◁ S) ≫ (α_ V X (V ⊗ V)).inv := by
            rw [yb_whiskerRight hYB X]
      _ = (α_ V V (V ⊗ X)).hom ≫ R₂ ≫ R₁ ≫ (R₂ ≫ (V ◁ S)) ≫ (α_ V X (V ⊗ V)).inv := by
            simp only [Category.assoc]
      _ = (α_ V V (V ⊗ X)).hom ≫ R₂ ≫ R₁ ≫ (V ◁ S) ≫ (V ◁ (X ◁ R.hom)) ≫
            (α_ V X (V ⊗ V)).inv := by
            rw [hih_w]; simp only [Category.assoc]
      _ = _ := hR.symm

/-- Predicate: an endomorphism `f` of `monTensPow V m` commutes with braiding a single `V` on
the left via `ybBraidOne R m`. -/
@[expose] def CommutesWithBraidOne {V : C} (R : V ⊗ V ≅ V ⊗ V) {m : ℕ}
    (f : monTensPow V m ⟶ monTensPow V m) : Prop :=
  (V ◁ f) ≫ (ybBraidOne R m).hom = (ybBraidOne R m).hom ≫ (f ▷ V)

/-- Predicate: `f : V^{\otimes m} ⟶ V^{\otimes m}` commutes with `ybBraid R m p` on the left. -/
@[expose] def CommutesWithBraidLeft {V : C} (R : V ⊗ V ≅ V ⊗ V) {m : ℕ}
    (f : monTensPow V m ⟶ monTensPow V m) : Prop :=
  ∀ p : ℕ, (f ▷ monTensPow V p) ≫ (ybBraid R m p).hom =
    (ybBraid R m p).hom ≫ (monTensPow V p ◁ f)

/-- Predicate: `f : V^{\otimes m} ⟶ V^{\otimes m}` commutes with `ybBraid R p m` on the right. -/
@[expose] def CommutesWithBraidRight {V : C} (R : V ⊗ V ≅ V ⊗ V) {m : ℕ}
    (f : monTensPow V m ⟶ monTensPow V m) : Prop :=
  ∀ p : ℕ, (monTensPow V p ◁ f) ≫ (ybBraid R p m).hom =
    (ybBraid R p m).hom ≫ (f ▷ monTensPow V p)

theorem commutesWithBraidOne_id {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    CommutesWithBraidOne R (𝟙 (monTensPow V m)) := by
  simp [CommutesWithBraidOne]

theorem commutesWithBraidOne_comp {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f g : monTensPow V m ⟶ monTensPow V m}
    (hf : CommutesWithBraidOne R f) (hg : CommutesWithBraidOne R g) :
    CommutesWithBraidOne R (f ≫ g) := by
  unfold CommutesWithBraidOne at *
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, ← Category.assoc, hf,
    Category.assoc, MonoidalCategory.comp_whiskerRight]

theorem commutesWithBraidOne_whiskerLeft {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f : monTensPow V m ⟶ monTensPow V m} (hf : CommutesWithBraidOne R f) :
    CommutesWithBraidOne R (m := m + 1) (V ◁ f) := by
  unfold CommutesWithBraidOne at *
  simp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  have hf' := congrArg (V ◁ ·) hf
  simp only [MonoidalCategory.whiskerLeft_comp] at hf'
  have hw := MonoidalCategory.whisker_exchange R.hom f
  have hswap :
      (V ◁ (V ◁ f)) ≫ (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) =
      (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫ ((V ⊗ V) ◁ f) := by
    have h1 :
        (V ◁ (V ◁ f)) ≫ (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) =
        (α_ V V (monTensPow V m)).inv ≫ (((V ⊗ V) ◁ f) ≫ (R.hom ▷ monTensPow V m)) := by monoidal
    rw [h1, hw]
  calc (V ◁ (V ◁ f)) ≫ (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
        (α_ V V (monTensPow V m)).hom ≫ (V ◁ (ybBraidOne R m).hom) ≫
        (α_ V (monTensPow V m) V).inv
      = ((V ◁ (V ◁ f)) ≫ (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m)) ≫
        (α_ V V (monTensPow V m)).hom ≫ (V ◁ (ybBraidOne R m).hom) ≫
        (α_ V (monTensPow V m) V).inv := by simp only [Category.assoc]
    _ = (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
        (α_ V V (monTensPow V m)).hom ≫ ((V ◁ (V ◁ f)) ≫ (V ◁ (ybBraidOne R m).hom)) ≫
        (α_ V (monTensPow V m) V).inv := by rw [hswap]; monoidal
    _ = (α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
        (α_ V V (monTensPow V m)).hom ≫ ((V ◁ (ybBraidOne R m).hom) ≫ (V ◁ (f ▷ V))) ≫
        (α_ V (monTensPow V m) V).inv := by rw [hf']
    _ = _ := by monoidal

theorem commutesWithBraidOne_R {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : SatisfiesYB R.hom) (m : ℕ) :
    CommutesWithBraidOne R (m := m + 2)
      ((α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
        (α_ V V (monTensPow V m)).hom) := by
  unfold CommutesWithBraidOne
  let X := monTensPow V m
  let B := (ybBraidOne R m).hom
  let R₁ : V ⊗ (V ⊗ (V ⊗ X)) ⟶ V ⊗ (V ⊗ (V ⊗ X)) :=
    (α_ V V (V ⊗ X)).inv ≫ (R.hom ▷ (V ⊗ X)) ≫ (α_ V V (V ⊗ X)).hom
  let R₂ : V ⊗ (V ⊗ (V ⊗ X)) ⟶ V ⊗ (V ⊗ (V ⊗ X)) :=
    V ◁ ((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom)
  have hL :
      (V ◁ ((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom)) ≫
        (ybBraidOne R (m + 2)).hom =
      (R₂ ≫ R₁ ≫ R₂) ≫ (V ◁ (V ◁ B)) ≫ (V ◁ (α_ V X V).inv) ≫
        (α_ V (V ⊗ X) V).inv := by
    dsimp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      R₁, R₂, B, X]
    simp only [tensorHom_id, id_tensorHom]
    monoidal
  have hR :
      (ybBraidOne R (m + 2)).hom ≫
        (((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom) ▷ V) =
      (R₁ ≫ R₂ ≫ R₁) ≫ (V ◁ (V ◁ B)) ≫ (V ◁ (α_ V X V).inv) ≫
        (α_ V (V ⊗ X) V).inv := by
    dsimp only [ybBraidOne, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      R₁, R₂, B, X]
    simp only [tensorHom_id, id_tensorHom]
    have hw := MonoidalCategory.whisker_exchange R.hom (ybBraidOne R m).hom
    have hex :
        (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
          (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
          ((R.hom ▷ monTensPow V m) ▷ V) =
        (α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
          ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv := by
      have h1 :
          (V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
            (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
            ((R.hom ▷ monTensPow V m) ▷ V) =
          (α_ V V (V ⊗ monTensPow V m)).inv ≫
            ((V ⊗ V) ◁ (ybBraidOne R m).hom ≫ (R.hom ▷ (monTensPow V m ⊗ V))) ≫
            (α_ (V ⊗ V) (monTensPow V m) V).inv := by monoidal
      rw [h1, hw]
      simp only [Category.assoc]
    calc _ = (α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
          (α_ V V (V ⊗ monTensPow V m)).hom ≫ (V ◁ (α_ V V (monTensPow V m)).inv) ≫
          (V ◁ (R.hom ▷ monTensPow V m)) ≫ (V ◁ (α_ V V (monTensPow V m)).hom) ≫
          ((V ◁ (V ◁ (ybBraidOne R m).hom)) ≫ (V ◁ (α_ V (monTensPow V m) V).inv) ≫
            (α_ V (V ⊗ monTensPow V m) V).inv ≫ ((α_ V V (monTensPow V m)).inv ▷ V) ≫
            ((R.hom ▷ monTensPow V m) ▷ V)) ≫ ((α_ V V (monTensPow V m)).hom ▷ V) := by monoidal
      _ = (α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
          (α_ V V (V ⊗ monTensPow V m)).hom ≫ (V ◁ (α_ V V (monTensPow V m)).inv) ≫
          (V ◁ (R.hom ▷ monTensPow V m)) ≫ (V ◁ (α_ V V (monTensPow V m)).hom) ≫
          ((α_ V V (V ⊗ monTensPow V m)).inv ≫ (R.hom ▷ (V ⊗ monTensPow V m)) ≫
            ((V ⊗ V) ◁ (ybBraidOne R m).hom) ≫ (α_ (V ⊗ V) (monTensPow V m) V).inv) ≫
          ((α_ V V (monTensPow V m)).hom ▷ V) := by rw [hex]
      _ = _ := by monoidal
  rw [hL, hR, yb_whiskerRight hYB X]

theorem commutesWithBraidRight_of_braidOne {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f : monTensPow V m ⟶ monTensPow V m} (hf : CommutesWithBraidOne R f) :
    CommutesWithBraidRight R f := by
  intro p
  induction p with
  | zero =>
    simp only [monTensPow, ybBraid, Iso.trans_hom, Iso.symm_hom]
    monoidal
  | succ p ih =>
    simp only [monTensPow, ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, id_tensorHom]
    have h1 := congrArg (V ◁ ·) ih
    have h2 := congrArg (· ▷ monTensPow V p) hf
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight] at h1 h2
    calc ((V ⊗ monTensPow V p) ◁ f) ≫ (α_ V (monTensPow V p) (monTensPow V m)).hom ≫
          (V ◁ (ybBraid R p m).hom) ≫ (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
          ((ybBraidOne R m).hom ▷ monTensPow V p) ≫
          (α_ (monTensPow V m) V (monTensPow V p)).hom
        = (α_ V (monTensPow V p) (monTensPow V m)).hom ≫
          ((V ◁ (monTensPow V p ◁ f)) ≫ (V ◁ (ybBraid R p m).hom)) ≫
          (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
          ((ybBraidOne R m).hom ▷ monTensPow V p) ≫
          (α_ (monTensPow V m) V (monTensPow V p)).hom := by monoidal
      _ = (α_ V (monTensPow V p) (monTensPow V m)).hom ≫
          ((V ◁ (ybBraid R p m).hom) ≫ (V ◁ (f ▷ monTensPow V p))) ≫
          (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
          ((ybBraidOne R m).hom ▷ monTensPow V p) ≫
          (α_ (monTensPow V m) V (monTensPow V p)).hom := by rw [h1]
      _ = (α_ V (monTensPow V p) (monTensPow V m)).hom ≫
          (V ◁ (ybBraid R p m).hom) ≫ (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
          (((V ◁ f) ▷ monTensPow V p) ≫ ((ybBraidOne R m).hom ▷ monTensPow V p)) ≫
          (α_ (monTensPow V m) V (monTensPow V p)).hom := by monoidal
      _ = (α_ V (monTensPow V p) (monTensPow V m)).hom ≫
          (V ◁ (ybBraid R p m).hom) ≫ (α_ V (monTensPow V m) (monTensPow V p)).inv ≫
          (((ybBraidOne R m).hom ▷ monTensPow V p) ≫ ((f ▷ V) ▷ monTensPow V p)) ≫
          (α_ (monTensPow V m) V (monTensPow V p)).hom := by rw [h2]
      _ = _ := by monoidal

theorem commutesWithBraidLeft_id {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    CommutesWithBraidLeft R (𝟙 (monTensPow V m)) := by
  intro p; simp

theorem commutesWithBraidLeft_comp {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f g : monTensPow V m ⟶ monTensPow V m}
    (hf : CommutesWithBraidLeft R f) (hg : CommutesWithBraidLeft R g) :
    CommutesWithBraidLeft R (f ≫ g) := by
  intro p
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hg p, ← Category.assoc, hf p,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]

theorem commutesWithBraidLeft_whiskerLeft {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f : monTensPow V m ⟶ monTensPow V m} (hf : CommutesWithBraidLeft R f) :
    CommutesWithBraidLeft R (m := m + 1) (V ◁ f) := by
  intro p
  simp only [monTensPow, ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  have h1 := congrArg (V ◁ ·) (hf p)
  simp only [MonoidalCategory.whiskerLeft_comp] at h1
  have hw := MonoidalCategory.whisker_exchange (ybBraidOne R p).hom f
  have hswap :
      (V ◁ (monTensPow V p ◁ f)) ≫ (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
        ((ybBraidOne R p).hom ▷ monTensPow V m) =
      (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
        ((ybBraidOne R p).hom ▷ monTensPow V m) ≫ ((monTensPow V p ⊗ V) ◁ f) := by
    have h2 :
        (V ◁ (monTensPow V p ◁ f)) ≫ (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ monTensPow V m) =
        (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
          (((V ⊗ monTensPow V p) ◁ f) ≫ ((ybBraidOne R p).hom ▷ monTensPow V m)) := by monoidal
    rw [h2, hw]
  calc ((V ◁ f) ▷ monTensPow V p) ≫ (α_ V (monTensPow V m) (monTensPow V p)).hom ≫
        (V ◁ (ybBraid R m p).hom) ≫ (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
        ((ybBraidOne R p).hom ▷ monTensPow V m) ≫
        (α_ (monTensPow V p) V (monTensPow V m)).hom
      = (α_ V (monTensPow V m) (monTensPow V p)).hom ≫
        ((V ◁ (f ▷ monTensPow V p)) ≫ (V ◁ (ybBraid R m p).hom)) ≫
        (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
        ((ybBraidOne R p).hom ▷ monTensPow V m) ≫
        (α_ (monTensPow V p) V (monTensPow V m)).hom := by monoidal
    _ = (α_ V (monTensPow V m) (monTensPow V p)).hom ≫
        (V ◁ (ybBraid R m p).hom) ≫
        ((V ◁ (monTensPow V p ◁ f)) ≫ (α_ V (monTensPow V p) (monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ monTensPow V m)) ≫
        (α_ (monTensPow V p) V (monTensPow V m)).hom := by rw [h1]; simp only [Category.assoc]
    _ = (α_ V (monTensPow V m) (monTensPow V p)).hom ≫
        (V ◁ (ybBraid R m p).hom) ≫
        ((α_ V (monTensPow V p) (monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ monTensPow V m) ≫ ((monTensPow V p ⊗ V) ◁ f)) ≫
        (α_ (monTensPow V p) V (monTensPow V m)).hom := by rw [hswap]
    _ = _ := by monoidal

theorem commutesWithBraidLeft_R {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : SatisfiesYB R.hom) (m : ℕ) :
    CommutesWithBraidLeft R (m := m + 2)
      ((α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
        (α_ V V (monTensPow V m)).hom) := by
  intro p
  let X := monTensPow V m
  let Y := monTensPow V p
  let B := (ybBraidOne R p).hom
  let W := (ybBraid R m p).hom
  have hR := congrArg (· ▷ X) (ybBraidOne_comm_R R hYB p)
  simp only [MonoidalCategory.comp_whiskerRight] at hR
  have hL :
      (((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom) ▷ Y) ≫ (ybBraid R (m + 2) p).hom =
      (α_ V (V ⊗ X) Y).hom ≫ (V ◁ (α_ V X Y).hom) ≫ (V ◁ (V ◁ W)) ≫
        (V ◁ (α_ V Y X).inv) ≫ (α_ V (V ⊗ Y) X).inv ≫ ((α_ V V Y).inv ▷ X) ≫
        (((R.hom ▷ Y) ▷ X) ≫ ((α_ V V Y).hom ▷ X) ≫ ((V ◁ B) ▷ X) ≫
          ((α_ V Y V).inv ▷ X) ≫ ((B ▷ V) ▷ X) ≫ ((α_ Y V V).hom ▷ X)) ≫
        (α_ Y (V ⊗ V) X).hom ≫ (Y ◁ (α_ V V X).hom) := by
    dsimp only [ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, X, Y, B, W]
    simp only [tensorHom_id, id_tensorHom]
    have hw := MonoidalCategory.whisker_exchange R.hom (ybBraid R m p).hom
    have h1 :
        (((α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
            (α_ V V (monTensPow V m)).hom) ▷ monTensPow V p) ≫
          (α_ V (V ⊗ monTensPow V m) (monTensPow V p)).hom ≫
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (V ◁ (V ◁ (ybBraid R m p).hom)) =
        (α_ V (V ⊗ monTensPow V m) (monTensPow V p)).hom ≫
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
          ((R.hom ▷ (monTensPow V m ⊗ monTensPow V p)) ≫
            ((V ⊗ V) ◁ (ybBraid R m p).hom)) ≫
          (α_ V V (monTensPow V p ⊗ monTensPow V m)).hom := by monoidal
    calc _ = ((((α_ V V (monTensPow V m)).inv ≫ (R.hom ▷ monTensPow V m) ≫
            (α_ V V (monTensPow V m)).hom) ▷ monTensPow V p) ≫
          (α_ V (V ⊗ monTensPow V m) (monTensPow V p)).hom ≫
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (V ◁ (V ◁ (ybBraid R m p).hom))) ≫
          (V ◁ (α_ V (monTensPow V p) (monTensPow V m)).inv) ≫
          (V ◁ ((ybBraidOne R p).hom ▷ monTensPow V m)) ≫
          (V ◁ (α_ (monTensPow V p) V (monTensPow V m)).hom) ≫
          (α_ V (monTensPow V p) (V ⊗ monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ (V ⊗ monTensPow V m)) ≫
          (α_ (monTensPow V p) V (V ⊗ monTensPow V m)).hom := by monoidal
      _ = ((α_ V (V ⊗ monTensPow V m) (monTensPow V p)).hom ≫
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
          ((R.hom ▷ (monTensPow V m ⊗ monTensPow V p)) ≫
            ((V ⊗ V) ◁ (ybBraid R m p).hom)) ≫
          (α_ V V (monTensPow V p ⊗ monTensPow V m)).hom) ≫
          (V ◁ (α_ V (monTensPow V p) (monTensPow V m)).inv) ≫
          (V ◁ ((ybBraidOne R p).hom ▷ monTensPow V m)) ≫
          (V ◁ (α_ (monTensPow V p) V (monTensPow V m)).hom) ≫
          (α_ V (monTensPow V p) (V ⊗ monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ (V ⊗ monTensPow V m)) ≫
          (α_ (monTensPow V p) V (V ⊗ monTensPow V m)).hom := by rw [h1]
      _ = ((α_ V (V ⊗ monTensPow V m) (monTensPow V p)).hom ≫
          (V ◁ (α_ V (monTensPow V m) (monTensPow V p)).hom) ≫
          (α_ V V (monTensPow V m ⊗ monTensPow V p)).inv ≫
          (((V ⊗ V) ◁ (ybBraid R m p).hom) ≫
            (R.hom ▷ (monTensPow V p ⊗ monTensPow V m))) ≫
          (α_ V V (monTensPow V p ⊗ monTensPow V m)).hom) ≫
          (V ◁ (α_ V (monTensPow V p) (monTensPow V m)).inv) ≫
          (V ◁ ((ybBraidOne R p).hom ▷ monTensPow V m)) ≫
          (V ◁ (α_ (monTensPow V p) V (monTensPow V m)).hom) ≫
          (α_ V (monTensPow V p) (V ⊗ monTensPow V m)).inv ≫
          ((ybBraidOne R p).hom ▷ (V ⊗ monTensPow V m)) ≫
          (α_ (monTensPow V p) V (V ⊗ monTensPow V m)).hom := by rw [hw]
      _ = _ := by monoidal
  have hR' :
      (ybBraid R (m + 2) p).hom ≫
        (Y ◁ ((α_ V V X).inv ≫ (R.hom ▷ X) ≫ (α_ V V X).hom)) =
      (α_ V (V ⊗ X) Y).hom ≫ (V ◁ (α_ V X Y).hom) ≫ (V ◁ (V ◁ W)) ≫
        (V ◁ (α_ V Y X).inv) ≫ (α_ V (V ⊗ Y) X).inv ≫ ((α_ V V Y).inv ▷ X) ≫
        (((α_ V V Y).hom ▷ X) ≫ ((V ◁ B) ▷ X) ≫
          ((α_ V Y V).inv ▷ X) ≫ ((B ▷ V) ▷ X) ≫ ((α_ Y V V).hom ▷ X) ≫
          ((Y ◁ R.hom) ▷ X)) ≫
        (α_ Y (V ⊗ V) X).hom ≫ (Y ◁ (α_ V V X).hom) := by
    dsimp only [ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, X, Y, B, W]
    simp only [tensorHom_id, id_tensorHom]
    monoidal
  rw [hL, hR', hR]

/-- Left hexagon for `ybBraid`: braiding `V^{\otimes m₁} ⊗ V^{\otimes m₂}` past `V^{\otimes p}`. -/
theorem ybBraid_append_left {V : C} (R : V ⊗ V ≅ V ⊗ V) (m₁ m₂ p : ℕ) :
    ((monTensPowAppend V m₁ m₂).hom ▷ monTensPow V p) ≫ (ybBraid R (m₁ + m₂) p).hom =
      (α_ (monTensPow V m₁) (monTensPow V m₂) (monTensPow V p)).hom ≫
        (monTensPow V m₁ ◁ (ybBraid R m₂ p).hom) ≫
        (α_ (monTensPow V m₁) (monTensPow V p) (monTensPow V m₂)).inv ≫
        ((ybBraid R m₁ p).hom ▷ monTensPow V m₂) ≫
        (α_ (monTensPow V p) (monTensPow V m₁) (monTensPow V m₂)).hom ≫
        (monTensPow V p ◁ (monTensPowAppend V m₁ m₂).hom) := by
  induction m₁ with
  | zero =>
    have h0 : ∀ (k : ℕ) (hk : k = m₂),
        (((λ_ (monTensPow V m₂)).hom ≫
            (eqToIso (congrArg (monTensPow V) hk.symm)).hom) ▷ monTensPow V p) ≫
          (ybBraid R k p).hom =
        (α_ (𝟙_ C) (monTensPow V m₂) (monTensPow V p)).hom ≫
          (𝟙_ C ◁ (ybBraid R m₂ p).hom) ≫
          (α_ (𝟙_ C) (monTensPow V p) (monTensPow V m₂)).inv ≫
          (((λ_ (monTensPow V p)).hom ≫ (ρ_ (monTensPow V p)).inv) ▷ monTensPow V m₂) ≫
          (α_ (monTensPow V p) (𝟙_ C) (monTensPow V m₂)).hom ≫
          (monTensPow V p ◁ ((λ_ (monTensPow V m₂)).hom ≫
            (eqToIso (congrArg (monTensPow V) hk.symm)).hom)) := by
      intro k hk
      subst hk
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
      monoidal
    simpa only [monTensPow, monTensPowAppend, ybBraid, Iso.trans_hom, Iso.symm_hom] using
      h0 (0 + m₂) (Nat.zero_add m₂)
  | succ m₁ ih =>
    have hgoal : ∀ (k : ℕ) (hk : k = (m₁ + m₂) + 1),
        (((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ≫
            (V ◁ (monTensPowAppend V m₁ m₂).hom) ≫
            (eqToIso (by rw [hk] :
              V ⊗ monTensPow V (m₁ + m₂) = monTensPow V k)).hom) ▷ monTensPow V p) ≫
          (ybBraid R k p).hom =
        (α_ (V ⊗ monTensPow V m₁) (monTensPow V m₂) (monTensPow V p)).hom ≫
          ((V ⊗ monTensPow V m₁) ◁ (ybBraid R m₂ p).hom) ≫
          (α_ (V ⊗ monTensPow V m₁) (monTensPow V p) (monTensPow V m₂)).inv ≫
          ((ybBraid R (m₁ + 1) p).hom ▷ monTensPow V m₂) ≫
          (α_ (monTensPow V p) (V ⊗ monTensPow V m₁) (monTensPow V m₂)).hom ≫
          (monTensPow V p ◁ ((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ≫
            (V ◁ (monTensPowAppend V m₁ m₂).hom) ≫
            (eqToIso (by rw [hk] :
              V ⊗ monTensPow V (m₁ + m₂) = monTensPow V k)).hom)) := by
      intro k hk
      subst hk
      dsimp only [ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, eqToIso_refl]
      simp only [Category.comp_id, tensorHom_id, id_tensorHom]
      have ih' := congrArg (V ◁ ·) ih
      simp only [MonoidalCategory.whiskerLeft_comp] at ih'
      have hw := MonoidalCategory.whisker_exchange (ybBraidOne R p).hom
        (monTensPowAppend V m₁ m₂).hom
      have hswap :
          (V ◁ (monTensPow V p ◁ (monTensPowAppend V m₁ m₂).hom)) ≫
          (α_ V (monTensPow V p) (monTensPow V (m₁ + m₂))).inv ≫
          ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂)) =
          (α_ V (monTensPow V p) (monTensPow V m₁ ⊗ monTensPow V m₂)).inv ≫
          ((ybBraidOne R p).hom ▷ (monTensPow V m₁ ⊗ monTensPow V m₂)) ≫
          ((monTensPow V p ⊗ V) ◁ (monTensPowAppend V m₁ m₂).hom) := by
        have h1 :
            (V ◁ (monTensPow V p ◁ (monTensPowAppend V m₁ m₂).hom)) ≫
            (α_ V (monTensPow V p) (monTensPow V (m₁ + m₂))).inv ≫
            ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂)) =
            (α_ V (monTensPow V p) (monTensPow V m₁ ⊗ monTensPow V m₂)).inv ≫
            (((V ⊗ monTensPow V p) ◁ (monTensPowAppend V m₁ m₂).hom) ≫
              ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂))) := by monoidal
        rw [h1, hw]
      calc (((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ≫
              (V ◁ (monTensPowAppend V m₁ m₂).hom)) ▷ monTensPow V p) ≫
            (α_ V (monTensPow V (m₁ + m₂)) (monTensPow V p)).hom ≫
            (V ◁ (ybBraid R (m₁ + m₂) p).hom) ≫
            (α_ V (monTensPow V p) (monTensPow V (m₁ + m₂))).inv ≫
            ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂)) ≫
            (α_ (monTensPow V p) V (monTensPow V (m₁ + m₂))).hom
          = ((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ▷ monTensPow V p) ≫
            (α_ V (monTensPow V m₁ ⊗ monTensPow V m₂) (monTensPow V p)).hom ≫
            (V ◁ ((monTensPowAppend V m₁ m₂).hom ▷ monTensPow V p) ≫
              V ◁ (ybBraid R (m₁ + m₂) p).hom) ≫
            (α_ V (monTensPow V p) (monTensPow V (m₁ + m₂))).inv ≫
            ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂)) ≫
            (α_ (monTensPow V p) V (monTensPow V (m₁ + m₂))).hom := by monoidal
        _ = ((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ▷ monTensPow V p) ≫
            (α_ V (monTensPow V m₁ ⊗ monTensPow V m₂) (monTensPow V p)).hom ≫
            (V ◁ (α_ (monTensPow V m₁) (monTensPow V m₂) (monTensPow V p)).hom) ≫
            (V ◁ (monTensPow V m₁ ◁ (ybBraid R m₂ p).hom)) ≫
            (V ◁ (α_ (monTensPow V m₁) (monTensPow V p) (monTensPow V m₂)).inv) ≫
            (V ◁ ((ybBraid R m₁ p).hom ▷ monTensPow V m₂)) ≫
            (V ◁ (α_ (monTensPow V p) (monTensPow V m₁) (monTensPow V m₂)).hom) ≫
            ((V ◁ (monTensPow V p ◁ (monTensPowAppend V m₁ m₂).hom)) ≫
              (α_ V (monTensPow V p) (monTensPow V (m₁ + m₂))).inv ≫
              ((ybBraidOne R p).hom ▷ monTensPow V (m₁ + m₂))) ≫
            (α_ (monTensPow V p) V (monTensPow V (m₁ + m₂))).hom := by
              rw [ih']; simp only [Category.assoc]
        _ = ((α_ V (monTensPow V m₁) (monTensPow V m₂)).hom ▷ monTensPow V p) ≫
            (α_ V (monTensPow V m₁ ⊗ monTensPow V m₂) (monTensPow V p)).hom ≫
            (V ◁ (α_ (monTensPow V m₁) (monTensPow V m₂) (monTensPow V p)).hom) ≫
            (V ◁ (monTensPow V m₁ ◁ (ybBraid R m₂ p).hom)) ≫
            (V ◁ (α_ (monTensPow V m₁) (monTensPow V p) (monTensPow V m₂)).inv) ≫
            (V ◁ ((ybBraid R m₁ p).hom ▷ monTensPow V m₂)) ≫
            (V ◁ (α_ (monTensPow V p) (monTensPow V m₁) (monTensPow V m₂)).hom) ≫
            ((α_ V (monTensPow V p) (monTensPow V m₁ ⊗ monTensPow V m₂)).inv ≫
              ((ybBraidOne R p).hom ▷ (monTensPow V m₁ ⊗ monTensPow V m₂)) ≫
              ((monTensPow V p ⊗ V) ◁ (monTensPowAppend V m₁ m₂).hom)) ≫
            (α_ (monTensPow V p) V (monTensPow V (m₁ + m₂))).hom := by rw [hswap]
        _ = _ := by monoidal
    simpa only [monTensPowAppend, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
      id_tensorHom] using hgoal (m₁ + 1 + m₂) (Nat.succ_add m₁ m₂)

/-- Right hexagon for `ybBraid`: braiding `V^{\otimes m}` past `V^{\otimes p₁} ⊗ V^{\otimes p₂}`. -/
theorem ybBraid_append_right {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p₁ p₂ : ℕ) :
    (monTensPow V m ◁ (monTensPowAppend V p₁ p₂).hom) ≫ (ybBraid R m (p₁ + p₂)).hom =
      (α_ (monTensPow V m) (monTensPow V p₁) (monTensPow V p₂)).inv ≫
        ((ybBraid R m p₁).hom ▷ monTensPow V p₂) ≫
        (α_ (monTensPow V p₁) (monTensPow V m) (monTensPow V p₂)).hom ≫
        (monTensPow V p₁ ◁ (ybBraid R m p₂).hom) ≫
        (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv ≫
        ((monTensPowAppend V p₁ p₂).hom ▷ monTensPow V m) := by
  induction m with
  | zero =>
    simp only [monTensPow, ybBraid, Iso.trans_hom, Iso.symm_hom]
    monoidal
  | succ m ih =>
    dsimp only [monTensPow, ybBraid, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
    simp only [tensorHom_id, id_tensorHom]
    have ih' := congrArg (V ◁ ·) ih
    have h1 := congrArg (· ▷ monTensPow V m) (ybBraidOne_append R p₁ p₂)
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight] at ih' h1
    have hw := MonoidalCategory.whisker_exchange (ybBraidOne R p₁).hom (ybBraid R m p₂).hom
    have hswap :
        (V ◁ (monTensPow V p₁ ◁ (ybBraid R m p₂).hom)) ≫
          (V ◁ (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv) ≫
          (α_ V (monTensPow V p₁ ⊗ monTensPow V p₂) (monTensPow V m)).inv ≫
          ((α_ V (monTensPow V p₁) (monTensPow V p₂)).inv ▷ monTensPow V m) ≫
          (((ybBraidOne R p₁).hom ▷ monTensPow V p₂) ▷ monTensPow V m) =
        (α_ V (monTensPow V p₁) (monTensPow V m ⊗ monTensPow V p₂)).inv ≫
          ((ybBraidOne R p₁).hom ▷ (monTensPow V m ⊗ monTensPow V p₂)) ≫
          ((monTensPow V p₁ ⊗ V) ◁ (ybBraid R m p₂).hom) ≫
          (α_ (monTensPow V p₁ ⊗ V) (monTensPow V p₂) (monTensPow V m)).inv := by
      have hL :
          (V ◁ (monTensPow V p₁ ◁ (ybBraid R m p₂).hom)) ≫
            (V ◁ (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv) ≫
            (α_ V (monTensPow V p₁ ⊗ monTensPow V p₂) (monTensPow V m)).inv ≫
            ((α_ V (monTensPow V p₁) (monTensPow V p₂)).inv ▷ monTensPow V m) ≫
            (((ybBraidOne R p₁).hom ▷ monTensPow V p₂) ▷ monTensPow V m) =
          (α_ V (monTensPow V p₁) (monTensPow V m ⊗ monTensPow V p₂)).inv ≫
            (((V ⊗ monTensPow V p₁) ◁ (ybBraid R m p₂).hom) ≫
              ((ybBraidOne R p₁).hom ▷ (monTensPow V p₂ ⊗ monTensPow V m))) ≫
            (α_ (monTensPow V p₁ ⊗ V) (monTensPow V p₂) (monTensPow V m)).inv := by monoidal
      rw [hL, hw, Category.assoc]
    calc ((V ⊗ monTensPow V m) ◁ (monTensPowAppend V p₁ p₂).hom) ≫
          (α_ V (monTensPow V m) (monTensPow V (p₁ + p₂))).hom ≫
          (V ◁ (ybBraid R m (p₁ + p₂)).hom) ≫
          (α_ V (monTensPow V (p₁ + p₂)) (monTensPow V m)).inv ≫
          ((ybBraidOne R (p₁ + p₂)).hom ▷ monTensPow V m) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom
        = (α_ V (monTensPow V m) (monTensPow V p₁ ⊗ monTensPow V p₂)).hom ≫
          ((V ◁ (monTensPow V m ◁ (monTensPowAppend V p₁ p₂).hom)) ≫
            (V ◁ (ybBraid R m (p₁ + p₂)).hom)) ≫
          (α_ V (monTensPow V (p₁ + p₂)) (monTensPow V m)).inv ≫
          ((ybBraidOne R (p₁ + p₂)).hom ▷ monTensPow V m) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom := by monoidal
      _ = (α_ V (monTensPow V m) (monTensPow V p₁ ⊗ monTensPow V p₂)).hom ≫
          ((V ◁ (α_ (monTensPow V m) (monTensPow V p₁) (monTensPow V p₂)).inv) ≫
            (V ◁ ((ybBraid R m p₁).hom ▷ monTensPow V p₂)) ≫
            (V ◁ (α_ (monTensPow V p₁) (monTensPow V m) (monTensPow V p₂)).hom) ≫
            (V ◁ (monTensPow V p₁ ◁ (ybBraid R m p₂).hom)) ≫
            (V ◁ (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv) ≫
            (V ◁ ((monTensPowAppend V p₁ p₂).hom ▷ monTensPow V m))) ≫
          (α_ V (monTensPow V (p₁ + p₂)) (monTensPow V m)).inv ≫
          ((ybBraidOne R (p₁ + p₂)).hom ▷ monTensPow V m) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom := by
            rw [ih']
      _ = (α_ V (monTensPow V m) (monTensPow V p₁ ⊗ monTensPow V p₂)).hom ≫
          (V ◁ (α_ (monTensPow V m) (monTensPow V p₁) (monTensPow V p₂)).inv) ≫
          (V ◁ ((ybBraid R m p₁).hom ▷ monTensPow V p₂)) ≫
          (V ◁ (α_ (monTensPow V p₁) (monTensPow V m) (monTensPow V p₂)).hom) ≫
          (V ◁ (monTensPow V p₁ ◁ (ybBraid R m p₂).hom)) ≫
          (V ◁ (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv) ≫
          (α_ V (monTensPow V p₁ ⊗ monTensPow V p₂) (monTensPow V m)).inv ≫
          (((V ◁ (monTensPowAppend V p₁ p₂).hom) ▷ monTensPow V m) ≫
            ((ybBraidOne R (p₁ + p₂)).hom ▷ monTensPow V m)) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom := by monoidal
      _ = (α_ V (monTensPow V m) (monTensPow V p₁ ⊗ monTensPow V p₂)).hom ≫
          (V ◁ (α_ (monTensPow V m) (monTensPow V p₁) (monTensPow V p₂)).inv) ≫
          (V ◁ ((ybBraid R m p₁).hom ▷ monTensPow V p₂)) ≫
          (V ◁ (α_ (monTensPow V p₁) (monTensPow V m) (monTensPow V p₂)).hom) ≫
          ((V ◁ (monTensPow V p₁ ◁ (ybBraid R m p₂).hom)) ≫
            (V ◁ (α_ (monTensPow V p₁) (monTensPow V p₂) (monTensPow V m)).inv) ≫
            (α_ V (monTensPow V p₁ ⊗ monTensPow V p₂) (monTensPow V m)).inv ≫
            ((α_ V (monTensPow V p₁) (monTensPow V p₂)).inv ▷ monTensPow V m) ≫
            (((ybBraidOne R p₁).hom ▷ monTensPow V p₂) ▷ monTensPow V m)) ≫
          ((α_ (monTensPow V p₁) V (monTensPow V p₂)).hom ▷ monTensPow V m) ≫
          ((monTensPow V p₁ ◁ (ybBraidOne R p₂).hom) ▷ monTensPow V m) ≫
          ((α_ (monTensPow V p₁) (monTensPow V p₂) V).inv ▷ monTensPow V m) ≫
          (((monTensPowAppend V p₁ p₂).hom ▷ V) ▷ monTensPow V m) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom := by
            rw [h1]; simp only [Category.assoc]
      _ = (α_ V (monTensPow V m) (monTensPow V p₁ ⊗ monTensPow V p₂)).hom ≫
          (V ◁ (α_ (monTensPow V m) (monTensPow V p₁) (monTensPow V p₂)).inv) ≫
          (V ◁ ((ybBraid R m p₁).hom ▷ monTensPow V p₂)) ≫
          (V ◁ (α_ (monTensPow V p₁) (monTensPow V m) (monTensPow V p₂)).hom) ≫
          ((α_ V (monTensPow V p₁) (monTensPow V m ⊗ monTensPow V p₂)).inv ≫
            ((ybBraidOne R p₁).hom ▷ (monTensPow V m ⊗ monTensPow V p₂)) ≫
            ((monTensPow V p₁ ⊗ V) ◁ (ybBraid R m p₂).hom) ≫
            (α_ (monTensPow V p₁ ⊗ V) (monTensPow V p₂) (monTensPow V m)).inv) ≫
          ((α_ (monTensPow V p₁) V (monTensPow V p₂)).hom ▷ monTensPow V m) ≫
          ((monTensPow V p₁ ◁ (ybBraidOne R p₂).hom) ▷ monTensPow V m) ≫
          ((α_ (monTensPow V p₁) (monTensPow V p₂) V).inv ▷ monTensPow V m) ≫
          (((monTensPowAppend V p₁ p₂).hom ▷ V) ▷ monTensPow V m) ≫
          (α_ (monTensPow V (p₁ + p₂)) V (monTensPow V m)).hom := by rw [hswap]
      _ = _ := by monoidal

end PolymorphicYB

end Papers.arxiv_1210_6437

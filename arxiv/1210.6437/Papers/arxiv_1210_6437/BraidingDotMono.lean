/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotCat
public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.Linarith

/-!
# Monoidal Compatibility of $\Phi_m^n$ with Horizontal Whiskering

Establishes the coherence laws of `fundTensorPrependIso` (`fundTensorPrependIso_zero_right`,
`fundTensorPrependIso_assoc`), compatibility of divided-power ladder operators with `finPrepend`
(`repTensorLadderFDiv_prepend_left`, `repTensorLadderEDiv_prepend_left`,
`repTensorLadderFDiv_prepend_right`, `repTensorLadderEDiv_prepend_right`), and naturality of
`phiTruncFunctor` with respect to `dotTruncWRMap` and `dotTruncWLMap`
(`phiTruncFunctor_map_dotTruncWR`, `phiTruncFunctor_map_dotTruncWL`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

private theorem dite_pos_m {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α}
    (h : c) : (if h : c then t h else e h) = t h := by split_ifs; rfl

private theorem dite_neg_m {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : (if h : c then t h else e h) = e h := by split_ifs; rfl

/-! ### 1. Polymorphic monoidal coherence helpers -/

section MonoidalPrepHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem monoidal_prepend_assoc_step {A K' L R K'L K'LR LR K'LR' : C}
    (pK'L : K' ⊗ L ⟶ K'L) (pK'LR : K'L ⊗ R ⟶ K'LR)
    (pLR : L ⊗ R ⟶ LR) (pK'LR' : K' ⊗ LR ⟶ K'LR') (c : K'LR ⟶ K'LR')
    (ih : (pK'L ▷ R) ≫ pK'LR ≫ c = (α_ K' L R).hom ≫ (K' ◁ pLR) ≫ pK'LR') :
    (((α_ A K' L).hom ≫ (A ◁ pK'L)) ▷ R) ≫
        (α_ A K'L R).hom ≫ (A ◁ pK'LR) ≫ (A ◁ c) =
      (α_ (A ⊗ K') L R).hom ≫ ((A ⊗ K') ◁ pLR) ≫
        (α_ A K' LR).hom ≫ (A ◁ pK'LR') := by
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, Category.assoc, ih]
  rw [associator_naturality_right_assoc, whiskerLeft_comp, whiskerLeft_comp]
  rw [← Category.assoc ((α_ A K' L).hom ▷ R), ← pentagon_assoc]
  simp only [Category.assoc]

private theorem monoidal_prepend_ladder0 {A A' B B' K' L K'L : C}
    (f : A ⊗ B ⟶ A' ⊗ B') (p : K' ⊗ L ⟶ K'L) :
    (((α_ A B K').inv ≫ (f ▷ K') ≫ (α_ A' B' K').hom) ▷ L) ≫
        (α_ A' (B' ⊗ K') L).hom ≫ (A' ◁ ((α_ B' K' L).hom ≫ (B' ◁ p))) =
      (α_ A (B ⊗ K') L).hom ≫ (A ◁ ((α_ B K' L).hom ≫ (B ◁ p))) ≫
        (α_ A B K'L).inv ≫ (f ▷ K'L) ≫ (α_ A' B' K'L).hom := by
  have h1 : (A ◁ ((α_ B K' L).hom ≫ (B ◁ p))) ≫ (α_ A B K'L).inv =
      (A ◁ (α_ B K' L).hom) ≫ (α_ A B (K' ⊗ L)).inv ≫ ((A ⊗ B) ◁ p) := by
    rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]
  rw [← Category.assoc (A ◁ _), h1]
  have h2 : ((A ⊗ B) ◁ p) ≫ (f ▷ K'L) = (f ▷ (K' ⊗ L)) ≫ ((A' ⊗ B') ◁ p) := by
    rw [← whisker_exchange]
  rw [Category.assoc, Category.assoc, ← Category.assoc ((A ⊗ B) ◁ p), h2, Category.assoc]
  have h3 : ((A' ⊗ B') ◁ p) ≫ (α_ A' B' K'L).hom =
      (α_ A' B' (K' ⊗ L)).hom ≫ (A' ◁ (B' ◁ p)) := by
    rw [associator_naturality_right]
  rw [h3, ← Category.assoc (f ▷ (K' ⊗ L)), ← Category.assoc (α_ A B (K' ⊗ L)).inv]
  have h4 : ∀ {Z : C} (u : ((A ⊗ B) ⊗ K' ⊗ L) ⟶ Z),
      (α_ A (B ⊗ K') L).hom ≫ (A ◁ (α_ B K' L).hom) ≫ (α_ A B (K' ⊗ L)).inv ≫ u =
      ((α_ A B K').inv ▷ L) ≫ (α_ (A ⊗ B) K' L).hom ≫ u := by
    intro Z u
    have hp := pentagon A B K' L
    have hp' := congrArg (fun g ↦ ((α_ A B K').inv ▷ L) ≫ g ≫ (α_ A B (K' ⊗ L)).inv ≫ u) hp
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at hp'
    exact hp'
  simp only [Category.assoc]
  rw [h4]
  have h5 : (α_ (A ⊗ B) K' L).hom ≫ (f ▷ (K' ⊗ L)) =
      ((f ▷ K') ▷ L) ≫ (α_ (A' ⊗ B') K' L).hom := by
    rw [associator_naturality_left]
  rw [← Category.assoc (α_ (A ⊗ B) K' L).hom, h5]
  have h6 : (α_ (A' ⊗ B') K' L).hom ≫ (α_ A' B' (K' ⊗ L)).hom =
      ((α_ A' B' K').hom ▷ L) ≫ (α_ A' (B' ⊗ K') L).hom ≫ (A' ◁ (α_ B' K' L).hom) :=
    (pentagon A' B' K' L).symm
  rw [Category.assoc, ← Category.assoc (α_ (A' ⊗ B') K' L).hom, h6]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

private theorem monoidal_prepend_ladder_succ {A B₁ B₂ L B₁L B₂L : C}
    (g : B₁ ⟶ B₂) (p₁ : B₁ ⊗ L ⟶ B₁L) (p₂ : B₂ ⊗ L ⟶ B₂L) (gL : B₁L ⟶ B₂L)
    (ih : (g ▷ L) ≫ p₂ = p₁ ≫ gL) :
    ((A ◁ g) ▷ L) ≫ (α_ A B₂ L).hom ≫ (A ◁ p₂) =
      (α_ A B₁ L).hom ≫ (A ◁ p₁) ≫ (A ◁ gL) := by
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ih, whiskerLeft_comp]

end MonoidalPrepHelpers

/-! ### 2. `fundTensorPrependIso` coherence and ladder compatibility -/

section FundTensorPrependCoh

variable {K : Type u} [Field K] {q : K}

private theorem eqToIso_fundTensorObj_cast_zero {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    (w₁ w₂ : Fin 0 → ℕ) (h : fundTensorObj hq n w₁ = fundTensorObj hq n w₂) :
    (eqToIso h).hom = 𝟙 (𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) := by
  have hw : w₁ = w₂ := funext fun i ↦ i.elim0
  subst hw; rfl

private theorem eqToIso_hom_eq_id {C : Type*} [Category* C] {X : C} (h : X = X) :
    (eqToIso h).hom = 𝟙 X := eqToHom_refl X h

private theorem ite_pos {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private theorem ite_neg {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

private theorem finCons_zero' {m : ℕ} (a : ℕ) (w : Fin m → ℕ) :
    finCons a w 0 = a := rfl

private theorem finCons_succ' {m : ℕ} (a : ℕ) (w : Fin m → ℕ) (j : Fin m) :
    finCons a w j.succ = w j := rfl

private theorem finCons_one' {m : ℕ} (a b : ℕ) (w : Fin m → ℕ) :
    finCons a (finCons b w) 1 = b := rfl

private theorem finCons_succ_fun {m : ℕ} (a : ℕ) (w : Fin m → ℕ) :
    (fun j : Fin m ↦ finCons a w j.succ) = w := rfl

private theorem eqToIso_fundTensorObj_cast_succ {hq : q - q⁻¹ ≠ 0} {n m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (hm' : m₁ + 1 = m₂ + 1)
    (w₁ : Fin (m₁ + 1) → ℕ) (w₂ : Fin (m₂ + 1) → ℕ)
    (h0 : w₁ 0 = w₂ 0) (ht : ∀ i : Fin m₁, w₁ i.succ = w₂ ⟨i.1 + 1, by omega⟩)
    (heq : fundTensorObj hq n w₁ = fundTensorObj hq n w₂) :
    (eqToIso heq).hom =
      (eqToIso (congrArg (fundObj hq n) h0)).hom ⊗ₘ
        (eqToIso (fundTensorObj_cast hq hm (fun j ↦ w₁ j.succ) (fun j ↦ w₂ j.succ)
          (fun j ↦ ht j))).hom := by
  subst hm
  have hw : w₁ = w₂ := funext fun ⟨k, hk⟩ ↦ by
    cases k with
    | zero => exact h0
    | succ k' => exact ht ⟨k', by omega⟩
  subst hw; simp; rfl

/-- Right unitality of `fundTensorPrependIso`. -/
theorem fundTensorPrependIso_zero_right (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (w : Fin m → ℕ),
      (fundTensorPrependIso hq n w Fin.elim0).inv ≫
        (eqToIso (fundTensorObj_cast hq (Nat.zero_add m) (finPrepend w Fin.elim0) w
          (fun i ↦ finPrepend_zero_right_val w i))).hom =
        (ρ_ (fundTensorObj hq n w)).hom
  | 0, w => by
    rw [fundTensorPrependIso_zero_inv, eqToIso_fundTensorObj_cast_zero]
    change (λ_ (𝟙_ _)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ _)).hom
    rw [Category.comp_id]
    monoidal_coherence
  | m + 1, w => by
    have ih := fundTensorPrependIso_zero_right hq n (fun j : Fin m ↦ w j.succ)
    have hcast : (eqToIso (fundTensorObj_cast hq (Nat.zero_add (m + 1))
        (finPrepend w Fin.elim0) w (fun i ↦ finPrepend_zero_right_val w i))).hom =
        fundObj hq n (w 0) ◁
          (eqToIso (fundTensorObj_cast hq (Nat.zero_add m)
            (finPrepend (fun j : Fin m ↦ w j.succ) Fin.elim0) (fun j : Fin m ↦ w j.succ)
            (fun i ↦ finPrepend_zero_right_val (fun j : Fin m ↦ w j.succ) i))).hom := by
      have h := eqToIso_fundTensorObj_cast_succ (hq := hq) (n := n)
        (m₁ := 0 + m) (m₂ := m) (Nat.zero_add m) (Nat.zero_add (m + 1))
        (finPrepend (m₁ := m + 1) (m₂ := 0) w Fin.elim0) w rfl
        (fun j ↦ finPrepend_zero_right_val (fun i ↦ w i.succ) j)
        (fundTensorObj_cast hq (Nat.zero_add (m + 1))
          (finPrepend w Fin.elim0) w (fun i ↦ finPrepend_zero_right_val w i))
      rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
    have h1 : ((α_ (fundObj hq n (w 0)) (fundTensorObj hq n (fun j : Fin m ↦ w j.succ))
          (fundTensorObj hq n Fin.elim0)).hom ≫
        (fundObj hq n (w 0) ◁
          (fundTensorPrependIso hq n (fun j : Fin m ↦ w j.succ) Fin.elim0).inv)) ≫
        (fundObj hq n (w 0) ◁
          (eqToIso (fundTensorObj_cast hq (Nat.zero_add m)
            (finPrepend (fun j : Fin m ↦ w j.succ) Fin.elim0) (fun j : Fin m ↦ w j.succ)
            (fun i ↦ finPrepend_zero_right_val (fun j : Fin m ↦ w j.succ) i))).hom) =
        (ρ_ (fundObj hq n (w 0) ⊗ fundTensorObj hq n (fun j : Fin m ↦ w j.succ))).hom := by
      rw [Category.assoc, ← whiskerLeft_comp, ih]
      monoidal_coherence
    rw [fundTensorPrependIso_succ_inv, hcast]
    exact h1

/-- Associativity of `fundTensorPrependIso`. -/
theorem fundTensorPrependIso_assoc (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ m₃ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (r : Fin m₃ → ℕ),
      ((fundTensorPrependIso hq n k l).inv ▷ fundTensorObj hq n r) ≫
        (fundTensorPrependIso hq n (finPrepend k l) r).inv ≫
        (eqToIso (fundTensorObj_cast hq (Nat.add_assoc m₃ m₂ m₁).symm
          (finPrepend (finPrepend k l) r) (finPrepend k (finPrepend l r))
          (fun i ↦ finPrepend_assoc_val k l r i))).hom =
      (α_ (fundTensorObj hq n k) (fundTensorObj hq n l) (fundTensorObj hq n r)).hom ≫
        (fundTensorObj hq n k ◁ (fundTensorPrependIso hq n l r).inv) ≫
        (fundTensorPrependIso hq n k (finPrepend l r)).inv
  | 0, m₂, m₃, k, l, r => by
    rw [fundTensorPrependIso_zero_inv, fundTensorPrependIso_zero_inv]
    change ((λ_ (fundTensorObj hq n l)).hom ▷ fundTensorObj hq n r) ≫
        (fundTensorPrependIso hq n l r).inv ≫ 𝟙 _ =
      (α_ (𝟙_ _) (fundTensorObj hq n l) (fundTensorObj hq n r)).hom ≫
        (𝟙_ _ ◁ (fundTensorPrependIso hq n l r).inv) ≫
        (λ_ (fundTensorObj hq n (finPrepend l r))).hom
    rw [Category.comp_id, leftUnitor_naturality, ← Category.assoc]
    congr 1
    monoidal_coherence
  | m₁ + 1, m₂, m₃, k, l, r => by
    have ih := fundTensorPrependIso_assoc hq n (fun j : Fin m₁ ↦ k j.succ) l r
    have hcast : (eqToIso (fundTensorObj_cast hq (n := n) (Nat.add_assoc m₃ m₂ (m₁ + 1)).symm
        (finPrepend (finPrepend k l) r) (finPrepend k (finPrepend l r))
        (fun i ↦ finPrepend_assoc_val k l r i))).hom =
        fundObj hq n (k 0) ◁ (eqToIso (fundTensorObj_cast hq (n := n)
          (Nat.add_assoc m₃ m₂ m₁).symm
          (finPrepend (finPrepend (fun j : Fin m₁ ↦ k j.succ) l) r)
          (finPrepend (fun j : Fin m₁ ↦ k j.succ) (finPrepend l r))
          (fun i ↦ finPrepend_assoc_val (fun j : Fin m₁ ↦ k j.succ) l r i))).hom := by
      have h := eqToIso_fundTensorObj_cast_succ (hq := hq) (n := n)
        (m₁ := m₃ + (m₂ + m₁)) (m₂ := m₃ + m₂ + m₁)
        (Nat.add_assoc m₃ m₂ m₁).symm (Nat.add_assoc m₃ m₂ (m₁ + 1)).symm
        (finPrepend (m₁ := m₂ + (m₁ + 1)) (m₂ := m₃)
          (finPrepend (m₁ := m₁ + 1) (m₂ := m₂) k l) r)
        (finPrepend (m₁ := m₁ + 1) (m₂ := m₃ + m₂) k (finPrepend (m₁ := m₂) (m₂ := m₃) l r))
        rfl (fun j ↦ finPrepend_assoc_val (fun i ↦ k i.succ) l r j)
        (fundTensorObj_cast hq (n := n) (Nat.add_assoc m₃ m₂ (m₁ + 1)).symm
          (finPrepend (finPrepend k l) r) (finPrepend k (finPrepend l r))
          (fun i ↦ finPrepend_assoc_val k l r i))
      rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
    have h1 := monoidal_prepend_assoc_step
      (A := fundObj hq n (k 0))
      (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).inv
      (fundTensorPrependIso hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l) r).inv
      (fundTensorPrependIso hq n l r).inv
      (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) (finPrepend l r)).inv
      (eqToIso (fundTensorObj_cast hq (n := n) (Nat.add_assoc m₃ m₂ m₁).symm
        (finPrepend (finPrepend (fun j : Fin m₁ ↦ k j.succ) l) r)
        (finPrepend (fun j : Fin m₁ ↦ k j.succ) (finPrepend l r))
        (fun i ↦ finPrepend_assoc_val (fun j : Fin m₁ ↦ k j.succ) l r i))).hom
      ih
    rw [fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv,
      fundTensorPrependIso_succ_inv, hcast]
    exact h1

private theorem natWeightAddR_finPrepend_left {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₁ - 1)) (r : ℕ) :
    natWeightAddR (finPrepend k l) ⟨i.1, by omega⟩ r = finPrepend (natWeightAddR k i r) l := by
  ext j
  rw [natWeightAddR_apply]
  by_cases hj : j.1 < m₁
  · rw [finPrepend_apply_lt (natWeightAddR k i r) l j hj, natWeightAddR_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have h1a : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
      have h1b : (⟨j.1, hj⟩ : Fin m₁) = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
      rw [ite_pos h1a, ite_pos h1b, finPrepend_apply_lt k l ⟨i.1 + 1, by omega⟩ (by omega)]
    · by_cases h2 : j.1 = i.1
      · have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2a : j = ⟨i.1, by omega⟩ := Fin.ext h2
        have h2b : (⟨j.1, hj⟩ : Fin m₁) = ⟨i.1, by omega⟩ := Fin.ext h2
        rw [ite_neg h1a, ite_neg h1b, ite_pos h2a, ite_pos h2b,
          finPrepend_apply_lt k l ⟨i.1, by omega⟩ (by omega)]
      · have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2a : j ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        have h2b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        rw [ite_neg h1a, ite_neg h1b, ite_neg h2a, ite_neg h2b, finPrepend_apply_lt k l j hj]
  · have hge : m₁ ≤ j.1 := by omega
    have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2a : j ≠ ⟨i.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_neg h1a, ite_neg h2a, finPrepend_apply_ge k l j hge,
      finPrepend_apply_ge (natWeightAddR k i r) l j hge]

private theorem natWeightSubR_finPrepend_left {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₁ - 1)) (s : ℕ) :
    natWeightSubR (finPrepend k l) ⟨i.1, by omega⟩ s = finPrepend (natWeightSubR k i s) l := by
  ext j
  rw [natWeightSubR_apply]
  by_cases hj : j.1 < m₁
  · rw [finPrepend_apply_lt (natWeightSubR k i s) l j hj, natWeightSubR_apply]
    by_cases h1 : j.1 = i.1 + 1
    · have h1a : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
      have h1b : (⟨j.1, hj⟩ : Fin m₁) = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
      rw [ite_pos h1a, ite_pos h1b, finPrepend_apply_lt k l ⟨i.1 + 1, by omega⟩ (by omega)]
    · by_cases h2 : j.1 = i.1
      · have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2a : j = ⟨i.1, by omega⟩ := Fin.ext h2
        have h2b : (⟨j.1, hj⟩ : Fin m₁) = ⟨i.1, by omega⟩ := Fin.ext h2
        rw [ite_neg h1a, ite_neg h1b, ite_pos h2a, ite_pos h2b,
          finPrepend_apply_lt k l ⟨i.1, by omega⟩ (by omega)]
      · have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h2a : j ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        have h2b : (⟨j.1, hj⟩ : Fin m₁) ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        rw [ite_neg h1a, ite_neg h1b, ite_neg h2a, ite_neg h2b, finPrepend_apply_lt k l j hj]
  · have hge : m₁ ≤ j.1 := by omega
    have h1a : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2a : j ≠ ⟨i.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_neg h1a, ite_neg h2a, finPrepend_apply_ge k l j hge,
      finPrepend_apply_ge (natWeightSubR k i s) l j hge]

private theorem natWeightAddR_finPrepend_right {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₂ - 1)) (r : ℕ) :
    natWeightAddR (finPrepend k l) ⟨m₁ + i.1, by omega⟩ r = finPrepend k (natWeightAddR l i r) := by
  ext j
  rw [natWeightAddR_apply]
  by_cases hj : j.1 < m₁
  · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2a : j ≠ ⟨m₁ + i.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_neg h1a, ite_neg h2a, finPrepend_apply_lt k l j hj,
      finPrepend_apply_lt k (natWeightAddR l i r) j hj]
  · have hge : m₁ ≤ j.1 := by omega
    rw [finPrepend_apply_ge k (natWeightAddR l i r) j hge, natWeightAddR_apply]
    by_cases h1 : j.1 = m₁ + i.1 + 1
    · have h1a : j = ⟨m₁ + i.1 + 1, by omega⟩ := Fin.ext h1
      have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ite_pos h1a, ite_pos h1b,
        finPrepend_apply_ge k l ⟨m₁ + i.1 + 1, by omega⟩ (by dsimp; omega)]
      exact congrArg (· - r) (congrArg l (Fin.ext (by dsimp; omega)))
    · by_cases h2 : j.1 = m₁ + i.1
      · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h2a : j = ⟨m₁ + i.1, by omega⟩ := Fin.ext h2
        have h2b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_neg h1a, ite_neg h1b, ite_pos h2a, ite_pos h2b,
          finPrepend_apply_ge k l ⟨m₁ + i.1, by omega⟩ (by dsimp; omega)]
        exact congrArg (· + r) (congrArg l (Fin.ext (by dsimp; omega)))
      · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h2a : j ≠ ⟨m₁ + i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        have h2b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_neg h1a, ite_neg h1b, ite_neg h2a, ite_neg h2b, finPrepend_apply_ge k l j hge]

private theorem natWeightSubR_finPrepend_right {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₂ - 1)) (s : ℕ) :
    natWeightSubR (finPrepend k l) ⟨m₁ + i.1, by omega⟩ s = finPrepend k (natWeightSubR l i s) := by
  ext j
  rw [natWeightSubR_apply]
  by_cases hj : j.1 < m₁
  · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2a : j ≠ ⟨m₁ + i.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_neg h1a, ite_neg h2a, finPrepend_apply_lt k l j hj,
      finPrepend_apply_lt k (natWeightSubR l i s) j hj]
  · have hge : m₁ ≤ j.1 := by omega
    rw [finPrepend_apply_ge k (natWeightSubR l i s) j hge, natWeightSubR_apply]
    by_cases h1 : j.1 = m₁ + i.1 + 1
    · have h1a : j = ⟨m₁ + i.1 + 1, by omega⟩ := Fin.ext h1
      have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ite_pos h1a, ite_pos h1b,
        finPrepend_apply_ge k l ⟨m₁ + i.1 + 1, by omega⟩ (by dsimp; omega)]
      exact congrArg (· + s) (congrArg l (Fin.ext (by dsimp; omega)))
    · by_cases h2 : j.1 = m₁ + i.1
      · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h2a : j = ⟨m₁ + i.1, by omega⟩ := Fin.ext h2
        have h2b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_neg h1a, ite_neg h1b, ite_pos h2a, ite_pos h2b,
          finPrepend_apply_ge k l ⟨m₁ + i.1, by omega⟩ (by dsimp; omega)]
        exact congrArg (· - s) (congrArg l (Fin.ext (by dsimp; omega)))
      · have h1a : j ≠ ⟨m₁ + i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have h1b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have h2a : j ≠ ⟨m₁ + i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        have h2b : (⟨j.1 - m₁, by omega⟩ : Fin m₂) ≠ ⟨i.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_neg h1a, ite_neg h1b, ite_neg h2a, ite_neg h2b, finPrepend_apply_ge k l j hge]

/-- Compatibility of `repTensorLadderFDiv` with right whiskering via `fundTensorPrependIso`. -/
private theorem repTensorLadderFDiv_prepend_left (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₁ - 1)) (r : ℕ),
      (repTensorLadderFDiv hq n k i r ▷ fundTensorObj hq n l) ≫
        (fundTensorPrependIso hq n (natWeightAddR k i r) l).inv =
      (fundTensorPrependIso hq n k l).inv ≫
        repTensorLadderFDiv hq n (finPrepend k l) ⟨i.1, by omega⟩ r ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_finPrepend_left k l i r))).hom
  | 0, _, _, _, i, _ => Fin.elim0 i
  | 1, _, _, _, i, _ => Fin.elim0 i
  | m₁ + 2, m₂, k, l, ⟨0, _⟩, r => by
    have h1 : (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightAddR_finPrepend_left k l ⟨0, by omega⟩ r))).hom =
        𝟙 (fundTensorObj hq n (natWeightAddR (finPrepend k l) ⟨0, by omega⟩ r)) :=
      eqToIso_hom_eq_id _
    have hcomp : repTensorLadderFDiv hq n (finPrepend k l) ⟨0, by omega⟩ r ≫
        (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightAddR_finPrepend_left k l ⟨0, by omega⟩ r))).hom =
        repTensorLadderFDiv hq n (finPrepend k l) ⟨0, by omega⟩ r :=
      (congrArg (repTensorLadderFDiv hq n (finPrepend k l) ⟨0, by omega⟩ r ≫ ·) h1).trans
        (Category.comp_id _)
    have hmid := monoidal_prepend_ladder0 (repLadderF hq n (k 0) (k 1) r)
      (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ.succ) l).inv
    rw [← Category.assoc (α_ (fundObj hq n (k 0)) _ _).hom] at hmid
    rw [hcomp, repTensorLadderFDiv_zero_idx, repTensorLadderFDiv_zero_idx,
      fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv,
      fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv]
    dsimp only [natWeightAddR, finPrepend]
    simp only [finCons_zero', finCons_one', finCons_succ', Fin.succ_zero_eq_one]
    exact hmid
  | m₁ + 2, m₂, k, l, ⟨p + 1, hp⟩, r => by
    have ih := repTensorLadderFDiv_prepend_left hq n (fun j : Fin (m₁ + 1) ↦ k j.succ) l
      ⟨p, by omega⟩ r
    have hcast : (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightAddR_finPrepend_left k l ⟨p + 1, hp⟩ r))).hom =
        fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightAddR_finPrepend_left (fun j : Fin (m₁ + 1) ↦ k j.succ) l
            ⟨p, by omega⟩ r))).hom := by
      have h := eqToIso_fundTensorObj_succ (hq := hq) (n := n)
        (natWeightAddR_finPrepend_left k l ⟨p + 1, hp⟩ r)
      rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
    have hmid := monoidal_prepend_ladder_succ (A := fundObj hq n (k 0)) _ _ _ _ ih
    rw [whiskerLeft_comp, ← Category.assoc (α_ (fundObj hq n (k 0)) _ _).hom] at hmid
    have hL := fundTensorPrependIso_succ_inv (n := n) hq (natWeightAddR k ⟨p + 1, hp⟩ r) l
    have hR := fundTensorPrependIso_succ_inv (n := n) hq k l
    have hstep2 : repTensorLadderFDiv hq n (finPrepend k l) ⟨p + 1, by omega⟩ r =
        fundObj hq n (k 0) ◁
          repTensorLadderFDiv hq n (finPrepend (fun j : Fin (m₁ + 1) ↦ k j.succ) l)
            ⟨p, by omega⟩ r :=
      repTensorLadderFDiv_succ_idx (m := m₂ + m₁) hq n
        (finPrepend (m₁ := m₁ + 2) (m₂ := m₂) k l) (by omega) r
    rw [repTensorLadderFDiv_succ_idx, hstep2, hL, hR, hcast]
    dsimp only [natWeightAddR]
    simp only [finCons_zero', finCons_succ_fun]
    exact hmid

private theorem repTensorLadderEDiv_prepend_left_zero {hq : q - q⁻¹ ≠ 0} {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 2) → ℕ) (l : Fin m₂ → ℕ) (s : ℕ) :
    (repTensorLadderEDiv hq n k ⟨0, Nat.succ_pos _⟩ s ▷ fundTensorObj hq n l) ≫
      (fundTensorPrependIso hq n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ s) l).inv =
    (fundTensorPrependIso hq n k l).inv ≫
      repTensorLadderEDiv hq n (finPrepend k l) ⟨0, by omega⟩ s ≫
      (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightSubR_finPrepend_left k l ⟨0, Nat.succ_pos _⟩ s))).hom := by
  have h1 : (eqToIso (congrArg (fundTensorObj hq n)
      (natWeightSubR_finPrepend_left k l ⟨0, Nat.succ_pos _⟩ s))).hom =
      𝟙 (fundTensorObj hq n (natWeightSubR (finPrepend k l) ⟨0, by omega⟩ s)) :=
    eqToIso_hom_eq_id _
  have hcomp : repTensorLadderEDiv hq n (finPrepend k l) ⟨0, by omega⟩ s ≫
      (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightSubR_finPrepend_left k l ⟨0, Nat.succ_pos _⟩ s))).hom =
      repTensorLadderEDiv hq n (finPrepend k l) ⟨0, by omega⟩ s :=
    (congrArg (repTensorLadderEDiv hq n (finPrepend k l) ⟨0, by omega⟩ s ≫ ·) h1).trans
      (Category.comp_id _)
  have hmid := monoidal_prepend_ladder0 (repLadderE hq n (k 0) (k 1) s)
    (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ.succ) l).inv
  rw [← Category.assoc (α_ (fundObj hq n (k 0)) _ _).hom] at hmid
  rw [hcomp, repTensorLadderEDiv_zero_idx, repTensorLadderEDiv_zero_idx,
    fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv,
    fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv]
  dsimp only [natWeightSubR, finPrepend]
  simp only [finCons_zero', finCons_one', finCons_succ', Fin.succ_zero_eq_one]
  exact hmid

/-- Compatibility of `repTensorLadderEDiv` with right whiskering via `fundTensorPrependIso`. -/
private theorem repTensorLadderEDiv_prepend_left (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₁ - 1)) (s : ℕ),
      (repTensorLadderEDiv hq n k i s ▷ fundTensorObj hq n l) ≫
        (fundTensorPrependIso hq n (natWeightSubR k i s) l).inv =
      (fundTensorPrependIso hq n k l).inv ≫
        repTensorLadderEDiv hq n (finPrepend k l) ⟨i.1, by omega⟩ s ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_finPrepend_left k l i s))).hom
  | 0, _, _, _, i, _ => Fin.elim0 i
  | 1, _, _, _, i, _ => Fin.elim0 i
  | _ + 2, _, k, l, ⟨0, _⟩, s => repTensorLadderEDiv_prepend_left_zero k l s
  | m₁ + 2, m₂, k, l, ⟨p + 1, hp⟩, s => by
    have ih := repTensorLadderEDiv_prepend_left hq n (fun j : Fin (m₁ + 1) ↦ k j.succ) l
      ⟨p, by omega⟩ s
    have hcast : (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightSubR_finPrepend_left k l ⟨p + 1, hp⟩ s))).hom =
        fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightSubR_finPrepend_left (fun j : Fin (m₁ + 1) ↦ k j.succ) l
            ⟨p, by omega⟩ s))).hom := by
      have h := eqToIso_fundTensorObj_succ (hq := hq) (n := n)
        (natWeightSubR_finPrepend_left k l ⟨p + 1, hp⟩ s)
      rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
    have hmid := monoidal_prepend_ladder_succ (A := fundObj hq n (k 0)) _ _ _ _ ih
    rw [whiskerLeft_comp, ← Category.assoc (α_ (fundObj hq n (k 0)) _ _).hom] at hmid
    have hL := fundTensorPrependIso_succ_inv (n := n) hq (natWeightSubR k ⟨p + 1, hp⟩ s) l
    have hR := fundTensorPrependIso_succ_inv (n := n) hq k l
    have hstep2 : repTensorLadderEDiv hq n (finPrepend k l) ⟨p + 1, by omega⟩ s =
        fundObj hq n (k 0) ◁
          repTensorLadderEDiv hq n (finPrepend (fun j : Fin (m₁ + 1) ↦ k j.succ) l)
            ⟨p, by omega⟩ s :=
      repTensorLadderEDiv_succ_idx (m := m₂ + m₁) hq n
        (finPrepend (m₁ := m₁ + 2) (m₂ := m₂) k l) (by omega) s
    rw [repTensorLadderEDiv_succ_idx, hstep2, hL, hR, hcast]
    dsimp only [natWeightSubR]
    simp only [finCons_zero', finCons_succ_fun]
    exact hmid

private theorem repTensorLadderFDiv_idx_eq {hq : q - q⁻¹ ≠ 0} {n m : ℕ}
    (w : Fin m → ℕ) {p₁ p₂ : Fin (m - 1)} (hp : p₁ = p₂) (r : ℕ) :
    repTensorLadderFDiv hq n w p₁ r =
      repTensorLadderFDiv hq n w p₂ r ≫
        (eqToIso (congrArg (fundTensorObj hq n) (by subst hp; rfl))).hom := by
  subst hp; simp

private theorem repTensorLadderEDiv_idx_eq {hq : q - q⁻¹ ≠ 0} {n m : ℕ}
    (w : Fin m → ℕ) {p₁ p₂ : Fin (m - 1)} (hp : p₁ = p₂) (s : ℕ) :
    repTensorLadderEDiv hq n w p₁ s =
      repTensorLadderEDiv hq n w p₂ s ≫
        (eqToIso (congrArg (fundTensorObj hq n) (by subst hp; rfl))).hom := by
  subst hp; simp

private theorem natWeightAddR_finCons_succ :
    ∀ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ)
      (p' : Fin (m + 1 - 1)) (_hp : p'.1 = p.1 + 1),
      finCons a (natWeightAddR t p r) = natWeightAddR (finCons a t) p' r
  | 0, _, _, p, _, _, _ => Fin.elim0 p
  | _ + 1, _, _, _, _, ⟨0, _⟩, hp => by dsimp at hp; omega
  | _ + 1, _, _, ⟨q', _⟩, _, ⟨p' + 1, _⟩, hp => by
      dsimp at hp; have hq : p' = q' := by omega
      subst hq; rfl

private theorem natWeightSubR_finCons_succ :
    ∀ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (p : Fin (m - 1)) (s : ℕ)
      (p' : Fin (m + 1 - 1)) (_hp : p'.1 = p.1 + 1),
      finCons a (natWeightSubR t p s) = natWeightSubR (finCons a t) p' s
  | 0, _, _, p, _, _, _ => Fin.elim0 p
  | _ + 1, _, _, _, _, ⟨0, _⟩, hp => by dsimp at hp; omega
  | _ + 1, _, _, ⟨q', _⟩, _, ⟨p' + 1, _⟩, hp => by
      dsimp at hp; have hq : p' = q' := by omega
      subst hq; rfl

private theorem repTensorLadderFDiv_finCons_succ {hq : q - q⁻¹ ≠ 0} {n : ℕ} :
    ∀ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ)
      (p' : Fin (m + 1 - 1)) (hp : p'.1 = p.1 + 1),
      repTensorLadderFDiv hq n (finCons a t) p' r =
        (fundObj hq n a ◁ repTensorLadderFDiv hq n t p r) ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_finCons_succ a t p r p' hp))).hom
  | 0, _, _, p, _, _, _ => Fin.elim0 p
  | _ + 1, _, _, _, _, ⟨0, _⟩, hp => by dsimp at hp; omega
  | _ + 1, a, t, ⟨q', hq'⟩, r, ⟨p' + 1, hp'⟩, hp => by
      dsimp at hp; have hqp : p' = q' := by omega
      subst hqp
      have h1 : (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightAddR_finCons_succ a t ⟨p', hq'⟩ r ⟨p' + 1, hp'⟩ hp))).hom = 𝟙 _ :=
        eqToIso_hom_eq_id _
      rw [repTensorLadderFDiv_succ_idx]
      exact (Category.comp_id _).symm.trans
        (congrArg ((fundObj hq n a ◁ repTensorLadderFDiv hq n t ⟨p', hq'⟩ r) ≫ ·) h1.symm)

private theorem repTensorLadderEDiv_finCons_succ {hq : q - q⁻¹ ≠ 0} {n : ℕ} :
    ∀ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (p : Fin (m - 1)) (s : ℕ)
      (p' : Fin (m + 1 - 1)) (hp : p'.1 = p.1 + 1),
      repTensorLadderEDiv hq n (finCons a t) p' s =
        (fundObj hq n a ◁ repTensorLadderEDiv hq n t p s) ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_finCons_succ a t p s p' hp))).hom
  | 0, _, _, p, _, _, _ => Fin.elim0 p
  | _ + 1, _, _, _, _, ⟨0, _⟩, hp => by dsimp at hp; omega
  | _ + 1, a, t, ⟨q', hq'⟩, s, ⟨p' + 1, hp'⟩, hp => by
      dsimp at hp; have hqp : p' = q' := by omega
      subst hqp
      have h1 : (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightSubR_finCons_succ a t ⟨p', hq'⟩ s ⟨p' + 1, hp'⟩ hp))).hom = 𝟙 _ :=
        eqToIso_hom_eq_id _
      rw [repTensorLadderEDiv_succ_idx]
      exact (Category.comp_id _).symm.trans
        (congrArg ((fundObj hq n a ◁ repTensorLadderEDiv hq n t ⟨p', hq'⟩ s) ≫ ·) h1.symm)

/-- Compatibility of `repTensorLadderFDiv` with left whiskering via `fundTensorPrependIso`. -/
private theorem repTensorLadderFDiv_prepend_right (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₂ - 1)) (r : ℕ),
      (fundTensorObj hq n k ◁ repTensorLadderFDiv hq n l i r) ≫
        (fundTensorPrependIso hq n k (natWeightAddR l i r)).inv =
      (fundTensorPrependIso hq n k l).inv ≫
        repTensorLadderFDiv hq n (finPrepend k l) ⟨m₁ + i.1, by omega⟩ r ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_finPrepend_right k l i r))).hom
  | 0, m₂, k, l, i, r => by
    rw [fundTensorPrependIso_zero_inv, fundTensorPrependIso_zero_inv]
    have hidx : (⟨0 + i.1, by omega⟩ : Fin (m₂ - 1)) = i := by ext; dsimp; omega
    have h1 : ∀ (h : fundTensorObj hq n (natWeightAddR l ⟨0 + i.1, by omega⟩ r) =
        fundTensorObj hq n (natWeightAddR l i r)),
        repTensorLadderFDiv hq n l ⟨0 + i.1, by omega⟩ r ≫ (eqToIso h).hom =
        repTensorLadderFDiv hq n l i r := by
      intro h
      rw [repTensorLadderFDiv_idx_eq l hidx r, Category.assoc]
      simp [eqToIso.hom, eqToHom_trans]
    have h1' := h1 (congrArg (fundTensorObj hq n) (natWeightAddR_finPrepend_right k l i r))
    have hlu := leftUnitor_naturality (repTensorLadderFDiv hq n l i r)
    exact hlu.trans (congrArg ((λ_ (fundTensorObj hq n l)).hom ≫ ·) h1'.symm)
  | m₁ + 1, m₂, k, l, i, r => by
    have ih := repTensorLadderFDiv_prepend_right hq n (fun j : Fin m₁ ↦ k j.succ) l i r
    have hstep := repTensorLadderFDiv_finCons_succ (hq := hq) (n := n)
      (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
      ⟨m₁ + i.1, by have := i.2; omega⟩ r
      ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)
    have hstep' : repTensorLadderFDiv hq n (finPrepend k l) ⟨m₁ + 1 + i.1, by omega⟩ r ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_finPrepend_right k l i r))).hom =
        fundObj hq n (k 0) ◁
          (repTensorLadderFDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by omega⟩ r ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r))).hom) := by
      have hstep0 : repTensorLadderFDiv hq n (finPrepend k l) ⟨m₁ + 1 + i.1, by omega⟩ r =
          (fundObj hq n (k 0) ◁
            repTensorLadderFDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
              ⟨m₁ + i.1, by omega⟩ r) ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAddR_finCons_succ (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
              ⟨m₁ + i.1, by have := i.2; omega⟩ r
              ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)))).hom := hstep
      have hcast : (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightAddR_finCons_succ (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by have := i.2; omega⟩ r
            ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)))).hom ≫
          (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_finPrepend_right k l i r))).hom =
          fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r))).hom := by
        have h := eqToIso_fundTensorObj_succ (hq := hq) (n := n)
          (congrArg (finCons (k 0))
            (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r))
        have h' : (eqToIso (congrArg (fundTensorObj hq n)
            (congrArg (finCons (k 0))
              (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r)))).hom =
            fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
              (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r))).hom := by
          rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
        rw [← h']
        simp only [eqToIso.hom]
        exact eqToHom_trans _ _
      rw [hstep0]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcast).trans
        (whiskerLeft_comp _ _ _).symm)
    have hmid : ((fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ)) ◁
          repTensorLadderFDiv hq n l i r) ≫
        (α_ (fundObj hq n (k 0)) (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
          (fundTensorObj hq n (natWeightAddR l i r))).hom ≫
        (fundObj hq n (k 0) ◁
          (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) (natWeightAddR l i r)).inv) =
        ((α_ (fundObj hq n (k 0)) (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
          (fundTensorObj hq n l)).hom ≫
        (fundObj hq n (k 0) ◁ (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).inv)) ≫
        (fundObj hq n (k 0) ◁
          (repTensorLadderFDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by omega⟩ r ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAddR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i r))).hom)) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ih, whiskerLeft_comp,
        Category.assoc]
    rw [fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv, hstep']
    exact hmid

/-- Compatibility of `repTensorLadderEDiv` with left whiskering via `fundTensorPrependIso`. -/
private theorem repTensorLadderEDiv_prepend_right (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (i : Fin (m₂ - 1)) (s : ℕ),
      (fundTensorObj hq n k ◁ repTensorLadderEDiv hq n l i s) ≫
        (fundTensorPrependIso hq n k (natWeightSubR l i s)).inv =
      (fundTensorPrependIso hq n k l).inv ≫
        repTensorLadderEDiv hq n (finPrepend k l) ⟨m₁ + i.1, by omega⟩ s ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_finPrepend_right k l i s))).hom
  | 0, m₂, k, l, i, s => by
    rw [fundTensorPrependIso_zero_inv, fundTensorPrependIso_zero_inv]
    have hidx : (⟨0 + i.1, by omega⟩ : Fin (m₂ - 1)) = i := by ext; dsimp; omega
    have h1 : ∀ (h : fundTensorObj hq n (natWeightSubR l ⟨0 + i.1, by omega⟩ s) =
        fundTensorObj hq n (natWeightSubR l i s)),
        repTensorLadderEDiv hq n l ⟨0 + i.1, by omega⟩ s ≫ (eqToIso h).hom =
        repTensorLadderEDiv hq n l i s := by
      intro h
      rw [repTensorLadderEDiv_idx_eq l hidx s, Category.assoc]
      simp [eqToIso.hom, eqToHom_trans]
    have h1' := h1 (congrArg (fundTensorObj hq n) (natWeightSubR_finPrepend_right k l i s))
    have hlu := leftUnitor_naturality (repTensorLadderEDiv hq n l i s)
    exact hlu.trans (congrArg ((λ_ (fundTensorObj hq n l)).hom ≫ ·) h1'.symm)
  | m₁ + 1, m₂, k, l, i, s => by
    have ih := repTensorLadderEDiv_prepend_right hq n (fun j : Fin m₁ ↦ k j.succ) l i s
    have hstep := repTensorLadderEDiv_finCons_succ (hq := hq) (n := n)
      (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
      ⟨m₁ + i.1, by have := i.2; omega⟩ s
      ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)
    have hstep' : repTensorLadderEDiv hq n (finPrepend k l) ⟨m₁ + 1 + i.1, by omega⟩ s ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_finPrepend_right k l i s))).hom =
        fundObj hq n (k 0) ◁
          (repTensorLadderEDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by omega⟩ s ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s))).hom) := by
      have hstep0 : repTensorLadderEDiv hq n (finPrepend k l) ⟨m₁ + 1 + i.1, by omega⟩ s =
          (fundObj hq n (k 0) ◁
            repTensorLadderEDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
              ⟨m₁ + i.1, by omega⟩ s) ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSubR_finCons_succ (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
              ⟨m₁ + i.1, by have := i.2; omega⟩ s
              ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)))).hom := hstep
      have hcast : (eqToIso (congrArg (fundTensorObj hq n)
          (natWeightSubR_finCons_succ (k 0) (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by have := i.2; omega⟩ s
            ⟨m₁ + 1 + i.1, by have := i.2; omega⟩ (by dsimp; omega)))).hom ≫
          (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_finPrepend_right k l i s))).hom =
          fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s))).hom := by
        have h := eqToIso_fundTensorObj_succ (hq := hq) (n := n)
          (congrArg (finCons (k 0))
            (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s))
        have h' : (eqToIso (congrArg (fundTensorObj hq n)
            (congrArg (finCons (k 0))
              (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s)))).hom =
            fundObj hq n (k 0) ◁ (eqToIso (congrArg (fundTensorObj hq n)
              (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s))).hom := by
          rw [h]; change 𝟙 _ ⊗ₘ _ = _; exact id_tensorHom _ _
        rw [← h']
        simp only [eqToIso.hom]
        exact eqToHom_trans _ _
      rw [hstep0]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcast).trans
        (whiskerLeft_comp _ _ _).symm)
    have hmid : ((fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ)) ◁
          repTensorLadderEDiv hq n l i s) ≫
        (α_ (fundObj hq n (k 0)) (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
          (fundTensorObj hq n (natWeightSubR l i s))).hom ≫
        (fundObj hq n (k 0) ◁
          (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) (natWeightSubR l i s)).inv) =
        ((α_ (fundObj hq n (k 0)) (fundTensorObj hq n (fun j : Fin m₁ ↦ k j.succ))
          (fundTensorObj hq n l)).hom ≫
        (fundObj hq n (k 0) ◁ (fundTensorPrependIso hq n (fun j : Fin m₁ ↦ k j.succ) l).inv)) ≫
        (fundObj hq n (k 0) ◁
          (repTensorLadderEDiv hq n (finPrepend (fun j : Fin m₁ ↦ k j.succ) l)
            ⟨m₁ + i.1, by omega⟩ s ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSubR_finPrepend_right (fun j : Fin m₁ ↦ k j.succ) l i s))).hom)) := by
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ih, whiskerLeft_comp,
        Category.assoc]
    rw [fundTensorPrependIso_succ_inv, fundTensorPrependIso_succ_inv, hstep']
    exact hmid

end FundTensorPrependCoh

/-! ### 3. Compatibility of `phiTruncFunctor` with `dotTruncWRMap` and `dotTruncWLMap` -/

section PhiTruncWhisker

variable {K : Type u} [Field K]

private theorem repZeroObj_elem_zero {q : K} {n : ℕ} (a : repZeroObj q n) : a = 0 :=
  congrArg (fun φ : repZeroObj q n ⟶ repZeroObj q n ↦ φ.hom.hom a)
    (repZeroObj_hom_eq_zero_left (𝟙 (repZeroObj q n)))

private theorem repZeroObj_tensor_dom_left_zero {q : K} {n : ℕ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)} (f : repZeroObj q n ⊗ X ⟶ Y) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_; change f.hom.hom z = 0
  have hz : z = 0 := by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n) (repZeroObj q n) X
    apply e.injective; rw [map_zero]
    induction e z using TensorProduct.inductionOn with
    | tmul a b => rw [repZeroObj_elem_zero a, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz, map_zero]

private theorem repZeroObj_tensor_dom_right_zero {q : K} {n : ℕ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⊗ repZeroObj q n ⟶ Y) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_; change f.hom.hom z = 0
  have hz : z = 0 := by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n) X (repZeroObj q n)
    apply e.injective; rw [map_zero]
    induction e z using TensorProduct.inductionOn with
    | tmul a b => rw [repZeroObj_elem_zero b, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz, map_zero]

theorem toNat_glPrepend_right {m₁ m₂ : ℕ} (w : GlWeight m₁) (l : Fin m₂ → ℕ) :
    finPrepend (fun j ↦ (w j).toNat) l = fun j ↦ (glPrepend w (natToGlWeight l) j).toNat := by
  ext j
  by_cases hj : j.1 < m₁
  · rw [finPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
  · rw [finPrepend_apply_ge _ _ _ (by omega), glPrepend_apply_ge _ _ _ (by omega)]
    exact (Int.toNat_natCast _).symm

theorem toNat_glPrepend_left {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (w : GlWeight m₂) :
    finPrepend k (fun j ↦ (w j).toNat) = fun j ↦ (glPrepend (natToGlWeight k) w j).toNat := by
  ext j
  by_cases hj : j.1 < m₁
  · rw [finPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
    exact (Int.toNat_natCast _).symm
  · rw [finPrepend_apply_ge _ _ _ (by omega), glPrepend_apply_ge _ _ _ (by omega)]

/-- Right-whiskering compatibility of `phiTruncFunctor` with `fundTensorPrependIso`. -/
theorem phiTruncFunctor_map_dotTruncWR {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m₁ m₂ n : ℕ} (l : Fin m₂ → ℕ) (hl : ∀ j, l j ≤ n)
    {w₁ w₂ : GlWeight m₁} (hw₁ : IsNBounded n w₁) (hw₂ : IsNBounded n w₂)
    (f : dotTruncObj (K := K) (q := (u : K)) m₁ n w₁ ⟶ dotTruncObj m₁ n w₂) :
    let hq' := hq.sub_inv_ne_zero
    (((eqToIso (phiTruncFunctor_obj_eq hq hw₁)).inv ≫
        (phiTruncFunctor hq m₁ n).map f ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hw₂)).hom) ▷ fundTensorObj hq' n l) ≫
      (fundTensorPrependIso hq' n (fun j ↦ (w₂ j).toNat) l).inv =
    (fundTensorPrependIso hq' n (fun j ↦ (w₁ j).toNat) l).inv ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w₁ l))).hom ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hw₁
        (isNBounded_natToGlWeight hl)))).inv ≫
      (phiTruncFunctor hq (m₂ + m₁) n).map (dotTruncWRMap (natToGlWeight l) f) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hw₂
        (isNBounded_natToGlWeight hl)))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w₂ l).symm)).hom := by
  let hq' := hq.sub_inv_ne_zero
  let hlnb := isNBounded_natToGlWeight hl
  let preHom : ∀ (X : DotUqGlTrunc K (u : K) m₁ n),
      (phiTruncFunctor hq m₁ n).obj X ⊗ fundTensorObj hq' n l ⟶
        (phiTruncFunctor hq (m₂ + m₁) n).obj
          ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).obj X) := fun X ↦
    if hw : IsNBounded n (dotTruncWeight X) then
      have hw' : IsNBounded n (glPrepend (dotTruncWeight X) (natToGlWeight l)) :=
        isNBounded_glPrepend hw hlnb
      ((eqToIso (phiObj_of_isNBounded hq' hw)).hom ▷ fundTensorObj hq' n l) ≫
        (fundTensorPrependIso hq' n (fun j ↦ (dotTruncWeight X j).toNat) l).inv ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right _ l))).hom ≫
        (eqToIso (phiObj_of_isNBounded hq' hw')).inv
    else 0
  have hpre_pos : ∀ {w : GlWeight m₁} (hw : IsNBounded n w),
      preHom (dotTruncObj m₁ n w) =
        ((eqToIso (phiTruncFunctor_obj_eq hq hw)).hom ▷ fundTensorObj hq' n l) ≫
          (fundTensorPrependIso hq' n (fun j ↦ (w j).toNat) l).inv ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w l))).hom ≫
          (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hw hlnb))).inv := by
    intro w hw
    change (if h : IsNBounded n w then _ else 0) = _
    rw [dite_pos_m hw]; rfl
  have hpre_neg : ∀ {w : GlWeight m₁} (hw : ¬ IsNBounded n w),
      preHom (dotTruncObj m₁ n w) = 0 := by
    intro w hw
    change (if h : IsNBounded n w then _ else 0) = 0
    rw [dite_neg_m hw]
  have hind : ∀ {X Y : DotUqGlTrunc K (u : K) m₁ n} (g : X ⟶ Y),
      ((phiTruncFunctor hq m₁ n).map g ▷ fundTensorObj hq' n l) ≫ preHom Y =
        preHom X ≫ (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).map g) := by
    intro X Y g
    refine dotTrunc_hom_ind
      (fun {A B} u0 ↦
        ((phiTruncFunctor hq m₁ n).map u0 ▷ fundTensorObj hq' n l) ≫ preHom B =
          preHom A ≫ (phiTruncFunctor hq (m₂ + m₁) n).map
            ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).map u0))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro A B; simp
    · intro A B u₁ u₂ h₁ h₂
      simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
        MonoidalPreadditive.add_whiskerRight, h₁, h₂]
    · intro A B c u₁ h₁
      simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
        MonoidalLinear.smul_whiskerRight, h₁]
    · intro k
      simp only [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · intro A B C u₁ u₂ h₁ h₂
      rw [Functor.map_comp, comp_whiskerRight_assoc, h₂, ← Category.assoc, h₁, Category.assoc,
        Functor.map_comp, Functor.map_comp]
    · intro i r k
      by_cases hk : IsNBounded n k
      · by_cases hk' : IsNBounded n (k + r • simpleRoot i)
        · have hkL : IsNBounded n (glPrepend k (natToGlWeight l)) := isNBounded_glPrepend hk hlnb
          have hk'L : IsNBounded n (glPrepend (k + r • simpleRoot i) (natToGlWeight l)) :=
            isNBounded_glPrepend hk' hlnb
          have hmap : (phiTruncFunctor hq (m₂ + m₁) n).map
              ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).map (dotTruncE i r k)) =
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncE ⟨i.1, by omega⟩ r (glPrepend k (natToGlWeight l))) ≫
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
                  (glPrepend_add_left k (natToGlWeight l) i r).symm)) := by
            rw [dotTruncWhiskerRight_map_eDiv]; exact Functor.map_comp _ _ _
          rw [hmap, hpre_pos hk, hpre_pos hk']
          have hE1 := phiTruncFunctor_map_dotTruncE hq i r k hk hk'
          have hE2 := phiTruncFunctor_map_dotTruncE hq ⟨i.1, by omega⟩ r
            (glPrepend k (natToGlWeight l)) hkL
            (by rw [← glPrepend_add_left]; exact hk'L)
          have hE1' : (phiTruncFunctor hq m₁ n).map (dotTruncE i r k) =
              (eqToIso (phiTruncFunctor_obj_eq hq hk)).hom ≫
                repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_add_nsmul_simpleRoot hk hk'))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq hk')).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hk)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_add_nsmul_simpleRoot hk hk'))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq hk')).inv) hE1
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          have hE2' : (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncE ⟨i.1, by omega⟩ r (glPrepend k (natToGlWeight l))) =
              (eqToIso (phiTruncFunctor_obj_eq hq hkL)).hom ≫
                repTensorLadderFDiv hq' n
                  (fun j ↦ (glPrepend k (natToGlWeight l) j).toNat) ⟨i.1, by omega⟩ r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_add_nsmul_simpleRoot hkL
                    (by rw [← glPrepend_add_left]; exact hk'L)))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq
                  (by rw [← glPrepend_add_left]; exact hk'L))).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hkL)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_add_nsmul_simpleRoot hkL
                  (by rw [← glPrepend_add_left]; exact hk'L)))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq
                (by rw [← glPrepend_add_left]; exact hk'L))).inv) hE2
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          rw [hE1', hE2', eqToHom_map]
          dsimp only [dotTruncWhiskerRight, dotShiftFunctor, dotWhiskerRightSpec, dotTruncWeight]
          simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
          have hinv : ((eqToIso (phiTruncFunctor_obj_eq hq hk')).inv ▷ fundTensorObj hq' n l) ≫
              ((eqToIso (phiTruncFunctor_obj_eq hq hk')).hom ▷ fundTensorObj hq' n l) = 𝟙 _ := by
            rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          rw [← Category.assoc ((eqToIso (phiTruncFunctor_obj_eq hq hk')).inv ▷ _),
            hinv, Category.id_comp]
          have hpre_nat := repTensorLadderFDiv_prepend_left hq' n (fun j ↦ (k j).toNat) l i r
          have hnat_toNat : ∀ {a b : Fin m₁ → ℕ} (hab : a = b),
              ((eqToIso (congrArg (fundTensorObj hq' n) hab)).inv ▷ fundTensorObj hq' n l) ≫
                (fundTensorPrependIso hq' n a l).inv =
              (fundTensorPrependIso hq' n b l).inv ≫
                (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (finPrepend · l) hab))).inv := by
            intro a b hab; subst hab; simp
          rw [← Category.assoc ((eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hk hk'))).inv ▷ _),
            hnat_toNat (toNat_add_nsmul_simpleRoot hk hk'), Category.assoc,
            ← Category.assoc (repTensorLadderFDiv hq' n _ i r ▷ _), hpre_nat]
          have hconj : ∀ {v₁ v₂ : Fin (m₂ + m₁) → ℕ} (hv : v₁ = v₂),
              (eqToIso (congrArg (fundTensorObj hq' n) hv)).hom ≫
                repTensorLadderFDiv hq' n v₂ ⟨i.1, by omega⟩ r =
              repTensorLadderFDiv hq' n v₁ ⟨i.1, by omega⟩ r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (congrArg (fun v ↦ natWeightAddR v ⟨i.1, by omega⟩ r) hv))).hom := by
            intro v₁ v₂ hv; subst hv; simp
          simp only [Category.assoc]
          rw [← Category.assoc (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_glPrepend_right k l))).hom
            (repTensorLadderFDiv hq' n _ _ _), hconj (toNat_glPrepend_right k l)]
          simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
        · rw [hpre_neg hk', Limits.comp_zero]
          have hcod : (phiTruncFunctor hq (m₂ + m₁) n).obj
              ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).obj
                (dotTruncObj m₁ n (k + r • simpleRoot i))) = repZeroObj (u : K) n :=
            phiObj_of_not_isNBounded hq'
              ((dotWhiskerRightSpec n (natToGlWeight l)).embed_not_nBounded _ hk')
          have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
              (hB : B = repZeroObj (u : K) n) (u0 : A ⟶ B), u0 = 0 := by
            intro A B hB u0; subst hB; exact repZeroObj_hom_eq_zero_right u0
          exact (hzero hcod _).symm
      · rw [hpre_neg hk, Limits.zero_comp]
        have hdom : (phiTruncFunctor hq m₁ n).obj (dotTruncObj m₁ n k) = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hk
        have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
            (hA : A = repZeroObj (u : K) n) (u0 : A ⊗ fundTensorObj hq' n l ⟶ B), u0 = 0 := by
          intro A B hA u0; subst hA; exact repZeroObj_tensor_dom_left_zero u0
        exact hzero hdom _
    · intro i s k
      by_cases hk : IsNBounded n k
      · by_cases hk' : IsNBounded n (k - s • simpleRoot i)
        · have hkL : IsNBounded n (glPrepend k (natToGlWeight l)) := isNBounded_glPrepend hk hlnb
          have hk'L : IsNBounded n (glPrepend (k - s • simpleRoot i) (natToGlWeight l)) :=
            isNBounded_glPrepend hk' hlnb
          have hmap : (phiTruncFunctor hq (m₂ + m₁) n).map
              ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).map (dotTruncF i s k)) =
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncF ⟨i.1, by omega⟩ s (glPrepend k (natToGlWeight l))) ≫
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
                  (glPrepend_sub_left k (natToGlWeight l) i s).symm)) := by
            rw [dotTruncWhiskerRight_map_fDiv]; exact Functor.map_comp _ _ _
          rw [hmap, hpre_pos hk, hpre_pos hk']
          have hF1 := phiTruncFunctor_map_dotTruncF hq i s k hk hk'
          have hF2 := phiTruncFunctor_map_dotTruncF hq ⟨i.1, by omega⟩ s
            (glPrepend k (natToGlWeight l)) hkL
            (by rw [← glPrepend_sub_left]; exact hk'L)
          have hF1' : (phiTruncFunctor hq m₁ n).map (dotTruncF i s k) =
              (eqToIso (phiTruncFunctor_obj_eq hq hk)).hom ≫
                repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_sub_nsmul_simpleRoot hk hk'))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq hk')).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hk)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_sub_nsmul_simpleRoot hk hk'))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq hk')).inv) hF1
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          have hF2' : (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncF ⟨i.1, by omega⟩ s (glPrepend k (natToGlWeight l))) =
              (eqToIso (phiTruncFunctor_obj_eq hq hkL)).hom ≫
                repTensorLadderEDiv hq' n
                  (fun j ↦ (glPrepend k (natToGlWeight l) j).toNat) ⟨i.1, by omega⟩ s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_sub_nsmul_simpleRoot hkL
                    (by rw [← glPrepend_sub_left]; exact hk'L)))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq
                  (by rw [← glPrepend_sub_left]; exact hk'L))).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hkL)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_sub_nsmul_simpleRoot hkL
                  (by rw [← glPrepend_sub_left]; exact hk'L)))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq
                (by rw [← glPrepend_sub_left]; exact hk'L))).inv) hF2
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          rw [hF1', hF2', eqToHom_map]
          dsimp only [dotTruncWhiskerRight, dotShiftFunctor, dotWhiskerRightSpec, dotTruncWeight]
          simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
          have hinv : ((eqToIso (phiTruncFunctor_obj_eq hq hk')).inv ▷ fundTensorObj hq' n l) ≫
              ((eqToIso (phiTruncFunctor_obj_eq hq hk')).hom ▷ fundTensorObj hq' n l) = 𝟙 _ := by
            rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          rw [← Category.assoc ((eqToIso (phiTruncFunctor_obj_eq hq hk')).inv ▷ _),
            hinv, Category.id_comp]
          have hpre_nat := repTensorLadderEDiv_prepend_left hq' n (fun j ↦ (k j).toNat) l i s
          have hnat_toNat : ∀ {a b : Fin m₁ → ℕ} (hab : a = b),
              ((eqToIso (congrArg (fundTensorObj hq' n) hab)).inv ▷ fundTensorObj hq' n l) ≫
                (fundTensorPrependIso hq' n a l).inv =
              (fundTensorPrependIso hq' n b l).inv ≫
                (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (finPrepend · l) hab))).inv := by
            intro a b hab; subst hab; simp
          rw [← Category.assoc ((eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hk hk'))).inv ▷ _),
            hnat_toNat (toNat_sub_nsmul_simpleRoot hk hk'), Category.assoc,
            ← Category.assoc (repTensorLadderEDiv hq' n _ i s ▷ _), hpre_nat]
          have hconj : ∀ {v₁ v₂ : Fin (m₂ + m₁) → ℕ} (hv : v₁ = v₂),
              (eqToIso (congrArg (fundTensorObj hq' n) hv)).hom ≫
                repTensorLadderEDiv hq' n v₂ ⟨i.1, by omega⟩ s =
              repTensorLadderEDiv hq' n v₁ ⟨i.1, by omega⟩ s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (congrArg (fun v ↦ natWeightSubR v ⟨i.1, by omega⟩ s) hv))).hom := by
            intro v₁ v₂ hv; subst hv; simp
          simp only [Category.assoc]
          rw [← Category.assoc (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_glPrepend_right k l))).hom
            (repTensorLadderEDiv hq' n _ _ _), hconj (toNat_glPrepend_right k l)]
          simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
        · rw [hpre_neg hk', Limits.comp_zero]
          have hcod : (phiTruncFunctor hq (m₂ + m₁) n).obj
              ((dotTruncWhiskerRight (u : K) n (natToGlWeight l)).obj
                (dotTruncObj m₁ n (k - s • simpleRoot i))) = repZeroObj (u : K) n :=
            phiObj_of_not_isNBounded hq'
              ((dotWhiskerRightSpec n (natToGlWeight l)).embed_not_nBounded _ hk')
          have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
              (hB : B = repZeroObj (u : K) n) (u0 : A ⟶ B), u0 = 0 := by
            intro A B hB u0; subst hB; exact repZeroObj_hom_eq_zero_right u0
          exact (hzero hcod _).symm
      · rw [hpre_neg hk, Limits.zero_comp]
        have hdom : (phiTruncFunctor hq m₁ n).obj (dotTruncObj m₁ n k) = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hk
        have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
            (hA : A = repZeroObj (u : K) n) (u0 : A ⊗ fundTensorObj hq' n l ⟶ B), u0 = 0 := by
          intro A B hA u0; subst hA; exact repZeroObj_tensor_dom_left_zero u0
        exact hzero hdom _
  have hspec := hind f
  rw [hpre_pos hw₁, hpre_pos hw₂] at hspec
  have hres := congrArg (fun g ↦
    ((eqToIso (phiTruncFunctor_obj_eq hq hw₁)).inv ▷ fundTensorObj hq' n l) ≫ g ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hw₂ hlnb))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w₂ l).symm)).hom) hspec
  dsimp only [dotTruncWhiskerRight, dotShiftFunctor, dotWhiskerRightSpec, dotTruncWeight] at hres
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at hres
  have hcancel : (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w₂ l))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_right w₂ l).symm)).hom = 𝟙 _ := by
    simp [eqToIso.hom, eqToHom_trans]
  rw [hcancel, Category.comp_id] at hres
  rw [dotTruncWRMap_eq]
  exact hres

/-- Left-whiskering compatibility of `phiTruncFunctor` with `fundTensorPrependIso`. -/
theorem phiTruncFunctor_map_dotTruncWL {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m₁ m₂ n : ℕ} (k : Fin m₁ → ℕ) (hk : ∀ j, k j ≤ n)
    {w₁ w₂ : GlWeight m₂} (hw₁ : IsNBounded n w₁) (hw₂ : IsNBounded n w₂)
    (g : dotTruncObj (K := K) (q := (u : K)) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorObj hq' n k ◁ ((eqToIso (phiTruncFunctor_obj_eq hq hw₁)).inv ≫
        (phiTruncFunctor hq m₂ n).map g ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hw₂)).hom)) ≫
      (fundTensorPrependIso hq' n k (fun j ↦ (w₂ j).toNat)).inv =
    (fundTensorPrependIso hq' n k (fun j ↦ (w₁ j).toNat)).inv ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w₁))).hom ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend
        (isNBounded_natToGlWeight hk) hw₁))).inv ≫
      (phiTruncFunctor hq (m₂ + m₁) n).map (dotTruncWLMap (natToGlWeight k) g) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend
        (isNBounded_natToGlWeight hk) hw₂))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w₂).symm)).hom := by
  let hq' := hq.sub_inv_ne_zero
  let hknb := isNBounded_natToGlWeight hk
  let preHom : ∀ (X : DotUqGlTrunc K (u : K) m₂ n),
      fundTensorObj hq' n k ⊗ (phiTruncFunctor hq m₂ n).obj X ⟶
        (phiTruncFunctor hq (m₂ + m₁) n).obj
          ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).obj X) := fun X ↦
    if hw : IsNBounded n (dotTruncWeight X) then
      have hw' : IsNBounded n (glPrepend (natToGlWeight k) (dotTruncWeight X)) :=
        isNBounded_glPrepend hknb hw
      (fundTensorObj hq' n k ◁ (eqToIso (phiObj_of_isNBounded hq' hw)).hom) ≫
        (fundTensorPrependIso hq' n k (fun j ↦ (dotTruncWeight X j).toNat)).inv ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k _))).hom ≫
        (eqToIso (phiObj_of_isNBounded hq' hw')).inv
    else 0
  have hpre_pos : ∀ {w : GlWeight m₂} (hw : IsNBounded n w),
      preHom (dotTruncObj m₂ n w) =
        (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hw)).hom) ≫
          (fundTensorPrependIso hq' n k (fun j ↦ (w j).toNat)).inv ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w))).hom ≫
          (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hknb hw))).inv := by
    intro w hw
    change (if h : IsNBounded n w then _ else 0) = _
    rw [dite_pos_m hw]; rfl
  have hpre_neg : ∀ {w : GlWeight m₂} (hw : ¬ IsNBounded n w),
      preHom (dotTruncObj m₂ n w) = 0 := by
    intro w hw
    change (if h : IsNBounded n w then _ else 0) = 0
    rw [dite_neg_m hw]
  have hind : ∀ {X Y : DotUqGlTrunc K (u : K) m₂ n} (u0 : X ⟶ Y),
      (fundTensorObj hq' n k ◁ (phiTruncFunctor hq m₂ n).map u0) ≫ preHom Y =
        preHom X ≫ (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).map u0) := by
    intro X Y u0
    refine dotTrunc_hom_ind
      (fun {A B} u1 ↦
        (fundTensorObj hq' n k ◁ (phiTruncFunctor hq m₂ n).map u1) ≫ preHom B =
          preHom A ≫ (phiTruncFunctor hq (m₂ + m₁) n).map
            ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).map u1))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ u0
    · intro A B; simp
    · intro A B u₁ u₂ h₁ h₂
      simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
        MonoidalPreadditive.whiskerLeft_add, h₁, h₂]
    · intro A B c u₁ h₁
      simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
        MonoidalLinear.whiskerLeft_smul, h₁]
    · intro l
      simp only [CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
    · intro A B C u₁ u₂ h₁ h₂
      rw [Functor.map_comp, whiskerLeft_comp_assoc, h₂, ← Category.assoc, h₁, Category.assoc,
        Functor.map_comp, Functor.map_comp]
    · intro i r l
      by_cases hl : IsNBounded n l
      · by_cases hl' : IsNBounded n (l + r • simpleRoot i)
        · have hlK : IsNBounded n (glPrepend (natToGlWeight k) l) := isNBounded_glPrepend hknb hl
          have hl'K : IsNBounded n (glPrepend (natToGlWeight k) (l + r • simpleRoot i)) :=
            isNBounded_glPrepend hknb hl'
          have hmap : (phiTruncFunctor hq (m₂ + m₁) n).map
              ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).map (dotTruncE i r l)) =
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncE ⟨m₁ + i.1, by omega⟩ r (glPrepend (natToGlWeight k) l)) ≫
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
                  (glPrepend_add_right (natToGlWeight k) l i r).symm)) := by
            rw [dotTruncWhiskerLeft_map_eDiv]; exact Functor.map_comp _ _ _
          rw [hmap, hpre_pos hl, hpre_pos hl']
          have hE1 := phiTruncFunctor_map_dotTruncE hq i r l hl hl'
          have hE2 := phiTruncFunctor_map_dotTruncE hq ⟨m₁ + i.1, by omega⟩ r
            (glPrepend (natToGlWeight k) l) hlK
            (by rw [← glPrepend_add_right]; exact hl'K)
          have hE1' : (phiTruncFunctor hq m₂ n).map (dotTruncE i r l) =
              (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
                repTensorLadderFDiv hq' n (fun j ↦ (l j).toNat) i r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_add_nsmul_simpleRoot hl hl'))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_add_nsmul_simpleRoot hl hl'))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv) hE1
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          have hE2' : (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncE ⟨m₁ + i.1, by omega⟩ r (glPrepend (natToGlWeight k) l)) =
              (eqToIso (phiTruncFunctor_obj_eq hq hlK)).hom ≫
                repTensorLadderFDiv hq' n
                  (fun j ↦ (glPrepend (natToGlWeight k) l j).toNat) ⟨m₁ + i.1, by omega⟩ r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_add_nsmul_simpleRoot hlK
                    (by rw [← glPrepend_add_right]; exact hl'K)))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq
                  (by rw [← glPrepend_add_right]; exact hl'K))).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hlK)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_add_nsmul_simpleRoot hlK
                  (by rw [← glPrepend_add_right]; exact hl'K)))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq
                (by rw [← glPrepend_add_right]; exact hl'K))).inv) hE2
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          rw [hE1', hE2', eqToHom_map]
          dsimp only [dotTruncWhiskerLeft, dotShiftFunctor, dotWhiskerLeftSpec, dotTruncWeight]
          simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
          have hinv : (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv) ≫
              (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).hom) = 𝟙 _ := by
            rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
          rw [← Category.assoc (_ ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv),
            hinv, Category.id_comp]
          have hpre_nat := repTensorLadderFDiv_prepend_right hq' n k (fun j ↦ (l j).toNat) i r
          have hnat_toNat : ∀ {a b : Fin m₂ → ℕ} (hab : a = b),
              (fundTensorObj hq' n k ◁ (eqToIso (congrArg (fundTensorObj hq' n) hab)).inv) ≫
                (fundTensorPrependIso hq' n k a).inv =
              (fundTensorPrependIso hq' n k b).inv ≫
                (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (finPrepend k) hab))).inv := by
            intro a b hab; subst hab; simp
          rw [← Category.assoc (_ ◁ (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hl hl'))).inv),
            hnat_toNat (toNat_add_nsmul_simpleRoot hl hl'), Category.assoc,
            ← Category.assoc (_ ◁ repTensorLadderFDiv hq' n _ i r), hpre_nat]
          have hconj : ∀ {v₁ v₂ : Fin (m₂ + m₁) → ℕ} (hv : v₁ = v₂),
              (eqToIso (congrArg (fundTensorObj hq' n) hv)).hom ≫
                repTensorLadderFDiv hq' n v₂ ⟨m₁ + i.1, by omega⟩ r =
              repTensorLadderFDiv hq' n v₁ ⟨m₁ + i.1, by omega⟩ r ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (congrArg (fun v ↦ natWeightAddR v ⟨m₁ + i.1, by omega⟩ r) hv))).hom := by
            intro v₁ v₂ hv; subst hv; simp
          simp only [Category.assoc]
          rw [← Category.assoc (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_glPrepend_left k l))).hom
            (repTensorLadderFDiv hq' n _ _ _), hconj (toNat_glPrepend_left k l)]
          simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
        · rw [hpre_neg hl', Limits.comp_zero]
          have hcod : (phiTruncFunctor hq (m₂ + m₁) n).obj
              ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).obj
                (dotTruncObj m₂ n (l + r • simpleRoot i))) = repZeroObj (u : K) n :=
            phiObj_of_not_isNBounded hq'
              ((dotWhiskerLeftSpec n (natToGlWeight k)).embed_not_nBounded _ hl')
          have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
              (hB : B = repZeroObj (u : K) n) (u1 : A ⟶ B), u1 = 0 := by
            intro A B hB u1; subst hB; exact repZeroObj_hom_eq_zero_right u1
          exact (hzero hcod _).symm
      · rw [hpre_neg hl, Limits.zero_comp]
        have hdom : (phiTruncFunctor hq m₂ n).obj (dotTruncObj m₂ n l) = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hl
        have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
            (hA : A = repZeroObj (u : K) n) (u1 : fundTensorObj hq' n k ⊗ A ⟶ B), u1 = 0 := by
          intro A B hA u1; subst hA; exact repZeroObj_tensor_dom_right_zero u1
        exact hzero hdom _
    · intro i s l
      by_cases hl : IsNBounded n l
      · by_cases hl' : IsNBounded n (l - s • simpleRoot i)
        · have hlK : IsNBounded n (glPrepend (natToGlWeight k) l) := isNBounded_glPrepend hknb hl
          have hl'K : IsNBounded n (glPrepend (natToGlWeight k) (l - s • simpleRoot i)) :=
            isNBounded_glPrepend hknb hl'
          have hmap : (phiTruncFunctor hq (m₂ + m₁) n).map
              ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).map (dotTruncF i s l)) =
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncF ⟨m₁ + i.1, by omega⟩ s (glPrepend (natToGlWeight k) l)) ≫
              (phiTruncFunctor hq (m₂ + m₁) n).map
                (eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
                  (glPrepend_sub_right (natToGlWeight k) l i s).symm)) := by
            rw [dotTruncWhiskerLeft_map_fDiv]; exact Functor.map_comp _ _ _
          rw [hmap, hpre_pos hl, hpre_pos hl']
          have hF1 := phiTruncFunctor_map_dotTruncF hq i s l hl hl'
          have hF2 := phiTruncFunctor_map_dotTruncF hq ⟨m₁ + i.1, by omega⟩ s
            (glPrepend (natToGlWeight k) l) hlK
            (by rw [← glPrepend_sub_right]; exact hl'K)
          have hF1' : (phiTruncFunctor hq m₂ n).map (dotTruncF i s l) =
              (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
                repTensorLadderEDiv hq' n (fun j ↦ (l j).toNat) i s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_sub_nsmul_simpleRoot hl hl'))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_sub_nsmul_simpleRoot hl hl'))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv) hF1
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          have hF2' : (phiTruncFunctor hq (m₂ + m₁) n).map
                (dotTruncF ⟨m₁ + i.1, by omega⟩ s (glPrepend (natToGlWeight k) l)) =
              (eqToIso (phiTruncFunctor_obj_eq hq hlK)).hom ≫
                repTensorLadderEDiv hq' n
                  (fun j ↦ (glPrepend (natToGlWeight k) l j).toNat) ⟨m₁ + i.1, by omega⟩ s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_sub_nsmul_simpleRoot hlK
                    (by rw [← glPrepend_sub_right]; exact hl'K)))).inv ≫
                (eqToIso (phiTruncFunctor_obj_eq hq
                  (by rw [← glPrepend_sub_right]; exact hl'K))).inv := by
            have := congrArg (fun x ↦ (eqToIso (phiTruncFunctor_obj_eq hq hlK)).hom ≫ x ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (toNat_sub_nsmul_simpleRoot hlK
                  (by rw [← glPrepend_sub_right]; exact hl'K)))).inv ≫
              (eqToIso (phiTruncFunctor_obj_eq hq
                (by rw [← glPrepend_sub_right]; exact hl'K))).inv) hF2
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
              Category.comp_id] using this
          rw [hF1', hF2', eqToHom_map]
          dsimp only [dotTruncWhiskerLeft, dotShiftFunctor, dotWhiskerLeftSpec, dotTruncWeight]
          simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
          have hinv : (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv) ≫
              (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).hom) = 𝟙 _ := by
            rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
          rw [← Category.assoc (_ ◁ (eqToIso (phiTruncFunctor_obj_eq hq hl')).inv),
            hinv, Category.id_comp]
          have hpre_nat := repTensorLadderEDiv_prepend_right hq' n k (fun j ↦ (l j).toNat) i s
          have hnat_toNat : ∀ {a b : Fin m₂ → ℕ} (hab : a = b),
              (fundTensorObj hq' n k ◁ (eqToIso (congrArg (fundTensorObj hq' n) hab)).inv) ≫
                (fundTensorPrependIso hq' n k a).inv =
              (fundTensorPrependIso hq' n k b).inv ≫
                (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (finPrepend k) hab))).inv := by
            intro a b hab; subst hab; simp
          rw [← Category.assoc (_ ◁ (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hl hl'))).inv),
            hnat_toNat (toNat_sub_nsmul_simpleRoot hl hl'), Category.assoc,
            ← Category.assoc (_ ◁ repTensorLadderEDiv hq' n _ i s), hpre_nat]
          have hconj : ∀ {v₁ v₂ : Fin (m₂ + m₁) → ℕ} (hv : v₁ = v₂),
              (eqToIso (congrArg (fundTensorObj hq' n) hv)).hom ≫
                repTensorLadderEDiv hq' n v₂ ⟨m₁ + i.1, by omega⟩ s =
              repTensorLadderEDiv hq' n v₁ ⟨m₁ + i.1, by omega⟩ s ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (congrArg (fun v ↦ natWeightSubR v ⟨m₁ + i.1, by omega⟩ s) hv))).hom := by
            intro v₁ v₂ hv; subst hv; simp
          simp only [Category.assoc]
          rw [← Category.assoc (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_glPrepend_left k l))).hom
            (repTensorLadderEDiv hq' n _ _ _), hconj (toNat_glPrepend_left k l)]
          simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
        · rw [hpre_neg hl', Limits.comp_zero]
          have hcod : (phiTruncFunctor hq (m₂ + m₁) n).obj
              ((dotTruncWhiskerLeft (u : K) n (natToGlWeight k)).obj
                (dotTruncObj m₂ n (l - s • simpleRoot i))) = repZeroObj (u : K) n :=
            phiObj_of_not_isNBounded hq'
              ((dotWhiskerLeftSpec n (natToGlWeight k)).embed_not_nBounded _ hl')
          have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
              (hB : B = repZeroObj (u : K) n) (u1 : A ⟶ B), u1 = 0 := by
            intro A B hB u1; subst hB; exact repZeroObj_hom_eq_zero_right u1
          exact (hzero hcod _).symm
      · rw [hpre_neg hl, Limits.zero_comp]
        have hdom : (phiTruncFunctor hq m₂ n).obj (dotTruncObj m₂ n l) = repZeroObj (u : K) n :=
          phiObj_of_not_isNBounded hq' hl
        have hzero : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)}
            (hA : A = repZeroObj (u : K) n) (u1 : fundTensorObj hq' n k ⊗ A ⟶ B), u1 = 0 := by
          intro A B hA u1; subst hA; exact repZeroObj_tensor_dom_right_zero u1
        exact hzero hdom _
  have hspec := hind g
  rw [hpre_pos hw₁, hpre_pos hw₂] at hspec
  have hres := congrArg (fun u1 ↦
    (fundTensorObj hq' n k ◁ (eqToIso (phiTruncFunctor_obj_eq hq hw₁)).inv) ≫ u1 ≫
      (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_glPrepend hknb hw₂))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w₂).symm)).hom)
    hspec
  dsimp only [dotTruncWhiskerLeft, dotShiftFunctor, dotWhiskerLeftSpec, dotTruncWeight] at hres
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp] at hres
  have hcancel : (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w₂))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_glPrepend_left k w₂).symm)).hom = 𝟙 _ := by
    simp [eqToIso.hom, eqToHom_trans]
  rw [hcancel, Category.comp_id] at hres
  rw [dotTruncWLMap_eq]
  exact hres

end PhiTruncWhisker

end Papers.arxiv_1210_6437

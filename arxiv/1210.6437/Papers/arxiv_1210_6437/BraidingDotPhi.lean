/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 6.1.2 (`le:braid`): Braid Group Relations in $\dot{U}^n(\mathfrak{gl}_m)$

Proves the three-strand Yang–Baxter equation for `fundBraid`, the braid and distant-commutation
relations for `repTensorBraidAdj`, and pulls them back via `phiTruncFunctor_faithful` and
`phiTruncFunctor_map_bijective_of_weightSum_eq` to prove **Lemma 6.1.2 (`le:braid`)**:
`isIso_braidGenT`, `braidGenT_braid_rel`, and `braidGenT_comm`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotPhiBraidRel

variable {K : Type u} [Field K]

/-! ### 4. Lemma 6.1.2 (`le:braid`): Invertibility, Braid Relation, and Distant Commutation -/

private theorem swapNatWeight_eq_left {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (hx : x.1 = i.1) : swapNatWeight k i x = k ⟨i.1 + 1, by omega⟩ := by
  simp [swapNatWeight_apply, hx]

private theorem swapNatWeight_eq_right {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (hx : x.1 = i.1 + 1) : swapNatWeight k i x = k ⟨i.1, by omega⟩ := by
  simp [swapNatWeight_apply, hx]

private theorem swapNatWeight_eq_other {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (h0 : x.1 ≠ i.1) (h1 : x.1 ≠ i.1 + 1) : swapNatWeight k i x = k x := by
  simp [swapNatWeight_apply, h0, h1]

private theorem swapWeight_eq_left {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {x : Fin m}
    (hx : x.1 = i.1) : swapWeight i k x = k ⟨i.1 + 1, by omega⟩ := by
  simp [swapWeight, hx]

private theorem swapWeight_eq_right {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {x : Fin m}
    (hx : x.1 = i.1 + 1) : swapWeight i k x = k ⟨i.1, by omega⟩ := by
  simp [swapWeight, hx]

private theorem swapWeight_eq_other {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {x : Fin m}
    (h0 : x.1 ≠ i.1) (h1 : x.1 ≠ i.1 + 1) : swapWeight i k x = k x := by
  simp [swapWeight, h0, h1]

theorem swapNatWeight_braid {m : ℕ} (k : Fin m → ℕ) {i j : Fin (m - 1)}
    (hij : i.1 + 1 = j.1) :
    swapNatWeight (swapNatWeight (swapNatWeight k j) i) j =
      swapNatWeight (swapNatWeight (swapNatWeight k i) j) i := by
  ext x
  by_cases h0 : x.1 = i.1
  · rw [swapNatWeight_eq_other _ j (by omega) (by omega),
      swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_left _ j (by dsimp only; omega),
      swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_left _ j (by dsimp only; omega),
      swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
  · by_cases h1 : x.1 = i.1 + 1
    · rw [swapNatWeight_eq_left _ j (by omega),
        swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_right _ j rfl,
        swapNatWeight_eq_right _ i h1,
        swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_left _ i rfl]
      exact congrArg k (Fin.ext (by dsimp only; omega))
    · by_cases h2 : x.1 = i.1 + 2
      · rw [swapNatWeight_eq_right _ j (by omega),
          swapNatWeight_eq_right _ i (by dsimp only; omega),
          swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
          swapNatWeight_eq_other _ i h0 h1,
          swapNatWeight_eq_right _ j (by omega),
          swapNatWeight_eq_right _ i (by dsimp only; omega)]
      · rw [swapNatWeight_eq_other _ j (by omega) (by omega),
          swapNatWeight_eq_other _ i h0 h1,
          swapNatWeight_eq_other _ j (by omega) (by omega),
          swapNatWeight_eq_other _ i h0 h1,
          swapNatWeight_eq_other _ j (by omega) (by omega),
          swapNatWeight_eq_other _ i h0 h1]

theorem swapNatWeight_comm {m : ℕ} (k : Fin m → ℕ) {i j : Fin (m - 1)}
    (hij : i.1 + 2 ≤ j.1) :
    swapNatWeight (swapNatWeight k j) i = swapNatWeight (swapNatWeight k i) j := by
  ext x
  by_cases h0 : x.1 = i.1
  · rw [swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
      swapNatWeight_eq_other _ j (by omega) (by omega),
      swapNatWeight_eq_left _ i h0]
  · by_cases h1 : x.1 = i.1 + 1
    · rw [swapNatWeight_eq_right _ i h1,
        swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_other _ j (by omega) (by omega),
        swapNatWeight_eq_right _ i h1]
    · by_cases h2 : x.1 = j.1
      · rw [swapNatWeight_eq_other _ i h0 h1,
          swapNatWeight_eq_left _ j h2,
          swapNatWeight_eq_left _ j h2,
          swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
      · by_cases h3 : x.1 = j.1 + 1
        · rw [swapNatWeight_eq_other _ i h0 h1,
            swapNatWeight_eq_right _ j h3,
            swapNatWeight_eq_right _ j h3,
            swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
        · rw [swapNatWeight_eq_other _ i h0 h1, swapNatWeight_eq_other _ j h2 h3,
            swapNatWeight_eq_other _ j h2 h3, swapNatWeight_eq_other _ i h0 h1]

theorem swapWeight_braid {m : ℕ} (k : GlWeight m) {i j : Fin (m - 1)}
    (hij : i.1 + 1 = j.1) :
    swapWeight j (swapWeight i (swapWeight j k)) =
      swapWeight i (swapWeight j (swapWeight i k)) := by
  ext x
  by_cases h0 : x.1 = i.1
  · rw [swapWeight_eq_other j _ (by omega) (by omega),
      swapWeight_eq_left i _ h0,
      swapWeight_eq_left j _ (by dsimp only; omega),
      swapWeight_eq_left i _ h0,
      swapWeight_eq_left j _ (by dsimp only; omega),
      swapWeight_eq_other i _ (by dsimp only; omega) (by dsimp only; omega)]
  · by_cases h1 : x.1 = i.1 + 1
    · rw [swapWeight_eq_left j _ (by omega),
        swapWeight_eq_other i _ (by dsimp only; omega) (by dsimp only; omega),
        swapWeight_eq_right j _ rfl,
        swapWeight_eq_right i _ h1,
        swapWeight_eq_other j _ (by dsimp only; omega) (by dsimp only; omega),
        swapWeight_eq_left i _ rfl]
      exact congrArg k (Fin.ext (by dsimp only; omega))
    · by_cases h2 : x.1 = i.1 + 2
      · rw [swapWeight_eq_right j _ (by omega),
          swapWeight_eq_right i _ (by dsimp only; omega),
          swapWeight_eq_other j _ (by dsimp only; omega) (by dsimp only; omega),
          swapWeight_eq_other i _ h0 h1,
          swapWeight_eq_right j _ (by omega),
          swapWeight_eq_right i _ (by dsimp only; omega)]
      · rw [swapWeight_eq_other j _ (by omega) (by omega),
          swapWeight_eq_other i _ h0 h1,
          swapWeight_eq_other j _ (by omega) (by omega),
          swapWeight_eq_other i _ h0 h1,
          swapWeight_eq_other j _ (by omega) (by omega),
          swapWeight_eq_other i _ h0 h1]

theorem swapWeight_comm {m : ℕ} (k : GlWeight m) {i j : Fin (m - 1)}
    (hij : i.1 + 2 ≤ j.1) :
    swapWeight i (swapWeight j k) = swapWeight j (swapWeight i k) := by
  ext x
  by_cases h0 : x.1 = i.1
  · rw [swapWeight_eq_left i _ h0,
      swapWeight_eq_other j _ (by dsimp only; omega) (by dsimp only; omega),
      swapWeight_eq_other j _ (by omega) (by omega),
      swapWeight_eq_left i _ h0]
  · by_cases h1 : x.1 = i.1 + 1
    · rw [swapWeight_eq_right i _ h1,
        swapWeight_eq_other j _ (by dsimp only; omega) (by dsimp only; omega),
        swapWeight_eq_other j _ (by omega) (by omega),
        swapWeight_eq_right i _ h1]
    · by_cases h2 : x.1 = j.1
      · rw [swapWeight_eq_other i _ h0 h1,
          swapWeight_eq_left j _ h2,
          swapWeight_eq_left j _ h2,
          swapWeight_eq_other i _ (by dsimp only; omega) (by dsimp only; omega)]
      · by_cases h3 : x.1 = j.1 + 1
        · rw [swapWeight_eq_other i _ h0 h1,
            swapWeight_eq_right j _ h3,
            swapWeight_eq_right j _ h3,
            swapWeight_eq_other i _ (by dsimp only; omega) (by dsimp only; omega)]
        · rw [swapWeight_eq_other i _ h0 h1, swapWeight_eq_other j _ h2 h3,
            swapWeight_eq_other j _ h2 h3, swapWeight_eq_other i _ h0 h1]

private theorem monoidal_two_by_one_braid {C : Type*} [Category* C] [MonoidalCategory C]
    (A B C' : C) (bBC : B ⊗ C' ⟶ C' ⊗ B) (bAC : A ⊗ C' ⟶ C' ⊗ A) :
    ((A ◁ (ρ_ B).inv) ⊗ₘ (ρ_ C').inv) ≫
      ((α_ A (B ⊗ 𝟙_ C) (C' ⊗ 𝟙_ C)).hom ≫
        (A ◁ ((α_ B (𝟙_ C) (C' ⊗ 𝟙_ C)).hom ≫
          (B ◁ ((λ_ (C' ⊗ 𝟙_ C)).hom ≫ (ρ_ (C' ⊗ 𝟙_ C)).inv)) ≫
          (α_ B (C' ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
          (((α_ B C' (𝟙_ C)).inv ≫ (bBC ▷ 𝟙_ C) ≫ (α_ C' B (𝟙_ C)).hom ≫
            (C' ◁ ((ρ_ B).hom ≫ (λ_ B).inv)) ≫ (α_ C' (𝟙_ C) B).inv) ▷ 𝟙_ C) ≫
          (α_ (C' ⊗ 𝟙_ C) B (𝟙_ C)).hom)) ≫
        (α_ A (C' ⊗ 𝟙_ C) (B ⊗ 𝟙_ C)).inv ≫
        (((α_ A C' (𝟙_ C)).inv ≫ (bAC ▷ 𝟙_ C) ≫ (α_ C' A (𝟙_ C)).hom ≫
          (C' ◁ ((ρ_ A).hom ≫ (λ_ A).inv)) ≫ (α_ C' (𝟙_ C) A).inv) ▷ (B ⊗ 𝟙_ C)) ≫
        (α_ (C' ⊗ 𝟙_ C) A (B ⊗ 𝟙_ C)).hom) ≫
      ((ρ_ C').hom ⊗ₘ (A ◁ (ρ_ B).hom)) =
    (α_ A B C').hom ≫ (A ◁ bBC) ≫ (α_ A C' B).inv ≫ (bAC ▷ B) ≫ (α_ C' A B).hom := by
  have h1 : ∀ (X Y : C) (b : X ⊗ Y ⟶ Y ⊗ X),
      (α_ X Y (𝟙_ C)).inv ≫ (b ▷ 𝟙_ C) ≫ (α_ Y X (𝟙_ C)).hom ≫
        (Y ◁ ((ρ_ X).hom ≫ (λ_ X).inv)) ≫ (α_ Y (𝟙_ C) X).inv =
      (X ◁ (ρ_ Y).hom) ≫ b ≫ ((ρ_ Y).inv ▷ X) := by
    intro X Y b
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have htri : (α_ Y X (𝟙_ C)).hom ≫ (Y ◁ (ρ_ X).hom) = (ρ_ (Y ⊗ X)).hom :=
      (rightUnitor_tensor_hom Y X).symm
    have htriL : (α_ X Y (𝟙_ C)).inv = (X ◁ (ρ_ Y).hom) ≫ (ρ_ (X ⊗ Y)).inv := by
      rw [Iso.eq_comp_inv, Iso.inv_comp_eq]; exact rightUnitor_tensor_hom X Y
    rw [← Category.assoc (α_ Y X _).hom, htri, htriL, Category.assoc,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
    congr 2
    rw [← cancel_mono ((α_ Y (𝟙_ C) X).hom ≫ Y ◁ (λ_ X).hom), Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, triangle, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight]
  rw [h1 B C' bBC, h1 A C' bAC]
  have hB :
      ((ρ_ B).inv ⊗ₘ (ρ_ C').inv) ≫
        ((α_ B (𝟙_ C) (C' ⊗ 𝟙_ C)).hom ≫
          (B ◁ ((λ_ (C' ⊗ 𝟙_ C)).hom ≫ (ρ_ (C' ⊗ 𝟙_ C)).inv)) ≫
          (α_ B (C' ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
          (((B ◁ (ρ_ C').hom) ≫ bBC ≫ ((ρ_ C').inv ▷ B)) ▷ 𝟙_ C) ≫
          (α_ (C' ⊗ 𝟙_ C) B (𝟙_ C)).hom) =
      bBC ≫ ((ρ_ C').inv ⊗ₘ (ρ_ B).inv) := by
    have ht1 : ∀ {Z : C} (g : B ⊗ (C' ⊗ 𝟙_ C) ⟶ Z),
        ((ρ_ B).inv ▷ (C' ⊗ 𝟙_ C)) ≫ (α_ B (𝟙_ C) (C' ⊗ 𝟙_ C)).hom ≫
          (B ◁ (λ_ (C' ⊗ 𝟙_ C)).hom) ≫ g = g := fun g ↦ by
      rw [← Category.assoc (α_ _ _ _).hom, triangle, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have ht2 : (B ◁ (ρ_ (C' ⊗ 𝟙_ C)).inv) ≫ (α_ B (C' ⊗ 𝟙_ C) (𝟙_ C)).inv =
        (ρ_ (B ⊗ (C' ⊗ 𝟙_ C))).inv := (rightUnitor_tensor_inv B (C' ⊗ 𝟙_ C)).symm
    have ht3 : (α_ (C' ⊗ 𝟙_ C) B (𝟙_ C)).hom =
        (ρ_ ((C' ⊗ 𝟙_ C) ⊗ B)).hom ≫ ((C' ⊗ 𝟙_ C) ◁ (ρ_ B).inv) := by
      rw [← cancel_mono ((C' ⊗ 𝟙_ C) ◁ (ρ_ B).hom), Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
      exact (rightUnitor_tensor_hom (C' ⊗ 𝟙_ C) B).symm
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Category.assoc (B ◁ (ρ_ _).inv), ht2, ht3,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
      tensorHom_def', Category.assoc, ht1]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, tensorHom_def]
  have hprefix :
      ((A ◁ (ρ_ B).inv) ⊗ₘ (ρ_ C').inv) ≫ (α_ A (B ⊗ 𝟙_ C) (C' ⊗ 𝟙_ C)).hom =
      (α_ A B C').hom ≫ (A ◁ ((ρ_ B).inv ⊗ₘ (ρ_ C').inv)) := by
    rw [tensorHom_def, Category.assoc, associator_naturality_right,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← tensorHom_def]
  simp only [Category.assoc]
  rw [← Category.assoc ((A ◁ (ρ_ B).inv) ⊗ₘ (ρ_ C').inv), hprefix, Category.assoc,
    ← Category.assoc (A ◁ ((ρ_ B).inv ⊗ₘ (ρ_ C').inv)),
    ← MonoidalCategory.whiskerLeft_comp, hB,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def',
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
    ← comp_whiskerRight_assoc, ← Category.assoc (A ◁ (ρ_ C').inv),
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    tensorHom_def', ← Category.assoc ((C' ⊗ 𝟙_ C) ◁ _),
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id]

/-- Three-strand Yang–Baxter equation for `fundBraid` on `fundObj a ⊗ (fundObj b ⊗ fundObj c)`
for all $0 \le a, b, c \le n$ (when $u$ is transcendental and $v^n = u$). -/
theorem fundBraid_yang_baxter [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K))
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) {a b c : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (_hc : c ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    ((α_ (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c)).inv ≫
        ((fundBraid hqg v n a b).hom ▷ fundObj hq' n c) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n a) (fundObj hq' n c)).hom) ≫
      (fundObj hq' n b ◁ (fundBraid hqg v n a c).hom) ≫
      ((α_ (fundObj hq' n b) (fundObj hq' n c) (fundObj hq' n a)).inv ≫
        ((fundBraid hqg v n b c).hom ▷ fundObj hq' n a) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n b) (fundObj hq' n a)).hom) =
    (fundObj hq' n a ◁ (fundBraid hqg v n b c).hom) ≫
      ((α_ (fundObj hq' n a) (fundObj hq' n c) (fundObj hq' n b)).inv ≫
        ((fundBraid hqg v n a c).hom ▷ fundObj hq' n b) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n a) (fundObj hq' n b)).hom) ≫
      (fundObj hq' n c ◁ (fundBraid hqg v n a b).hom) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  -- Naturality of `fundTensorBraid` on `![a, b]` against `![c]` with morphism `fundBraid a b`
  have hab : ∀ j : Fin 2, (![a, b] : Fin 2 → ℕ) j ≤ n := by
    intro j; fin_cases j <;> simpa
  have hba : ∀ j : Fin 2, (![b, a] : Fin 2 → ℕ) j ≤ n := by
    intro j; fin_cases j <;> simpa
  let ft2 (x y : ℕ) : fundTensorObj hq' n ![x, y] ≅ fundObj hq' n x ⊗ fundObj hq' n y :=
    Iso.refl (fundObj hq' n x) ⊗ᵢ ρ_ (fundObj hq' n y)
  let ft1 : fundTensorObj hq' n ![c] ≅ fundObj hq' n c := ρ_ (fundObj hq' n c)
  let f : fundTensorObj hq' n ![a, b] ⟶ fundTensorObj hq' n ![b, a] :=
    (ft2 a b).hom ≫ (fundBraid hqg v n a b).hom ≫ (ft2 b a).inv
  have hnat := fundTensorBraid_natural_left hq hv hab hba f ![c]
  -- Evaluate `fundTensorBraid ![x, y] ![c]` explicitly using `fundTensorBraid_succ_hom`
  have hTB : ∀ x y : ℕ,
      (ft2 x y ⊗ᵢ ft1).inv ≫
        (fundTensorBraid hqg v n ![x, y] ![c]).hom ≫
        (ft1 ⊗ᵢ ft2 x y).hom =
      (α_ (fundObj hq' n x) (fundObj hq' n y) (fundObj hq' n c)).hom ≫
        (fundObj hq' n x ◁ (fundBraid hqg v n y c).hom) ≫
        (α_ (fundObj hq' n x) (fundObj hq' n c) (fundObj hq' n y)).inv ≫
        ((fundBraid hqg v n x c).hom ▷ fundObj hq' n y) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n x) (fundObj hq' n y)).hom := by
    intro x y
    rw [fundTensorBraid_succ_hom, fundTensorBraid_succ_hom, fundTensorBraid_zero_hom,
      fundTensorBraidOne_succ_hom, fundTensorBraidOne_zero_hom,
      fundTensorBraidOne_succ_hom, fundTensorBraidOne_zero_hom]
    dsimp only [ft2, ft1, tensorIso, Iso.refl, fundTensorObj]
    simp only [Matrix.cons_val_zero, id_tensorHom]
    exact monoidal_two_by_one_braid (fundObj hq' n x) (fundObj hq' n y) (fundObj hq' n c)
      (fundBraid hqg v n y c).hom (fundBraid hqg v n x c).hom
  have hnat' := congrArg (fun g ↦
    (ft2 a b ⊗ᵢ ft1).inv ≫ g ≫ (ft1 ⊗ᵢ ft2 b a).hom) hnat
  have hLHS :
      (ft2 a b ⊗ᵢ ft1).inv ≫
        (f ▷ fundTensorObj hq' n ![c]) ≫ (fundTensorBraid hqg v n ![b, a] ![c]).hom ≫
        (ft1 ⊗ᵢ ft2 b a).hom =
      ((fundBraid hqg v n a b).hom ▷ fundObj hq' n c) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n a) (fundObj hq' n c)).hom ≫
        (fundObj hq' n b ◁ (fundBraid hqg v n a c).hom) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n c) (fundObj hq' n a)).inv ≫
        ((fundBraid hqg v n b c).hom ▷ fundObj hq' n a) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n b) (fundObj hq' n a)).hom := by
    rw [← hTB b a]
    simp only [f, tensorIso_inv, tensorIso_hom, ← tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc,
      Category.id_comp, Category.comp_id]
  have hRHS :
      (ft2 a b ⊗ᵢ ft1).inv ≫
        (fundTensorBraid hqg v n ![a, b] ![c]).hom ≫
        (fundTensorObj hq' n ![c] ◁ f) ≫
        (ft1 ⊗ᵢ ft2 b a).hom =
      (α_ (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c)).hom ≫
        (fundObj hq' n a ◁ (fundBraid hqg v n b c).hom) ≫
        (α_ (fundObj hq' n a) (fundObj hq' n c) (fundObj hq' n b)).inv ≫
        ((fundBraid hqg v n a c).hom ▷ fundObj hq' n b) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n a) (fundObj hq' n b)).hom ≫
        (fundObj hq' n c ◁ (fundBraid hqg v n a b).hom) := by
    have hpull :
        (fundTensorObj hq' n ![c] ◁ f) ≫ (ft1 ⊗ᵢ ft2 b a).hom =
        (ft1 ⊗ᵢ ft2 a b).hom ≫ (fundObj hq' n c ◁ (fundBraid hqg v n a b).hom) := by
      simp only [f, tensorIso_hom, ← id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        Category.assoc, Iso.inv_hom_id]
    rw [hpull, ← Category.assoc (fundTensorBraid _ _ _ _ _).hom,
      ← Category.assoc (ft2 a b ⊗ᵢ ft1).inv, hTB a b]
    simp only [Category.assoc]
  simp only [Category.assoc] at hnat'
  rw [hLHS, hRHS] at hnat'
  have hpre := congrArg ((α_ (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c)).inv ≫ ·) hnat'
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hpre

private theorem swapNatWeight_zero_eq {m : ℕ} (k : Fin (m + 2) → ℕ) :
    swapNatWeight k ⟨0, Nat.succ_pos _⟩ =
      finCons (k 1) (finCons (k 0) (fun j ↦ k j.succ.succ)) := rfl

private theorem swapNatWeight_succ_eq {m : ℕ} (k : Fin (m + 2) → ℕ) (p : ℕ)
    (hp : p + 1 < m + 2 - 1) :
    swapNatWeight k ⟨p + 1, hp⟩ =
      finCons (k 0) (swapNatWeight (fun j ↦ k j.succ) ⟨p, by omega⟩) := rfl

private theorem eqToIso_fundTensorObj_succ_id {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {a : ℕ} {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) :
    (eqToIso (congrArg (fundTensorObj hq n) (congrArg (finCons a) h))).hom =
      fundObj hq n a ◁ (eqToIso (congrArg (fundTensorObj hq n) h)).hom := by
  subst h; simp; rfl

private theorem monoidal_yb_whiskerRight {C : Type*} [Category* C] [MonoidalCategory C]
    (A B C' T : C)
    (bAB : A ⊗ B ⟶ B ⊗ A) (bAC : A ⊗ C' ⟶ C' ⊗ A) (bBC : B ⊗ C' ⟶ C' ⊗ B)
    (hyb :
      ((α_ A B C').inv ≫ (bAB ▷ C') ≫ (α_ B A C').hom) ≫
        (B ◁ bAC) ≫
        ((α_ B C' A).inv ≫ (bBC ▷ A) ≫ (α_ C' B A).hom) =
      (A ◁ bBC) ≫
        ((α_ A C' B).inv ≫ (bAC ▷ B) ≫ (α_ C' A B).hom) ≫
        (C' ◁ bAB)) :
    ((α_ A B (C' ⊗ T)).inv ≫ (bAB ▷ (C' ⊗ T)) ≫ (α_ B A (C' ⊗ T)).hom) ≫
      (B ◁ ((α_ A C' T).inv ≫ (bAC ▷ T) ≫ (α_ C' A T).hom)) ≫
      ((α_ B C' (A ⊗ T)).inv ≫ (bBC ▷ (A ⊗ T)) ≫ (α_ C' B (A ⊗ T)).hom) =
    (A ◁ ((α_ B C' T).inv ≫ (bBC ▷ T) ≫ (α_ C' B T).hom)) ≫
      ((α_ A C' (B ⊗ T)).inv ≫ (bAC ▷ (B ⊗ T)) ≫ (α_ C' A (B ⊗ T)).hom) ≫
      (C' ◁ ((α_ A B T).inv ≫ (bAB ▷ T) ≫ (α_ B A T).hom)) := by
  let e3 (X Y Z : C) : X ⊗ (Y ⊗ (Z ⊗ T)) ≅ (X ⊗ (Y ⊗ Z)) ⊗ T :=
    (Iso.refl X ⊗ᵢ (α_ Y Z T).symm) ≪≫ (α_ X (Y ⊗ Z) T).symm
  have hconj1 : ∀ (X Y Z : C) (f : X ⊗ Y ⟶ Y ⊗ X),
      (e3 X Y Z).hom ≫ (((α_ X Y Z).inv ≫ (f ▷ Z) ≫ (α_ Y X Z).hom) ▷ T) ≫ (e3 Y X Z).inv =
      (α_ X Y (Z ⊗ T)).inv ≫ (f ▷ (Z ⊗ T)) ≫ (α_ Y X (Z ⊗ T)).hom := by
    intro X Y Z f
    simp only [e3, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      tensorIso_inv, tensorIso_hom, Iso.refl_hom, Iso.refl_inv, id_tensorHom, Category.assoc]
    have hpi : ∀ {W : C} (g : ((X ⊗ Y) ⊗ Z) ⊗ T ⟶ W),
        X ◁ (α_ Y Z T).inv ≫ (α_ X (Y ⊗ Z) T).inv ≫ (α_ X Y Z).inv ▷ T ≫ g =
        (α_ X Y (Z ⊗ T)).inv ≫ (α_ (X ⊗ Y) Z T).inv ≫ g := fun g ↦ by
      simp
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hpi,
      pentagon, ← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc]
  have hconj2 : ∀ (X Y Z : C) (g : Y ⊗ Z ⟶ Z ⊗ Y),
      (e3 X Y Z).hom ≫ ((X ◁ g) ▷ T) ≫ (e3 X Z Y).inv =
      X ◁ ((α_ Y Z T).inv ≫ (g ▷ T) ≫ (α_ Z Y T).hom) := by
    intro X Y Z g
    simp only [e3, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      tensorIso_inv, tensorIso_hom, Iso.refl_hom, Iso.refl_inv, id_tensorHom, Category.assoc]
    rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  have hlift := congrArg (fun f ↦ (e3 A B C').hom ≫ (f ▷ T) ≫ (e3 C' B A).inv) hyb
  simp only [comp_whiskerRight, Category.assoc] at hlift
  have hL :
      (e3 A B C').hom ≫
        ((((α_ A B C').inv ≫ (bAB ▷ C') ≫ (α_ B A C').hom) ▷ T) ≫
          ((B ◁ bAC) ▷ T) ≫
          (((α_ B C' A).inv ≫ (bBC ▷ A) ≫ (α_ C' B A).hom) ▷ T)) ≫
        (e3 C' B A).inv =
      ((α_ A B (C' ⊗ T)).inv ≫ (bAB ▷ (C' ⊗ T)) ≫ (α_ B A (C' ⊗ T)).hom) ≫
        (B ◁ ((α_ A C' T).inv ≫ (bAC ▷ T) ≫ (α_ C' A T).hom)) ≫
        ((α_ B C' (A ⊗ T)).inv ≫ (bBC ▷ (A ⊗ T)) ≫ (α_ C' B (A ⊗ T)).hom) := by
    rw [← hconj1 A B C' bAB, ← hconj2 B A C' bAC, ← hconj1 B C' A bBC]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hR :
      (e3 A B C').hom ≫
        (((A ◁ bBC) ▷ T) ≫
          (((α_ A C' B).inv ≫ (bAC ▷ B) ≫ (α_ C' A B).hom) ▷ T) ≫
          ((C' ◁ bAB) ▷ T)) ≫
        (e3 C' B A).inv =
      (A ◁ ((α_ B C' T).inv ≫ (bBC ▷ T) ≫ (α_ C' B T).hom)) ≫
        ((α_ A C' (B ⊗ T)).inv ≫ (bAC ▷ (B ⊗ T)) ≫ (α_ C' A (B ⊗ T)).hom) ≫
        (C' ◁ ((α_ A B T).inv ≫ (bAB ▷ T) ≫ (α_ B A T).hom)) := by
    rw [← hconj2 A B C' bBC, ← hconj1 A C' B bAC, ← hconj2 C' A B bAB]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [comp_whiskerRight, Category.assoc] at hL hR
  simpa only [Category.assoc] using hL.symm.trans (hlift.trans hR)

private theorem monoidal_comm_whiskerRight {C : Type*} [Category* C] [MonoidalCategory C]
    (A B T T' : C) (bAB : A ⊗ B ⟶ B ⊗ A) (g : T ⟶ T') :
    ((α_ A B T).inv ≫ (bAB ▷ T) ≫ (α_ B A T).hom) ≫ (B ◁ (A ◁ g)) =
    (A ◁ (B ◁ g)) ≫ ((α_ A B T').inv ≫ (bAB ▷ T') ≫ (α_ B A T').hom) := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

private theorem eq_of_eq_eqToIso_rfl {C : Type*} [Category* C] {X Y : C}
    {f g : X ⟶ Y} (h : Y = Y) (hfg : f = g) :
    f = g ≫ (eqToIso h).hom := by
  simp [hfg]

private def fundTensorSplitIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (w : Fin (m + 1) → ℕ) {a : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (ht : (fun j ↦ w j.succ) = t) :
    fundTensorObj hq n w ≅ fundObj hq n a ⊗ fundTensorObj hq n t :=
  eqToIso (congrArg (fundObj hq n) ha) ⊗ᵢ eqToIso (congrArg (fundTensorObj hq n) ht)

private def fundTensorSplit2Iso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (w : Fin (m + 2) → ℕ) {a b : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (ht : (fun j ↦ w j.succ.succ) = t) :
    fundTensorObj hq n w ≅ fundObj hq n a ⊗ (fundObj hq n b ⊗ fundTensorObj hq n t) :=
  eqToIso (congrArg (fundObj hq n) ha) ⊗ᵢ
    (eqToIso (congrArg (fundObj hq n) hb) ⊗ᵢ eqToIso (congrArg (fundTensorObj hq n) ht))

private def fundTensorSplit3Iso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (w : Fin (m + 3) → ℕ) {a b c : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (hc : w 2 = c) (ht : (fun j ↦ w j.succ.succ.succ) = t) :
    fundTensorObj hq n w ≅
      fundObj hq n a ⊗ (fundObj hq n b ⊗ (fundObj hq n c ⊗ fundTensorObj hq n t)) :=
  eqToIso (congrArg (fundObj hq n) ha) ⊗ᵢ
    (eqToIso (congrArg (fundObj hq n) hb) ⊗ᵢ
      (eqToIso (congrArg (fundObj hq n) hc) ⊗ᵢ eqToIso (congrArg (fundTensorObj hq n) ht)))

private theorem fundTensorSplitIso_eqToIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {w₁ w₂ : Fin (m + 1) → ℕ} (h : w₁ = w₂) {a : ℕ} {t₁ t₂ : Fin m → ℕ}
    (ha₁ : w₁ 0 = a) (ha₂ : w₂ 0 = a)
    (ht₁ : (fun j ↦ w₁ j.succ) = t₁) (ht₂ : (fun j ↦ w₂ j.succ) = t₂) (ht : t₁ = t₂) :
    (fundTensorSplitIso hq n w₁ ha₁ ht₁).inv ≫ (eqToIso (congrArg (fundTensorObj hq n) h)).hom ≫
      (fundTensorSplitIso hq n w₂ ha₂ ht₂).hom =
    fundObj hq n a ◁ (eqToIso (congrArg (fundTensorObj hq n) ht)).hom := by
  subst h; subst ha₁; subst ht₁; subst ht
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, MonoidalCategory.whiskerLeft_id]
  exact Iso.inv_hom_id _

private theorem fundTensorSplit2Iso_eqToIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {w₁ w₂ : Fin (m + 2) → ℕ} (h : w₁ = w₂) {a b : ℕ} {t : Fin m → ℕ}
    (ha₁ : w₁ 0 = a) (hb₁ : w₁ 1 = b) (ht₁ : (fun j ↦ w₁ j.succ.succ) = t)
    (ha₂ : w₂ 0 = a) (hb₂ : w₂ 1 = b) (ht₂ : (fun j ↦ w₂ j.succ.succ) = t) :
    (fundTensorSplit2Iso hq n w₁ ha₁ hb₁ ht₁).inv ≫
      (eqToIso (congrArg (fundTensorObj hq n) h)).hom ≫
      (fundTensorSplit2Iso hq n w₂ ha₂ hb₂ ht₂).hom =
    𝟙 (fundObj hq n a ⊗ (fundObj hq n b ⊗ fundTensorObj hq n t)) := by
  subst h; subst ha₁; subst hb₁; subst ht₁
  rw [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact Iso.inv_hom_id _

private theorem fundTensorSplit3Iso_eqToIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {w₁ w₂ : Fin (m + 3) → ℕ} (h : w₁ = w₂) {a b c : ℕ} {t : Fin m → ℕ}
    (ha₁ : w₁ 0 = a) (hb₁ : w₁ 1 = b) (hc₁ : w₁ 2 = c) (ht₁ : (fun j ↦ w₁ j.succ.succ.succ) = t)
    (ha₂ : w₂ 0 = a) (hb₂ : w₂ 1 = b) (hc₂ : w₂ 2 = c) (ht₂ : (fun j ↦ w₂ j.succ.succ.succ) = t) :
    (fundTensorSplit3Iso hq n w₁ ha₁ hb₁ hc₁ ht₁).inv ≫
      (eqToIso (congrArg (fundTensorObj hq n) h)).hom ≫
      (fundTensorSplit3Iso hq n w₂ ha₂ hb₂ hc₂ ht₂).hom =
    𝟙 (fundObj hq n a ⊗ (fundObj hq n b ⊗ (fundObj hq n c ⊗ fundTensorObj hq n t))) := by
  subst h; subst ha₁; subst hb₁; subst hc₁; subst ht₁
  rw [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact Iso.inv_hom_id _

private theorem swapNatWeight_0_at0 {m : ℕ} (w : Fin (m + 2) → ℕ) :
    swapNatWeight w ⟨0, Nat.succ_pos _⟩ 0 = w 1 := rfl

private theorem swapNatWeight_0_at1 {m : ℕ} (w : Fin (m + 2) → ℕ) :
    swapNatWeight w ⟨0, Nat.succ_pos _⟩ 1 = w 0 := rfl

private theorem swapNatWeight_0_at2 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    swapNatWeight w ⟨0, Nat.succ_pos _⟩ 2 = w 2 := rfl

private theorem swapNatWeight_0_tail2 {m : ℕ} (w : Fin (m + 2) → ℕ) :
    (fun j : Fin m ↦ swapNatWeight w ⟨0, Nat.succ_pos _⟩ j.succ.succ) = fun j ↦ w j.succ.succ :=
  rfl

private theorem swapNatWeight_0_tail3 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    (fun j : Fin m ↦ swapNatWeight w ⟨0, Nat.succ_pos _⟩ j.succ.succ.succ) =
      fun j ↦ w j.succ.succ.succ := rfl

private theorem swapNatWeight_1_at0 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    swapNatWeight w ⟨1, by omega⟩ 0 = w 0 := rfl

private theorem swapNatWeight_1_at1 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    swapNatWeight w ⟨1, by omega⟩ 1 = w 2 := rfl

private theorem swapNatWeight_1_at2 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    swapNatWeight w ⟨1, by omega⟩ 2 = w 1 := rfl

private theorem swapNatWeight_1_tail3 {m : ℕ} (w : Fin (m + 3) → ℕ) :
    (fun j : Fin m ↦ swapNatWeight w ⟨1, by omega⟩ j.succ.succ.succ) =
      fun j ↦ w j.succ.succ.succ := rfl

private theorem swapNatWeight_ge2_at0 {m : ℕ} (w : Fin (m + 3) → ℕ) (p : ℕ)
    (hp : p + 2 < m + 3 - 1) : swapNatWeight w ⟨p + 2, hp⟩ 0 = w 0 := rfl

private theorem swapNatWeight_ge2_at1 {m : ℕ} (w : Fin (m + 3) → ℕ) (p : ℕ)
    (hp : p + 2 < m + 3 - 1) : swapNatWeight w ⟨p + 2, hp⟩ 1 = w 1 := rfl

private theorem swapNatWeight_ge2_tail2 {m : ℕ} (w : Fin (m + 3) → ℕ) (p : ℕ)
    (hp : p + 2 < m + 3 - 1) :
    (fun j : Fin (m + 1) ↦ swapNatWeight w ⟨p + 2, hp⟩ j.succ.succ) =
      swapNatWeight (fun j ↦ w j.succ.succ) ⟨p, by omega⟩ := rfl

private theorem swapNatWeight_ge1_at0 {m : ℕ} (w : Fin (m + 2) → ℕ) (p : ℕ)
    (hp : p + 1 < m + 2 - 1) : swapNatWeight w ⟨p + 1, hp⟩ 0 = w 0 := rfl

private theorem swapNatWeight_ge1_tail1 {m : ℕ} (w : Fin (m + 2) → ℕ) (p : ℕ)
    (hp : p + 1 < m + 2 - 1) :
    (fun j : Fin (m + 1) ↦ swapNatWeight w ⟨p + 1, hp⟩ j.succ) =
      swapNatWeight (fun j ↦ w j.succ) ⟨p, by omega⟩ := rfl

private theorem conj_refl_tensor2 {C : Type*} [Category* C] [MonoidalCategory C]
    {A B C' D : C} (f : A ⊗ B ⟶ C' ⊗ D)
    (hA : A = A) (hB : B = B) (hC : C' = C') (hD : D = D) :
    (eqToIso hA ⊗ᵢ eqToIso hB).inv ≫ f ≫ (eqToIso hC ⊗ᵢ eqToIso hD).hom = f := by
  simp

private theorem conj_refl_tensor3 {C : Type*} [Category* C] [MonoidalCategory C]
    {A B T A' B' T' : C} (f : A ⊗ (B ⊗ T) ⟶ A' ⊗ (B' ⊗ T'))
    (hA : A = A) (hB : B = B) (hT : T = T)
    (hA' : A' = A') (hB' : B' = B') (hT' : T' = T') :
    (eqToIso hA ⊗ᵢ (eqToIso hB ⊗ᵢ eqToIso hT)).inv ≫ f ≫
      (eqToIso hA' ⊗ᵢ (eqToIso hB' ⊗ᵢ eqToIso hT')).hom = f := by
  simp

private theorem eqToIso_refl_tensor4 {C : Type*} [Category* C] [MonoidalCategory C]
    (A B E T : C) :
    eqToIso (rfl : A = A) ⊗ᵢ (eqToIso (rfl : B = B) ⊗ᵢ
      (eqToIso (rfl : E = E) ⊗ᵢ eqToIso (rfl : T = T))) =
    eqToIso (rfl : A ⊗ (B ⊗ (E ⊗ T)) = A ⊗ (B ⊗ (E ⊗ T))) := by
  apply Iso.ext; simp

private theorem fundTensorSplit3Iso_eq_eqToIso {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (w : Fin (m + 3) → ℕ) {a b c : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (hc : w 2 = c) (ht : (fun j ↦ w j.succ.succ.succ) = t) :
    fundTensorSplit3Iso hq n w ha hb hc ht =
      eqToIso (show fundTensorObj hq n w =
        fundObj hq n a ⊗ (fundObj hq n b ⊗ (fundObj hq n c ⊗ fundTensorObj hq n t)) by
          subst ha; subst hb; subst hc; subst ht
          change fundObj hq n (w 0) ⊗ (fundObj hq n (w (Fin.succ 0)) ⊗
            (fundObj hq n (w (Fin.succ (Fin.succ 0))) ⊗
              fundTensorObj hq n (fun j ↦ w j.succ.succ.succ))) = _
          have h1 : (Fin.succ (0 : Fin (m + 2)) : Fin (m + 3)) = 1 := by ext; simp
          have h2 : (Fin.succ (Fin.succ (0 : Fin (m + 1))) : Fin (m + 3)) = 2 := by ext; simp
          rw [h1, h2]) := by
  subst ha; subst hb; subst hc; subst ht
  exact eqToIso_refl_tensor4 (fundObj hq n (w 0)) (fundObj hq n (w 1))
    (fundObj hq n (w 2)) (fundTensorObj hq n (fun j ↦ w j.succ.succ.succ))

private theorem conj_eqToIso_braid0 {C : Type*} [Category* C] [MonoidalCategory C]
    {A B E T ZT : C} (bAB : A ⊗ B ≅ B ⊗ A) (hZT : ZT = E ⊗ T)
    (hL : A ⊗ (B ⊗ ZT) = A ⊗ (B ⊗ (E ⊗ T)))
    (hR : B ⊗ (A ⊗ ZT) = B ⊗ (A ⊗ (E ⊗ T))) :
    (eqToIso hL).inv ≫
      ((α_ A B ZT).symm ≪≫ (bAB ⊗ᵢ Iso.refl ZT) ≪≫ α_ B A ZT).hom ≫
      (eqToIso hR).hom =
    (α_ A B (E ⊗ T)).inv ≫ (bAB.hom ▷ (E ⊗ T)) ≫ (α_ B A (E ⊗ T)).hom := by
  subst hZT; simp [tensorHom_id]

private theorem conj_eqToIso_braid1 {C : Type*} [Category* C] [MonoidalCategory C]
    {F : ℕ → C} (B : ∀ x y, F x ⊗ F y ≅ F y ⊗ F x)
    {a b b' c c' : ℕ} {T : C} (hb : b' = b) (hc : c' = c)
    (hL : F a ⊗ (F b' ⊗ (F c' ⊗ T)) = F a ⊗ (F b ⊗ (F c ⊗ T)))
    (hR : F a ⊗ (F c' ⊗ (F b' ⊗ T)) = F a ⊗ (F c ⊗ (F b ⊗ T))) :
    (eqToIso hL).inv ≫
      (Iso.refl (F a) ⊗ᵢ ((α_ (F b') (F c') T).symm ≪≫ (B b' c' ⊗ᵢ Iso.refl T) ≪≫
        α_ (F c') (F b') T)).hom ≫
      (eqToIso hR).hom =
    F a ◁ ((α_ (F b) (F c) T).inv ≫ ((B b c).hom ▷ T) ≫ (α_ (F c) (F b) T).hom) := by
  subst hb; subst hc; simp [id_tensorHom, tensorHom_id]

private theorem fundTensorSplitIso_braidSucc {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (w : Fin (m + 2) → ℕ) (p : ℕ) (hp : p + 1 < m + 2 - 1)
    {a : ℕ} {t : Fin (m + 1) → ℕ} (ha : w 0 = a) (ht : (fun j ↦ w j.succ) = t)
    (ha' : swapNatWeight w ⟨p + 1, hp⟩ 0 = a)
    (ht' : (fun j ↦ swapNatWeight w ⟨p + 1, hp⟩ j.succ) = swapNatWeight t ⟨p, by omega⟩) :
    (fundTensorSplitIso hq.sub_inv_ne_zero n w ha ht).inv ≫
      (repTensorBraidAdj hq v n w ⟨p + 1, hp⟩).hom ≫
      (fundTensorSplitIso hq.sub_inv_ne_zero n (swapNatWeight w ⟨p + 1, hp⟩) ha' ht').hom =
    fundObj hq.sub_inv_ne_zero n a ◁ (repTensorBraidAdj hq v n t ⟨p, by omega⟩).hom := by
  subst ha; subst ht
  dsimp only [fundTensorSplitIso]
  rw [repTensorBraidAdj_succ_idx]
  refine (conj_refl_tensor2 _ rfl rfl (congrArg (fundObj hq.sub_inv_ne_zero n) ha')
    (congrArg (fundTensorObj hq.sub_inv_ne_zero n) ht')).trans ?_
  simp only [tensorIso_hom, Iso.refl_hom, id_tensorHom]
  rfl

private theorem fundTensorSplit2Iso_braid0 {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (w : Fin (m + 2) → ℕ)
    {a b : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (ht : (fun j ↦ w j.succ.succ) = t)
    (hb' : swapNatWeight w ⟨0, Nat.succ_pos _⟩ 0 = b)
    (ha' : swapNatWeight w ⟨0, Nat.succ_pos _⟩ 1 = a)
    (ht' : (fun j ↦ swapNatWeight w ⟨0, Nat.succ_pos _⟩ j.succ.succ) = t) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorSplit2Iso hq' n w ha hb ht).inv ≫
      (repTensorBraidAdj hq v n w ⟨0, Nat.succ_pos _⟩).hom ≫
      (fundTensorSplit2Iso hq' n (swapNatWeight w ⟨0, Nat.succ_pos _⟩) hb' ha' ht').hom =
    (α_ (fundObj hq' n a) (fundObj hq' n b) (fundTensorObj hq' n t)).inv ≫
      ((fundBraid hq v n a b).hom ▷ fundTensorObj hq' n t) ≫
      (α_ (fundObj hq' n b) (fundObj hq' n a) (fundTensorObj hq' n t)).hom := by
  subst ha; subst hb; subst ht
  dsimp only [fundTensorSplit2Iso]
  rw [repTensorBraidAdj_zero_idx]
  refine (conj_refl_tensor3 _ rfl rfl rfl (congrArg (fundObj hq.sub_inv_ne_zero n) hb')
    (congrArg (fundObj hq.sub_inv_ne_zero n) ha')
    (congrArg (fundTensorObj hq.sub_inv_ne_zero n) ht')).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]
  rfl

private theorem fundTensorSplit2Iso_braidGe2 {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (w : Fin (m + 3) → ℕ) (p : ℕ) (hp : p + 2 < m + 3 - 1)
    {a b : ℕ} {t : Fin (m + 1) → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (ht : (fun j ↦ w j.succ.succ) = t)
    (ha' : swapNatWeight w ⟨p + 2, hp⟩ 0 = a) (hb' : swapNatWeight w ⟨p + 2, hp⟩ 1 = b)
    (ht' : (fun j ↦ swapNatWeight w ⟨p + 2, hp⟩ j.succ.succ) = swapNatWeight t ⟨p, by omega⟩) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorSplit2Iso hq' n w ha hb ht).inv ≫
      (repTensorBraidAdj hq v n w ⟨p + 2, hp⟩).hom ≫
      (fundTensorSplit2Iso hq' n (swapNatWeight w ⟨p + 2, hp⟩) ha' hb' ht').hom =
    fundObj hq' n a ◁ (fundObj hq' n b ◁ (repTensorBraidAdj hq v n t ⟨p, by omega⟩).hom) := by
  subst ha; subst hb; subst ht
  dsimp only [fundTensorSplit2Iso]
  refine (conj_refl_tensor3 (repTensorBraidAdj hq v n w ⟨p + 2, hp⟩).hom
    rfl rfl rfl (congrArg (fundObj hq.sub_inv_ne_zero n) ha')
    (congrArg (fundObj hq.sub_inv_ne_zero n) hb')
    (congrArg (fundTensorObj hq.sub_inv_ne_zero n) ht')).trans ?_
  rw [repTensorBraidAdj_succ_idx, repTensorBraidAdj_succ_idx]
  rfl

private theorem fundTensorSplit3Iso_braid0 {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (w : Fin (m + 3) → ℕ)
    {a b c : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (hc : w 2 = c) (ht : (fun j ↦ w j.succ.succ.succ) = t)
    (hb' : swapNatWeight w ⟨0, Nat.succ_pos _⟩ 0 = b)
    (ha' : swapNatWeight w ⟨0, Nat.succ_pos _⟩ 1 = a)
    (hc' : swapNatWeight w ⟨0, Nat.succ_pos _⟩ 2 = c)
    (ht' : (fun j ↦ swapNatWeight w ⟨0, Nat.succ_pos _⟩ j.succ.succ.succ) = t) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorSplit3Iso hq' n w ha hb hc ht).inv ≫
      (repTensorBraidAdj hq v n w ⟨0, Nat.succ_pos _⟩).hom ≫
      (fundTensorSplit3Iso hq' n (swapNatWeight w ⟨0, Nat.succ_pos _⟩) hb' ha' hc' ht').hom =
    (α_ (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c ⊗ fundTensorObj hq' n t)).inv ≫
      ((fundBraid hq v n a b).hom ▷ (fundObj hq' n c ⊗ fundTensorObj hq' n t)) ≫
      (α_ (fundObj hq' n b) (fundObj hq' n a) (fundObj hq' n c ⊗ fundTensorObj hq' n t)).hom := by
  subst ha; subst hb; subst hc; subst ht
  dsimp only
  rw [fundTensorSplit3Iso_eq_eqToIso, fundTensorSplit3Iso_eq_eqToIso, repTensorBraidAdj_zero_idx]
  refine conj_eqToIso_braid0 (fundBraid hq v n (w 0) (w 1)) ?_ _ _
  change fundObj hq.sub_inv_ne_zero n (w (Fin.succ (Fin.succ 0))) ⊗
      fundTensorObj hq.sub_inv_ne_zero n (fun j ↦ w j.succ.succ.succ) = _
  congr 2

private theorem fundTensorSplit3Iso_braid1 {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (w : Fin (m + 3) → ℕ)
    {a b c : ℕ} {t : Fin m → ℕ}
    (ha : w 0 = a) (hb : w 1 = b) (hc : w 2 = c) (ht : (fun j ↦ w j.succ.succ.succ) = t)
    (ha' : swapNatWeight w ⟨1, by omega⟩ 0 = a)
    (hc' : swapNatWeight w ⟨1, by omega⟩ 1 = c)
    (hb' : swapNatWeight w ⟨1, by omega⟩ 2 = b)
    (ht' : (fun j ↦ swapNatWeight w ⟨1, by omega⟩ j.succ.succ.succ) = t) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorSplit3Iso hq' n w ha hb hc ht).inv ≫
      (repTensorBraidAdj hq v n w ⟨1, by omega⟩).hom ≫
      (fundTensorSplit3Iso hq' n (swapNatWeight w ⟨1, by omega⟩) ha' hc' hb' ht').hom =
    fundObj hq' n a ◁
      ((α_ (fundObj hq' n b) (fundObj hq' n c) (fundTensorObj hq' n t)).inv ≫
        ((fundBraid hq v n b c).hom ▷ fundTensorObj hq' n t) ≫
        (α_ (fundObj hq' n c) (fundObj hq' n b) (fundTensorObj hq' n t)).hom) := by
  subst ha; subst hb; subst hc; subst ht
  dsimp only
  rw [fundTensorSplit3Iso_eq_eqToIso, fundTensorSplit3Iso_eq_eqToIso,
    repTensorBraidAdj_succ_idx, repTensorBraidAdj_zero_idx]
  exact conj_eqToIso_braid1 (fun x y ↦ fundBraid hq v n x y)
    (congrArg w (by ext; simp)) (congrArg w (by ext; simp)) _ _

private theorem conj_eq_iff {C : Type*} [Category* C] {X Y X' Y' : C}
    (eX : X ≅ X') (eY : Y ≅ Y') {f g : X ⟶ Y} :
    eX.inv ≫ f ≫ eY.hom = eX.inv ≫ g ≫ eY.hom → f = g := by
  intro h
  have h1 := congrArg (fun u ↦ eX.hom ≫ u ≫ eY.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1

/-- Braid relation for `repTensorBraidAdj` on `fundTensorObj`. -/
theorem repTensorBraidAdj_braid_rel [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K))
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (i j : Fin (m - 1)) (_hij : i.1 + 1 = j.1),
      let hqg := isGenericQuantumParameter_of_transcendental hq
      let hq' := hqg.sub_inv_ne_zero
      (repTensorBraidAdj hqg v n k i).hom ≫
        (repTensorBraidAdj hqg v n (swapNatWeight k i) j).hom ≫
        (repTensorBraidAdj hqg v n (swapNatWeight (swapNatWeight k i) j) i).hom =
      (repTensorBraidAdj hqg v n k j).hom ≫
        (repTensorBraidAdj hqg v n (swapNatWeight k j) i).hom ≫
        (repTensorBraidAdj hqg v n (swapNatWeight (swapNatWeight k j) i) j).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k _hij))).hom
  | 0, _, _, i, _, _ => Fin.elim0 i
  | 1, _, _, i, _, _ => Fin.elim0 i
  | 2, _, _, i, j, hij => by omega
  | m + 3, k, hk, ⟨0, _⟩, ⟨1, _⟩, _ => by
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    let a := k 0; let b := k 1; let c := k 2
    let t : Fin m → ℕ := fun l ↦ k l.succ.succ.succ
    let w₁ := swapNatWeight k ⟨0, Nat.succ_pos _⟩
    let w₂ := swapNatWeight w₁ ⟨1, by omega⟩
    let w₃ := swapNatWeight w₂ ⟨0, Nat.succ_pos _⟩
    let v₁ := swapNatWeight k ⟨1, by omega⟩
    let v₂ := swapNatWeight v₁ ⟨0, Nat.succ_pos _⟩
    let v₃ := swapNatWeight v₂ ⟨1, by omega⟩
    have hw10 : w₁ 0 = b := swapNatWeight_0_at0 k
    have hw11 : w₁ 1 = a := swapNatWeight_0_at1 k
    have hw12 : w₁ 2 = c := swapNatWeight_0_at2 k
    have hw1t : (fun l ↦ w₁ l.succ.succ.succ) = t := swapNatWeight_0_tail3 k
    have hw20 : w₂ 0 = b := (swapNatWeight_1_at0 w₁).trans hw10
    have hw21 : w₂ 1 = c := (swapNatWeight_1_at1 w₁).trans hw12
    have hw22 : w₂ 2 = a := (swapNatWeight_1_at2 w₁).trans hw11
    have hw2t : (fun l ↦ w₂ l.succ.succ.succ) = t := (swapNatWeight_1_tail3 w₁).trans hw1t
    have hw30 : w₃ 0 = c := (swapNatWeight_0_at0 w₂).trans hw21
    have hw31 : w₃ 1 = b := (swapNatWeight_0_at1 w₂).trans hw20
    have hw32 : w₃ 2 = a := (swapNatWeight_0_at2 w₂).trans hw22
    have hw3t : (fun l ↦ w₃ l.succ.succ.succ) = t := (swapNatWeight_0_tail3 w₂).trans hw2t
    have hv10 : v₁ 0 = a := swapNatWeight_1_at0 k
    have hv11 : v₁ 1 = c := swapNatWeight_1_at1 k
    have hv12 : v₁ 2 = b := swapNatWeight_1_at2 k
    have hv1t : (fun l ↦ v₁ l.succ.succ.succ) = t := swapNatWeight_1_tail3 k
    have hv20 : v₂ 0 = c := (swapNatWeight_0_at0 v₁).trans hv11
    have hv21 : v₂ 1 = a := (swapNatWeight_0_at1 v₁).trans hv10
    have hv22 : v₂ 2 = b := (swapNatWeight_0_at2 v₁).trans hv12
    have hv2t : (fun l ↦ v₂ l.succ.succ.succ) = t := (swapNatWeight_0_tail3 v₁).trans hv1t
    have hv30 : v₃ 0 = c := (swapNatWeight_1_at0 v₂).trans hv20
    have hv31 : v₃ 1 = b := (swapNatWeight_1_at1 v₂).trans hv22
    have hv32 : v₃ 2 = a := (swapNatWeight_1_at2 v₂).trans hv21
    have hv3t : (fun l ↦ v₃ l.succ.succ.succ) = t := (swapNatWeight_1_tail3 v₂).trans hv2t
    let e₀ := fundTensorSplit3Iso hq' n k (a := a) (b := b) (c := c) (t := t) rfl rfl rfl rfl
    let e₁ := fundTensorSplit3Iso hq' n w₁ hw10 hw11 hw12 hw1t
    let e₂ := fundTensorSplit3Iso hq' n w₂ hw20 hw21 hw22 hw2t
    let e₃ := fundTensorSplit3Iso hq' n w₃ hw30 hw31 hw32 hw3t
    let d₁ := fundTensorSplit3Iso hq' n v₁ hv10 hv11 hv12 hv1t
    let d₂ := fundTensorSplit3Iso hq' n v₂ hv20 hv21 hv22 hv2t
    let d₃ := fundTensorSplit3Iso hq' n v₃ hv30 hv31 hv32 hv3t
    apply conj_eq_iff e₀ e₃
    have hL1 : e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨0, Nat.succ_pos _⟩).hom ≫ e₁.hom = _ :=
      fundTensorSplit3Iso_braid0 hqg v n k rfl rfl rfl rfl hw10 hw11 hw12 hw1t
    have hL2 : e₁.inv ≫ (repTensorBraidAdj hqg v n w₁ ⟨1, by omega⟩).hom ≫ e₂.hom = _ :=
      fundTensorSplit3Iso_braid1 hqg v n w₁ hw10 hw11 hw12 hw1t hw20 hw21 hw22 hw2t
    have hL3 : e₂.inv ≫ (repTensorBraidAdj hqg v n w₂ ⟨0, Nat.succ_pos _⟩).hom ≫ e₃.hom = _ :=
      fundTensorSplit3Iso_braid0 hqg v n w₂ hw20 hw21 hw22 hw2t hw30 hw31 hw32 hw3t
    have hR1 : e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨1, by omega⟩).hom ≫ d₁.hom = _ :=
      fundTensorSplit3Iso_braid1 hqg v n k rfl rfl rfl rfl hv10 hv11 hv12 hv1t
    have hR2 : d₁.inv ≫ (repTensorBraidAdj hqg v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫ d₂.hom = _ :=
      fundTensorSplit3Iso_braid0 hqg v n v₁ hv10 hv11 hv12 hv1t hv20 hv21 hv22 hv2t
    have hR3 : d₂.inv ≫ (repTensorBraidAdj hqg v n v₂ ⟨1, by omega⟩).hom ≫ d₃.hom = _ :=
      fundTensorSplit3Iso_braid1 hqg v n v₂ hv20 hv21 hv22 hv2t hv30 hv31 hv32 hv3t
    have hEq : d₃.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k
        (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨1, by omega⟩) rfl))).hom ≫ e₃.hom = _ :=
      fundTensorSplit3Iso_eqToIso hq' n (swapNatWeight_braid k
          (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨1, by omega⟩) rfl)
        hv30 hv31 hv32 hv3t hw30 hw31 hw32 hw3t
    have hL : e₀.inv ≫ ((repTensorBraidAdj hqg v n k ⟨0, Nat.succ_pos _⟩).hom ≫
        (repTensorBraidAdj hqg v n w₁ ⟨1, by omega⟩).hom ≫
        (repTensorBraidAdj hqg v n w₂ ⟨0, Nat.succ_pos _⟩).hom) ≫ e₃.hom =
        (e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨0, Nat.succ_pos _⟩).hom ≫ e₁.hom) ≫
        (e₁.inv ≫ (repTensorBraidAdj hqg v n w₁ ⟨1, by omega⟩).hom ≫ e₂.hom) ≫
        (e₂.inv ≫ (repTensorBraidAdj hqg v n w₂ ⟨0, Nat.succ_pos _⟩).hom ≫ e₃.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR : e₀.inv ≫ ((repTensorBraidAdj hqg v n k ⟨1, by omega⟩).hom ≫
        (repTensorBraidAdj hqg v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫
        (repTensorBraidAdj hqg v n v₂ ⟨1, by omega⟩).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k
          (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨1, by omega⟩) rfl))).hom) ≫ e₃.hom =
        (e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨1, by omega⟩).hom ≫ d₁.hom) ≫
        (d₁.inv ≫ (repTensorBraidAdj hqg v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫ d₂.hom) ≫
        (d₂.inv ≫ (repTensorBraidAdj hqg v n v₂ ⟨1, by omega⟩).hom ≫ d₃.hom) ≫
        (d₃.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k
          (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨1, by omega⟩) rfl))).hom ≫ e₃.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hL, hR, hL1, hL2, hL3, hR1, hR2, hR3, hEq, Category.comp_id]
    exact monoidal_yb_whiskerRight
      (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c) (fundTensorObj hq' n t)
      (fundBraid hqg v n a b).hom (fundBraid hqg v n a c).hom (fundBraid hqg v n b c).hom
      (fundBraid_yang_baxter hq hv (hk 0) (hk 1) (hk 2))
  | m + 3, k, hk, ⟨0, _⟩, ⟨p + 2, _⟩, hij => by dsimp only at hij; omega
  | m + 3, k, hk, ⟨p + 1, hp⟩, ⟨0, _⟩, hij => by dsimp only at hij; omega
  | m + 3, k, hk, ⟨p + 1, hp⟩, ⟨r + 1, hr⟩, hij => by
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    let a := k 0
    let t : Fin (m + 2) → ℕ := fun j ↦ k j.succ
    let p' : Fin (m + 2 - 1) := ⟨p, by omega⟩
    let r' : Fin (m + 2 - 1) := ⟨r, by omega⟩
    have ih := repTensorBraidAdj_braid_rel hq hv t (fun j ↦ hk j.succ) p' r'
      (by dsimp only [p', r'] at hij ⊢; omega)
    dsimp only at ih
    let w₁ := swapNatWeight k ⟨p + 1, hp⟩
    let w₂ := swapNatWeight w₁ ⟨r + 1, hr⟩
    let w₃ := swapNatWeight w₂ ⟨p + 1, hp⟩
    let v₁ := swapNatWeight k ⟨r + 1, hr⟩
    let v₂ := swapNatWeight v₁ ⟨p + 1, hp⟩
    let v₃ := swapNatWeight v₂ ⟨r + 1, hr⟩
    have hw10 : w₁ 0 = a := swapNatWeight_ge1_at0 k p hp
    have hw1t : (fun j ↦ w₁ j.succ) = swapNatWeight t p' := swapNatWeight_ge1_tail1 k p hp
    have hw20 : w₂ 0 = a := (swapNatWeight_ge1_at0 w₁ r hr).trans hw10
    have hw2t : (fun j ↦ w₂ j.succ) = swapNatWeight (swapNatWeight t p') r' :=
      (swapNatWeight_ge1_tail1 w₁ r hr).trans (congrArg (swapNatWeight · r') hw1t)
    have hw30 : w₃ 0 = a := (swapNatWeight_ge1_at0 w₂ p hp).trans hw20
    have hw3t : (fun j ↦ w₃ j.succ) = swapNatWeight (swapNatWeight (swapNatWeight t p') r') p' :=
      (swapNatWeight_ge1_tail1 w₂ p hp).trans (congrArg (swapNatWeight · p') hw2t)
    have hv10 : v₁ 0 = a := swapNatWeight_ge1_at0 k r hr
    have hv1t : (fun j ↦ v₁ j.succ) = swapNatWeight t r' := swapNatWeight_ge1_tail1 k r hr
    have hv20 : v₂ 0 = a := (swapNatWeight_ge1_at0 v₁ p hp).trans hv10
    have hv2t : (fun j ↦ v₂ j.succ) = swapNatWeight (swapNatWeight t r') p' :=
      (swapNatWeight_ge1_tail1 v₁ p hp).trans (congrArg (swapNatWeight · p') hv1t)
    have hv30 : v₃ 0 = a := (swapNatWeight_ge1_at0 v₂ r hr).trans hv20
    have hv3t : (fun j ↦ v₃ j.succ) = swapNatWeight (swapNatWeight (swapNatWeight t r') p') r' :=
      (swapNatWeight_ge1_tail1 v₂ r hr).trans (congrArg (swapNatWeight · r') hv2t)
    let e₀ := fundTensorSplitIso hq' n k (a := a) (t := t) rfl rfl
    let e₁ := fundTensorSplitIso hq' n w₁ hw10 hw1t
    let e₂ := fundTensorSplitIso hq' n w₂ hw20 hw2t
    let e₃ := fundTensorSplitIso hq' n w₃ hw30 hw3t
    let d₁ := fundTensorSplitIso hq' n v₁ hv10 hv1t
    let d₂ := fundTensorSplitIso hq' n v₂ hv20 hv2t
    let d₃ := fundTensorSplitIso hq' n v₃ hv30 hv3t
    apply conj_eq_iff e₀ e₃
    have hL1 : e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨p + 1, hp⟩).hom ≫ e₁.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n k p hp (a := a) (t := t) rfl rfl hw10 hw1t
    have hL2 : e₁.inv ≫ (repTensorBraidAdj hqg v n w₁ ⟨r + 1, hr⟩).hom ≫ e₂.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n w₁ r hr hw10 hw1t hw20 hw2t
    have hL3 : e₂.inv ≫ (repTensorBraidAdj hqg v n w₂ ⟨p + 1, hp⟩).hom ≫ e₃.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n w₂ p hp hw20 hw2t hw30 hw3t
    have hR1 : e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨r + 1, hr⟩).hom ≫ d₁.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n k r hr (a := a) (t := t) rfl rfl hv10 hv1t
    have hR2 : d₁.inv ≫ (repTensorBraidAdj hqg v n v₁ ⟨p + 1, hp⟩).hom ≫ d₂.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n v₁ p hp hv10 hv1t hv20 hv2t
    have hR3 : d₂.inv ≫ (repTensorBraidAdj hqg v n v₂ ⟨r + 1, hr⟩).hom ≫ d₃.hom = _ :=
      fundTensorSplitIso_braidSucc hqg v n v₂ r hr hv20 hv2t hv30 hv3t
    have hEq : d₃.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n)
        (swapNatWeight_braid k hij))).hom ≫ e₃.hom = _ :=
      fundTensorSplitIso_eqToIso hq' n (swapNatWeight_braid k hij) hv30 hw30 hv3t hw3t
        (swapNatWeight_braid t (by dsimp only [p', r'] at hij ⊢; omega))
    have hL : e₀.inv ≫ ((repTensorBraidAdj hqg v n k ⟨p + 1, hp⟩).hom ≫
        (repTensorBraidAdj hqg v n w₁ ⟨r + 1, hr⟩).hom ≫
        (repTensorBraidAdj hqg v n w₂ ⟨p + 1, hp⟩).hom) ≫ e₃.hom =
        (e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨p + 1, hp⟩).hom ≫ e₁.hom) ≫
        (e₁.inv ≫ (repTensorBraidAdj hqg v n w₁ ⟨r + 1, hr⟩).hom ≫ e₂.hom) ≫
        (e₂.inv ≫ (repTensorBraidAdj hqg v n w₂ ⟨p + 1, hp⟩).hom ≫ e₃.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR : e₀.inv ≫ ((repTensorBraidAdj hqg v n k ⟨r + 1, hr⟩).hom ≫
        (repTensorBraidAdj hqg v n v₁ ⟨p + 1, hp⟩).hom ≫
        (repTensorBraidAdj hqg v n v₂ ⟨r + 1, hr⟩).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k hij))).hom) ≫ e₃.hom =
        (e₀.inv ≫ (repTensorBraidAdj hqg v n k ⟨r + 1, hr⟩).hom ≫ d₁.hom) ≫
        (d₁.inv ≫ (repTensorBraidAdj hqg v n v₁ ⟨p + 1, hp⟩).hom ≫ d₂.hom) ≫
        (d₂.inv ≫ (repTensorBraidAdj hqg v n v₂ ⟨r + 1, hr⟩).hom ≫ d₃.hom) ≫
        (d₃.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_braid k hij))).hom ≫
          e₃.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hL, hR, hL1, hL2, hL3, hR1, hR2, hR3, hEq]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fundObj hq' n a ◁ ·) ih

/-- Distant commutation for `repTensorBraidAdj` on `fundTensorObj` when `i.1 + 2 ≤ j.1`. -/
theorem repTensorBraidAdj_comm {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i j : Fin (m - 1)) (_hij : i.1 + 2 ≤ j.1),
      (repTensorBraidAdj hq v n k i).hom ≫
        (repTensorBraidAdj hq v n (swapNatWeight k i) j).hom =
      (repTensorBraidAdj hq v n k j).hom ≫
        (repTensorBraidAdj hq v n (swapNatWeight k j) i).hom ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) (swapNatWeight_comm k _hij))).hom
  | 0, _, i, _, _ => Fin.elim0 i
  | 1, _, i, _, _ => Fin.elim0 i
  | 2, _, i, j, hij => by omega
  | m + 3, k, ⟨0, _⟩, ⟨p + 2, hp⟩, _ => by
    let hq' := hq.sub_inv_ne_zero
    let a := k 0; let b := k 1
    let t : Fin (m + 1) → ℕ := fun l ↦ k l.succ.succ
    let p' : Fin (m + 1 - 1) := ⟨p, by omega⟩
    let w₁ := swapNatWeight k ⟨0, Nat.succ_pos _⟩
    let w₂ := swapNatWeight w₁ ⟨p + 2, hp⟩
    let v₁ := swapNatWeight k ⟨p + 2, hp⟩
    let v₂ := swapNatWeight v₁ ⟨0, Nat.succ_pos _⟩
    have hw10 : w₁ 0 = b := swapNatWeight_0_at0 k
    have hw11 : w₁ 1 = a := swapNatWeight_0_at1 k
    have hw1t : (fun l ↦ w₁ l.succ.succ) = t := swapNatWeight_0_tail2 k
    have hw20 : w₂ 0 = b := (swapNatWeight_ge2_at0 w₁ p hp).trans hw10
    have hw21 : w₂ 1 = a := (swapNatWeight_ge2_at1 w₁ p hp).trans hw11
    have hw2t : (fun l ↦ w₂ l.succ.succ) = swapNatWeight t p' :=
      (swapNatWeight_ge2_tail2 w₁ p hp).trans (congrArg (swapNatWeight · p') hw1t)
    have hv10 : v₁ 0 = a := swapNatWeight_ge2_at0 k p hp
    have hv11 : v₁ 1 = b := swapNatWeight_ge2_at1 k p hp
    have hv1t : (fun l ↦ v₁ l.succ.succ) = swapNatWeight t p' := swapNatWeight_ge2_tail2 k p hp
    have hv20 : v₂ 0 = b := (swapNatWeight_0_at0 v₁).trans hv11
    have hv21 : v₂ 1 = a := (swapNatWeight_0_at1 v₁).trans hv10
    have hv2t : (fun l ↦ v₂ l.succ.succ) = swapNatWeight t p' :=
      (swapNatWeight_0_tail2 v₁).trans hv1t
    let e₀ := fundTensorSplit2Iso hq' n k (a := a) (b := b) (t := t) rfl rfl rfl
    let e₁ := fundTensorSplit2Iso hq' n w₁ hw10 hw11 hw1t
    let e₂ := fundTensorSplit2Iso hq' n w₂ hw20 hw21 hw2t
    let d₁ := fundTensorSplit2Iso hq' n v₁ hv10 hv11 hv1t
    let d₂ := fundTensorSplit2Iso hq' n v₂ hv20 hv21 hv2t
    apply conj_eq_iff e₀ e₂
    have hL1 : e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨0, Nat.succ_pos _⟩).hom ≫ e₁.hom = _ :=
      fundTensorSplit2Iso_braid0 hq v n k rfl rfl rfl hw10 hw11 hw1t
    have hL2 : e₁.inv ≫ (repTensorBraidAdj hq v n w₁ ⟨p + 2, hp⟩).hom ≫ e₂.hom = _ :=
      fundTensorSplit2Iso_braidGe2 hq v n w₁ p hp hw10 hw11 hw1t hw20 hw21 hw2t
    have hR1 : e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨p + 2, hp⟩).hom ≫ d₁.hom = _ :=
      fundTensorSplit2Iso_braidGe2 hq v n k p hp rfl rfl rfl hv10 hv11 hv1t
    have hR2 : d₁.inv ≫ (repTensorBraidAdj hq v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫ d₂.hom = _ :=
      fundTensorSplit2Iso_braid0 hq v n v₁ hv10 hv11 hv1t hv20 hv21 hv2t
    have hEq : d₂.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_comm k
        (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨p + 2, hp⟩) (by dsimp only; omega)))).hom ≫ e₂.hom =
        _ :=
      fundTensorSplit2Iso_eqToIso hq' n
        (swapNatWeight_comm k (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨p + 2, hp⟩) (by dsimp only; omega))
        hv20 hv21 hv2t hw20 hw21 hw2t
    have hL : e₀.inv ≫ ((repTensorBraidAdj hq v n k ⟨0, Nat.succ_pos _⟩).hom ≫
        (repTensorBraidAdj hq v n w₁ ⟨p + 2, hp⟩).hom) ≫ e₂.hom =
        (e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨0, Nat.succ_pos _⟩).hom ≫ e₁.hom) ≫
        (e₁.inv ≫ (repTensorBraidAdj hq v n w₁ ⟨p + 2, hp⟩).hom ≫ e₂.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR : e₀.inv ≫ ((repTensorBraidAdj hq v n k ⟨p + 2, hp⟩).hom ≫
        (repTensorBraidAdj hq v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_comm k
          (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨p + 2, hp⟩) (by dsimp only; omega)))).hom) ≫ e₂.hom =
        (e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨p + 2, hp⟩).hom ≫ d₁.hom) ≫
        (d₁.inv ≫ (repTensorBraidAdj hq v n v₁ ⟨0, Nat.succ_pos _⟩).hom ≫ d₂.hom) ≫
        (d₂.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_comm k
          (i := ⟨0, Nat.succ_pos _⟩) (j := ⟨p + 2, hp⟩) (by dsimp only; omega)))).hom ≫
          e₂.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hL, hR, hL1, hL2, hR1, hR2, hEq, Category.comp_id]
    exact monoidal_comm_whiskerRight (fundObj hq' n a) (fundObj hq' n b)
      (fundTensorObj hq' n t) (fundTensorObj hq' n (swapNatWeight t p'))
      (fundBraid hq v n a b).hom (repTensorBraidAdj hq v n t p').hom
  | m + 3, k, ⟨0, _⟩, ⟨0, _⟩, hij => by dsimp only at hij; omega
  | m + 3, k, ⟨0, _⟩, ⟨1, _⟩, hij => by dsimp only at hij; omega
  | m + 3, k, ⟨p + 1, hp⟩, ⟨0, _⟩, hij => by dsimp only at hij; omega
  | m + 3, k, ⟨p + 1, hp⟩, ⟨r + 1, hr⟩, hij => by
    let hq' := hq.sub_inv_ne_zero
    let a := k 0
    let t : Fin (m + 2) → ℕ := fun j ↦ k j.succ
    let p' : Fin (m + 2 - 1) := ⟨p, by omega⟩
    let r' : Fin (m + 2 - 1) := ⟨r, by omega⟩
    have ih := repTensorBraidAdj_comm hq v n t p' r' (by dsimp only [p', r'] at hij ⊢; omega)
    let w₁ := swapNatWeight k ⟨p + 1, hp⟩
    let w₂ := swapNatWeight w₁ ⟨r + 1, hr⟩
    let v₁ := swapNatWeight k ⟨r + 1, hr⟩
    let v₂ := swapNatWeight v₁ ⟨p + 1, hp⟩
    have hw10 : w₁ 0 = a := swapNatWeight_ge1_at0 k p hp
    have hw1t : (fun j ↦ w₁ j.succ) = swapNatWeight t p' := swapNatWeight_ge1_tail1 k p hp
    have hw20 : w₂ 0 = a := (swapNatWeight_ge1_at0 w₁ r hr).trans hw10
    have hw2t : (fun j ↦ w₂ j.succ) = swapNatWeight (swapNatWeight t p') r' :=
      (swapNatWeight_ge1_tail1 w₁ r hr).trans (congrArg (swapNatWeight · r') hw1t)
    have hv10 : v₁ 0 = a := swapNatWeight_ge1_at0 k r hr
    have hv1t : (fun j ↦ v₁ j.succ) = swapNatWeight t r' := swapNatWeight_ge1_tail1 k r hr
    have hv20 : v₂ 0 = a := (swapNatWeight_ge1_at0 v₁ p hp).trans hv10
    have hv2t : (fun j ↦ v₂ j.succ) = swapNatWeight (swapNatWeight t r') p' :=
      (swapNatWeight_ge1_tail1 v₁ p hp).trans (congrArg (swapNatWeight · p') hv1t)
    let e₀ := fundTensorSplitIso hq' n k (a := a) (t := t) rfl rfl
    let e₁ := fundTensorSplitIso hq' n w₁ hw10 hw1t
    let e₂ := fundTensorSplitIso hq' n w₂ hw20 hw2t
    let d₁ := fundTensorSplitIso hq' n v₁ hv10 hv1t
    let d₂ := fundTensorSplitIso hq' n v₂ hv20 hv2t
    apply conj_eq_iff e₀ e₂
    have hL1 : e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨p + 1, hp⟩).hom ≫ e₁.hom = _ :=
      fundTensorSplitIso_braidSucc hq v n k p hp (a := a) (t := t) rfl rfl hw10 hw1t
    have hL2 : e₁.inv ≫ (repTensorBraidAdj hq v n w₁ ⟨r + 1, hr⟩).hom ≫ e₂.hom = _ :=
      fundTensorSplitIso_braidSucc hq v n w₁ r hr hw10 hw1t hw20 hw2t
    have hR1 : e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨r + 1, hr⟩).hom ≫ d₁.hom = _ :=
      fundTensorSplitIso_braidSucc hq v n k r hr (a := a) (t := t) rfl rfl hv10 hv1t
    have hR2 : d₁.inv ≫ (repTensorBraidAdj hq v n v₁ ⟨p + 1, hp⟩).hom ≫ d₂.hom = _ :=
      fundTensorSplitIso_braidSucc hq v n v₁ p hp hv10 hv1t hv20 hv2t
    have hEq : d₂.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n)
        (swapNatWeight_comm k hij))).hom ≫ e₂.hom = _ :=
      fundTensorSplitIso_eqToIso hq' n (swapNatWeight_comm k hij) hv20 hw20 hv2t hw2t
        (swapNatWeight_comm t (by dsimp only [p', r'] at hij ⊢; omega))
    have hL : e₀.inv ≫ ((repTensorBraidAdj hq v n k ⟨p + 1, hp⟩).hom ≫
        (repTensorBraidAdj hq v n w₁ ⟨r + 1, hr⟩).hom) ≫ e₂.hom =
        (e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨p + 1, hp⟩).hom ≫ e₁.hom) ≫
        (e₁.inv ≫ (repTensorBraidAdj hq v n w₁ ⟨r + 1, hr⟩).hom ≫ e₂.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hR : e₀.inv ≫ ((repTensorBraidAdj hq v n k ⟨r + 1, hr⟩).hom ≫
        (repTensorBraidAdj hq v n v₁ ⟨p + 1, hp⟩).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_comm k hij))).hom) ≫ e₂.hom =
        (e₀.inv ≫ (repTensorBraidAdj hq v n k ⟨r + 1, hr⟩).hom ≫ d₁.hom) ≫
        (d₁.inv ≫ (repTensorBraidAdj hq v n v₁ ⟨p + 1, hp⟩).hom ≫ d₂.hom) ≫
        (d₂.inv ≫ (eqToIso (congrArg (fundTensorObj hq' n) (swapNatWeight_comm k hij))).hom ≫
          e₂.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hL, hR, hL1, hL2, hR1, hR2, hEq]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fundObj hq' n a ◁ ·) ih

private theorem map_eqToHom' {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

/-- **Lemma 6.1.2 (`le:braid`, part 1)**: for transcendental $u$ and any $n$-bounded weight
$\underline{k}$, $T_i \mathbf{1}_{\underline{k}}$ is an isomorphism in
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem isIso_braidGenT [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k) :
    IsIso (braidGenT (u := u) v (n := n) i k) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let hk' := (isNBounded_swapWeight i k).mpr hk
  have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
  have hbij := phiTruncFunctor_map_bijective_of_weightSum_eq hq m n
    (X := dotTruncObj m n (swapWeight i k)) (Y := dotTruncObj m n k)
    (Or.inl (weightSum_swapWeight i k))
  let invPhi : (phiTruncFunctor hqg m n).obj (dotTruncObj m n (swapWeight i k)) ⟶
      (phiTruncFunctor hqg m n).obj (dotTruncObj m n k) :=
    (eqToIso (phiTruncFunctor_obj_eq hqg hk')).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).hom ≫
      (repTensorBraidAdj hqg v n (fun j ↦ (k j).toNat) i).inv ≫
      (eqToIso (phiTruncFunctor_obj_eq hqg hk)).inv
  obtain ⟨g, hg⟩ := hbij.2 invPhi
  have hphi := phiTruncFunctor_map_braidGenT hqg v i k hk
  have hmap_hom : (phiTruncFunctor hqg m n).map (braidGenT v i k) =
      (eqToIso (phiTruncFunctor_obj_eq hqg hk)).hom ≫
        (repTensorBraidAdj hqg v n (fun j ↦ (k j).toNat) i).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).inv ≫
        (eqToIso (phiTruncFunctor_obj_eq hqg hk')).inv := by
    have h1 := congrArg (fun f ↦
      (eqToIso (phiTruncFunctor_obj_eq hqg hk)).hom ≫ f ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).inv ≫
        (eqToIso (phiTruncFunctor_obj_eq hqg hk')).inv) hphi
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (phiTruncFunctor hqg m n).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hmap_hom, hg]
    simp only [invPhi, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  · apply (phiTruncFunctor hqg m n).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hg, hmap_hom]
    simp only [invPhi, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- **Lemma 6.1.2 (`le:braid`, part 2 — braid relation)**:
$T_i T_j T_i \mathbf{1}_{\underline{k}} = T_j T_i T_j \mathbf{1}_{\underline{k}}$ whenever
$i + 1 = j$. -/
theorem braidGenT_braid_rel [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K))
    {v : Kˣ} {m n : ℕ} (hv : (v : K) ^ n = (u : K))
    {i j : Fin (m - 1)} (hij : i.1 + 1 = j.1) (k : GlWeight m) :
    braidGenT (u := u) v (n := n) i k ≫
        braidGenT v j (swapWeight i k) ≫
        braidGenT v i (swapWeight j (swapWeight i k)) =
      braidGenT v j k ≫
        braidGenT v i (swapWeight j k) ≫
        braidGenT v j (swapWeight i (swapWeight j k)) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_braid k hij)) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  by_cases hk : IsNBounded n k
  · have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
    apply (phiTruncFunctor hqg m n).map_injective
    have hk_i := (isNBounded_swapWeight i k).mpr hk
    have hk_ij := (isNBounded_swapWeight j _).mpr hk_i
    have hk_iji := (isNBounded_swapWeight i _).mpr hk_ij
    have hk_j := (isNBounded_swapWeight j k).mpr hk
    have hk_ji := (isNBounded_swapWeight i _).mpr hk_j
    have hwt : swapWeight j (swapWeight i (swapWeight j k)) =
        swapWeight i (swapWeight j (swapWeight i k)) := swapWeight_braid k hij
    have hfm : (phiTruncFunctor hqg m n).map (eqToHom (congrArg (dotTruncObj m n) hwt)) =
        eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) :=
      map_eqToHom' (phiTruncFunctor hqg m n) _
    have hrel := repTensorBraidAdj_braid_rel hq hv (fun x ↦ (k x).toNat)
      (fun x ↦ by have := hk x; omega) i j hij
    have hmap_of : ∀ (w : GlWeight m) (hw : IsNBounded n w) (p : Fin (m - 1)),
        (phiTruncFunctor hqg m n).map (braidGenT v p w) =
          (eqToIso (phiTruncFunctor_obj_eq hqg hw)).hom ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (w x).toNat) p).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight p w))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight p w).mpr hw))).inv := by
      intro w hw p
      have h1 := congrArg (fun f ↦
        (eqToIso (phiTruncFunctor_obj_eq hqg hw)).hom ≫ f ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight p w))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight p w).mpr hw))).inv)
        (phiTruncFunctor_map_braidGenT hqg v p w hw)
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1
    have hnat_eq : ∀ {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) (p : Fin (m - 1)),
        (eqToIso (congrArg (fundTensorObj hq' n) h)).inv ≫
          (repTensorBraidAdj hqg v n w₁ p).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (fun z ↦ swapNatWeight z p) h))).hom =
          (repTensorBraidAdj hqg v n w₂ p).hom := fun h p ↦ by subst h; simp
    simp only [CategoryTheory.Functor.map_comp, hfm, hmap_of k hk i,
      hmap_of (swapWeight i k) hk_i j,
      hmap_of (swapWeight j (swapWeight i k)) hk_ij i,
      hmap_of k hk j, hmap_of (swapWeight j k) hk_j i,
      hmap_of (swapWeight i (swapWeight j k)) hk_ji j,
      Category.assoc, Iso.inv_hom_id_assoc]
    -- Push the `toNat_swapWeight` isomorphisms to the right on both sides using `hnat_eq`
    have hL :
        (repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) i).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight i k x).toNat) j).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight j (swapWeight i k)))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight j (swapWeight i k) x).toNat) i).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n)
            (toNat_swapWeight i (swapWeight j (swapWeight i k))))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_iji)).inv =
        ((repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) i).hom ≫
          (repTensorBraidAdj hqg v n (swapNatWeight (fun x ↦ (k x).toNat) i) j).hom ≫
          (repTensorBraidAdj hqg v n
            (swapNatWeight (swapNatWeight (fun x ↦ (k x).toNat) i) j) i).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (by
            rw [toNat_swapWeight, toNat_swapWeight, toNat_swapWeight]))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_iji)).inv := by
      have h1 := hnat_eq (toNat_swapWeight i k) j
      have h2 := hnat_eq (show (fun x ↦ (swapWeight j (swapWeight i k) x).toNat) =
          swapNatWeight (swapNatWeight (fun x ↦ (k x).toNat) i) j by
            rw [toNat_swapWeight, toNat_swapWeight]) i
      rw [← h1, ← h2]
      simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc]
    have hR :
        (repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) j).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight j k))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight j k x).toNat) i).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i (swapWeight j k)))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight i (swapWeight j k) x).toNat) j).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n)
            (toNat_swapWeight j (swapWeight i (swapWeight j k))))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight j _).mpr hk_ji))).inv ≫
          eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) =
        ((repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) j).hom ≫
          (repTensorBraidAdj hqg v n (swapNatWeight (fun x ↦ (k x).toNat) j) i).hom ≫
          (repTensorBraidAdj hqg v n
            (swapNatWeight (swapNatWeight (fun x ↦ (k x).toNat) j) i) j).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (by
            rw [toNat_swapWeight, toNat_swapWeight, toNat_swapWeight]))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight j _).mpr hk_ji))).inv ≫
          eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) := by
      have h1 := hnat_eq (toNat_swapWeight j k) i
      have h2 := hnat_eq (show (fun x ↦ (swapWeight i (swapWeight j k) x).toNat) =
          swapNatWeight (swapNatWeight (fun x ↦ (k x).toNat) j) i by
            rw [toNat_swapWeight, toNat_swapWeight]) j
      rw [← h1, ← h2]
      simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc]
    congr 1
    rw [hL, hR, hrel]
    simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
  · exact (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).trans
      (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).symm

/-- **Lemma 6.1.2 (`le:braid`, part 3 — distant commutation)**:
$T_j T_i \mathbf{1}_{\underline{k}} = T_i T_j \mathbf{1}_{\underline{k}}$ whenever
$i + 2 \le j$. -/
theorem braidGenT_comm [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) (v : Kˣ)
    {m n : ℕ} {i j : Fin (m - 1)} (hij : i.1 + 2 ≤ j.1) (k : GlWeight m) :
    braidGenT (u := u) v (n := n) i k ≫ braidGenT v j (swapWeight i k) =
      braidGenT v j k ≫ braidGenT v i (swapWeight j k) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_comm k hij)) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  by_cases hk : IsNBounded n k
  · have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
    apply (phiTruncFunctor hqg m n).map_injective
    have hk_i := (isNBounded_swapWeight i k).mpr hk
    have hk_ij := (isNBounded_swapWeight j _).mpr hk_i
    have hk_j := (isNBounded_swapWeight j k).mpr hk
    have hk_ji := (isNBounded_swapWeight i _).mpr hk_j
    have hwt : swapWeight i (swapWeight j k) = swapWeight j (swapWeight i k) :=
      swapWeight_comm k hij
    have hfm : (phiTruncFunctor hqg m n).map (eqToHom (congrArg (dotTruncObj m n) hwt)) =
        eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) :=
      map_eqToHom' (phiTruncFunctor hqg m n) _
    have hrel := repTensorBraidAdj_comm hqg v n (fun x ↦ (k x).toNat) i j hij
    have hmap_of : ∀ (w : GlWeight m) (hw : IsNBounded n w) (p : Fin (m - 1)),
        (phiTruncFunctor hqg m n).map (braidGenT v p w) =
          (eqToIso (phiTruncFunctor_obj_eq hqg hw)).hom ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (w x).toNat) p).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight p w))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight p w).mpr hw))).inv := by
      intro w hw p
      have h1 := congrArg (fun f ↦
        (eqToIso (phiTruncFunctor_obj_eq hqg hw)).hom ≫ f ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight p w))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg ((isNBounded_swapWeight p w).mpr hw))).inv)
        (phiTruncFunctor_map_braidGenT hqg v p w hw)
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1
    have hnat_eq : ∀ {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) (p : Fin (m - 1)),
        (eqToIso (congrArg (fundTensorObj hq' n) h)).inv ≫
          (repTensorBraidAdj hqg v n w₁ p).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (congrArg (fun z ↦ swapNatWeight z p) h))).hom =
          (repTensorBraidAdj hqg v n w₂ p).hom := fun h p ↦ by subst h; simp
    simp only [CategoryTheory.Functor.map_comp, hfm, hmap_of k hk i,
      hmap_of (swapWeight i k) hk_i j,
      hmap_of k hk j, hmap_of (swapWeight j k) hk_j i, Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    have h1 := hnat_eq (toNat_swapWeight i k) j
    have h2 := hnat_eq (toNat_swapWeight j k) i
    have hL :
        (repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) i).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight i k x).toNat) j).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight j (swapWeight i k)))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_ij)).inv =
        ((repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) i).hom ≫
          (repTensorBraidAdj hqg v n (swapNatWeight (fun x ↦ (k x).toNat) i) j).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (by
            rw [toNat_swapWeight, toNat_swapWeight]))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_ij)).inv := by
      rw [← h1]
      simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
    have hR :
        (repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) j).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight j k))).inv ≫
          (repTensorBraidAdj hqg v n (fun x ↦ (swapWeight j k x).toNat) i).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i (swapWeight j k)))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_ji)).inv ≫
          eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) =
        ((repTensorBraidAdj hqg v n (fun x ↦ (k x).toNat) j).hom ≫
          (repTensorBraidAdj hqg v n (swapNatWeight (fun x ↦ (k x).toNat) j) i).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (by
            rw [toNat_swapWeight, toNat_swapWeight]))).inv ≫
          (eqToIso (phiTruncFunctor_obj_eq hqg hk_ji)).inv ≫
          eqToHom (congrArg (phiTruncFunctor hqg m n).obj (congrArg (dotTruncObj m n) hwt)) := by
      rw [← h2]
      simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
    rw [hL, hR, hrel]
    simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
  · exact (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).trans
      (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).symm

end DotPhiBraidRel

end Papers.arxiv_1210_6437

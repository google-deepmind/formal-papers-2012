/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotStandardBraid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 6.1.2 (`le:braid`): Braid Group Relations in $\dot{U}^n(\mathfrak{gl}_m)$

Proves the three-strand Yang–Baxter equation for `fundBraid`, the braid and distant-commutation
relations for `repTensorBraid`, and pulls them back via `phiTruncFunctor_faithful` and
`phiTruncFunctor_map_bijective_of_weightSum_eq` to prove **Lemma 6.1.2 (`le:braid`)**:
`isIso_braidGenT`, `braidGenT_braid_rel`, and `braidGenT_comm`.

Lemma 6.1.2 makes the products $T_w$ along reduced words well defined (`BraidingDotWord`) and
invertible, so that the braiding of $\dot{U}^n(\mathfrak{gl}_\bullet)$ in Theorems 6.1.4 and 6.2.1
is an isomorphism satisfying the hexagon identities.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotPhiBraidRel

open DotUqGlTrunc

variable {K : Type u} [Field K]

/-! ### Lemma 6.1.2 (`le:braid`): Invertibility, Braid Relation, and Distant Commutation -/

private theorem swapNatWeight_eq_left {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (hx : x.val = i.val) : swapNatWeight k i x = k ⟨i.val + 1, by omega⟩ := by
  simp [swapNatWeight_apply, hx]

private theorem swapNatWeight_eq_right {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (hx : x.val = i.val + 1) : swapNatWeight k i x = k ⟨i.val, by omega⟩ := by
  simp [swapNatWeight_apply, hx]

private theorem swapNatWeight_eq_other {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) {x : Fin m}
    (h0 : x.val ≠ i.val) (h1 : x.val ≠ i.val + 1) : swapNatWeight k i x = k x := by
  simp [swapNatWeight_apply, h0, h1]

/-- The braid relation for transpositions of adjacent entries of a tuple of labels:
$s_j s_i s_j = s_i s_j s_i$ for $j = i + 1$. -/
theorem swapNatWeight_braid {m : ℕ} (k : Fin m → ℕ) {i j : Fin (m - 1)}
    (hij : i.val + 1 = j.val) :
    swapNatWeight (swapNatWeight (swapNatWeight k j) i) j =
      swapNatWeight (swapNatWeight (swapNatWeight k i) j) i := by
  ext x
  by_cases h0 : x.val = i.val
  · rw [swapNatWeight_eq_other _ j (by omega) (by omega),
      swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_left _ j (by dsimp only; omega),
      swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_left _ j (by dsimp only; omega),
      swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
  · by_cases h1 : x.val = i.val + 1
    · rw [swapNatWeight_eq_left _ j (by omega),
        swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_right _ j rfl,
        swapNatWeight_eq_right _ i h1,
        swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_left _ i rfl]
      exact congrArg k (Fin.ext (by dsimp only; omega))
    · by_cases h2 : x.val = i.val + 2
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

/-- Transpositions of adjacent entries of a tuple of labels at distant positions commute:
$s_i s_j = s_j s_i$ for $i + 2 \le j$. -/
theorem swapNatWeight_comm {m : ℕ} (k : Fin m → ℕ) {i j : Fin (m - 1)}
    (hij : i.val + 2 ≤ j.val) :
    swapNatWeight (swapNatWeight k j) i = swapNatWeight (swapNatWeight k i) j := by
  ext x
  by_cases h0 : x.val = i.val
  · rw [swapNatWeight_eq_left _ i h0,
      swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
      swapNatWeight_eq_other _ j (by omega) (by omega),
      swapNatWeight_eq_left _ i h0]
  · by_cases h1 : x.val = i.val + 1
    · rw [swapNatWeight_eq_right _ i h1,
        swapNatWeight_eq_other _ j (by dsimp only; omega) (by dsimp only; omega),
        swapNatWeight_eq_other _ j (by omega) (by omega),
        swapNatWeight_eq_right _ i h1]
    · by_cases h2 : x.val = j.val
      · rw [swapNatWeight_eq_other _ i h0 h1,
          swapNatWeight_eq_left _ j h2,
          swapNatWeight_eq_left _ j h2,
          swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
      · by_cases h3 : x.val = j.val + 1
        · rw [swapNatWeight_eq_other _ i h0 h1,
            swapNatWeight_eq_right _ j h3,
            swapNatWeight_eq_right _ j h3,
            swapNatWeight_eq_other _ i (by dsimp only; omega) (by dsimp only; omega)]
        · rw [swapNatWeight_eq_other _ i h0 h1, swapNatWeight_eq_other _ j h2 h3,
            swapNatWeight_eq_other _ j h2 h3, swapNatWeight_eq_other _ i h0 h1]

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
  monoidal

/-- Three-strand Yang–Baxter equation for `fundBraid` on `fundObj a ⊗ (fundObj b ⊗ fundObj c)`
for all $0 \le a, b, c \le n$ (when $q$ is transcendental and $v^n = q$). -/
theorem fundBraid_yang_baxter [CharZero K] {q : K} (hq : Transcendental ℚ q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) {a b c : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (_hc : c ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    ((α_ (fundObj K q n a) (fundObj K q n b) (fundObj K q n c)).inv ≫
        ((fundBraid hqg v n a b).hom ▷ fundObj K q n c) ≫
        (α_ (fundObj K q n b) (fundObj K q n a) (fundObj K q n c)).hom) ≫
      (fundObj K q n b ◁ (fundBraid hqg v n a c).hom) ≫
      ((α_ (fundObj K q n b) (fundObj K q n c) (fundObj K q n a)).inv ≫
        ((fundBraid hqg v n b c).hom ▷ fundObj K q n a) ≫
        (α_ (fundObj K q n c) (fundObj K q n b) (fundObj K q n a)).hom) =
    (fundObj K q n a ◁ (fundBraid hqg v n b c).hom) ≫
      ((α_ (fundObj K q n a) (fundObj K q n c) (fundObj K q n b)).inv ≫
        ((fundBraid hqg v n a c).hom ▷ fundObj K q n b) ≫
        (α_ (fundObj K q n c) (fundObj K q n a) (fundObj K q n b)).hom) ≫
      (fundObj K q n c ◁ (fundBraid hqg v n a b).hom) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  -- Naturality of `fundTensorBraid` on `![a, b]` against `![c]` with morphism `fundBraid a b`
  have hab : ∀ j : Fin 2, (![a, b] : Fin 2 → ℕ) j ≤ n := by
    intro j; fin_cases j <;> simpa
  have hba : ∀ j : Fin 2, (![b, a] : Fin 2 → ℕ) j ≤ n := by
    intro j; fin_cases j <;> simpa
  let ft2 (x y : ℕ) : fundTensorObj K q n ![x, y] ≅ fundObj K q n x ⊗ fundObj K q n y :=
    Iso.refl (fundObj K q n x) ⊗ᵢ ρ_ (fundObj K q n y)
  let ft1 : fundTensorObj K q n ![c] ≅ fundObj K q n c := ρ_ (fundObj K q n c)
  let f : fundTensorObj K q n ![a, b] ⟶ fundTensorObj K q n ![b, a] :=
    (ft2 a b).hom ≫ (fundBraid hqg v n a b).hom ≫ (ft2 b a).inv
  have hnat := fundTensorBraid_natural_left hq hv hab hba f ![c]
  -- Evaluate `fundTensorBraid ![x, y] ![c]` explicitly using `fundTensorBraid_succ_hom`
  have hTB : ∀ x y : ℕ,
      (ft2 x y ⊗ᵢ ft1).inv ≫
        (fundTensorBraid hqg v n ![x, y] ![c]).hom ≫
        (ft1 ⊗ᵢ ft2 x y).hom =
      (α_ (fundObj K q n x) (fundObj K q n y) (fundObj K q n c)).hom ≫
        (fundObj K q n x ◁ (fundBraid hqg v n y c).hom) ≫
        (α_ (fundObj K q n x) (fundObj K q n c) (fundObj K q n y)).inv ≫
        ((fundBraid hqg v n x c).hom ▷ fundObj K q n y) ≫
        (α_ (fundObj K q n c) (fundObj K q n x) (fundObj K q n y)).hom := by
    intro x y
    rw [fundTensorBraid_succ_hom hqg, fundTensorBraid_succ_hom hqg, fundTensorBraid_zero_hom hqg,
      fundTensorBraidOne_succ_hom hqg, fundTensorBraidOne_zero_hom hqg,
      fundTensorBraidOne_succ_hom hqg, fundTensorBraidOne_zero_hom hqg]
    dsimp only [ft2, ft1, tensorIso, Iso.refl, fundTensorObj]
    simp only [Matrix.cons_val_zero, id_tensorHom]
    exact monoidal_two_by_one_braid (fundObj K q n x) (fundObj K q n y) (fundObj K q n c)
      (fundBraid hqg v n y c).hom (fundBraid hqg v n x c).hom
  have hnat' := congrArg (fun g ↦
    (ft2 a b ⊗ᵢ ft1).inv ≫ g ≫ (ft1 ⊗ᵢ ft2 b a).hom) hnat
  have hLHS :
      (ft2 a b ⊗ᵢ ft1).inv ≫
        (f ▷ fundTensorObj K q n ![c]) ≫ (fundTensorBraid hqg v n ![b, a] ![c]).hom ≫
        (ft1 ⊗ᵢ ft2 b a).hom =
      ((fundBraid hqg v n a b).hom ▷ fundObj K q n c) ≫
        (α_ (fundObj K q n b) (fundObj K q n a) (fundObj K q n c)).hom ≫
        (fundObj K q n b ◁ (fundBraid hqg v n a c).hom) ≫
        (α_ (fundObj K q n b) (fundObj K q n c) (fundObj K q n a)).inv ≫
        ((fundBraid hqg v n b c).hom ▷ fundObj K q n a) ≫
        (α_ (fundObj K q n c) (fundObj K q n b) (fundObj K q n a)).hom := by
    rw [← hTB b a]
    simp only [f, tensorIso_inv, tensorIso_hom, ← tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc,
      Category.id_comp, Category.comp_id]
  have hRHS :
      (ft2 a b ⊗ᵢ ft1).inv ≫
        (fundTensorBraid hqg v n ![a, b] ![c]).hom ≫
        (fundTensorObj K q n ![c] ◁ f) ≫
        (ft1 ⊗ᵢ ft2 b a).hom =
      (α_ (fundObj K q n a) (fundObj K q n b) (fundObj K q n c)).hom ≫
        (fundObj K q n a ◁ (fundBraid hqg v n b c).hom) ≫
        (α_ (fundObj K q n a) (fundObj K q n c) (fundObj K q n b)).inv ≫
        ((fundBraid hqg v n a c).hom ▷ fundObj K q n b) ≫
        (α_ (fundObj K q n c) (fundObj K q n a) (fundObj K q n b)).hom ≫
        (fundObj K q n c ◁ (fundBraid hqg v n a b).hom) := by
    have hpull :
        (fundTensorObj K q n ![c] ◁ f) ≫ (ft1 ⊗ᵢ ft2 b a).hom =
        (ft1 ⊗ᵢ ft2 a b).hom ≫ (fundObj K q n c ◁ (fundBraid hqg v n a b).hom) := by
      simp only [f, tensorIso_hom, ← id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        Category.assoc, Iso.inv_hom_id]
    rw [hpull, ← Category.assoc (fundTensorBraid _ _ _ _ _).hom,
      ← Category.assoc (ft2 a b ⊗ᵢ ft1).inv, hTB a b]
    simp only [Category.assoc]
  simp only [Category.assoc] at hnat'
  rw [hLHS, hRHS] at hnat'
  have hpre := congrArg ((α_ (fundObj K q n a) (fundObj K q n b) (fundObj K q n c)).inv ≫ ·) hnat'
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hpre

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
  calc _ = 𝟙 _ ⊗≫ (((α_ A B C').inv ≫ (bAB ▷ C') ≫ (α_ B A C').hom) ≫ (B ◁ bAC) ≫
        ((α_ B C' A).inv ≫ (bBC ▷ A) ≫ (α_ C' B A).hom)) ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [hyb]
      monoidal

private theorem monoidal_comm_whiskerRight {C : Type*} [Category* C] [MonoidalCategory C]
    (A B T T' : C) (bAB : A ⊗ B ⟶ B ⊗ A) (g : T ⟶ T') :
    ((α_ A B T).inv ≫ (bAB ▷ T) ≫ (α_ B A T).hom) ≫ (B ◁ (A ◁ g)) =
    (A ◁ (B ◁ g)) ≫ ((α_ A B T').inv ≫ (bAB ▷ T') ≫ (α_ B A T').hom) := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- A three-strand braiding on a tuple in `finCons` form: the braiding of the second and third
strands, as a whiskering of `fundBraid`. -/
private theorem repTensorBraid_cons_one {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n : ℕ) {m : ℕ} (a b c : ℕ) (t : Fin m → ℕ) (h : 1 < m + 3 - 1) :
    repTensorBraid hq v n ⟨1, h⟩ (finCons a (finCons b (finCons c t)))
        (finCons a (finCons c (finCons b t))) =
      fundObj K q n a ◁ ((α_ _ _ _).inv ≫
        (fundBraid hq v n b c).hom ▷ fundTensorObj K q n t ≫ (α_ _ _ _).hom) := by
  rw [repTensorBraid_cons_succ]
  exact congrArg (_ ◁ ·) (repTensorBraid_cons_zero hq v n b c t (by omega))

private theorem whiskerLeft_comp₃ {C : Type*} [Category* C] [MonoidalCategory C] (A : C)
    {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    A ◁ (f ≫ g ≫ h) = A ◁ f ≫ A ◁ g ≫ A ◁ h := by
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]

private theorem repTensorBraid_braid_rel_aux [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (i : ℕ) :
    ∀ {m : ℕ} (hi : i + 1 < m - 1) {k l₁ l₂ l l₁' l₂' : Fin m → ℕ} (_hk : ∀ x, k x ≤ n)
      (_h₁ : l₁ = swapNatWeight k ⟨i, by omega⟩) (_h₂ : l₂ = swapNatWeight l₁ ⟨i + 1, hi⟩)
      (_h : l = swapNatWeight l₂ ⟨i, by omega⟩) (_h₁' : l₁' = swapNatWeight k ⟨i + 1, hi⟩)
      (_h₂' : l₂' = swapNatWeight l₁' ⟨i, by omega⟩),
      repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i, by omega⟩ k l₁ ≫
          repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i + 1, hi⟩ l₁ l₂ ≫
          repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i, by omega⟩ l₂ l =
        repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i + 1, hi⟩ k l₁' ≫
          repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i, by omega⟩ l₁'
            l₂' ≫
          repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n ⟨i + 1, hi⟩ l₂'
            l := by
  induction i with
  | zero =>
    intro m hi k l₁ l₂ l l₁' l₂' hk h₁ h₂ h h₁' h₂'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    rw [swapNatWeight_cons_zero] at h₁
    subst h₁
    rw [swapNatWeight_cons_succ, swapNatWeight_cons_zero] at h₂ h₁'
    subst h₂ h₁'
    rw [swapNatWeight_cons_zero] at h h₂'
    subst h h₂'
    rw [repTensorBraid_cons_zero, repTensorBraid_cons_one, repTensorBraid_cons_zero,
      repTensorBraid_cons_one, repTensorBraid_cons_zero, repTensorBraid_cons_one]
    dsimp only [fundTensorObj_finCons]
    exact monoidal_yb_whiskerRight _ _ _ _ _ _ _
      (fundBraid_yang_baxter hq hv (hk 0) (hk 1) (hk 2))
  | succ p ih =>
    intro m hi k l₁ l₂ l l₁' l₂' hk h₁ h₂ h h₁' h₂'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    rw [swapNatWeight_cons_succ] at h₁ h₁'
    subst h₁ h₁'
    rw [swapNatWeight_cons_succ] at h₂ h₂'
    subst h₂ h₂'
    rw [swapNatWeight_cons_succ] at h
    subst h
    have e := ih (m := m + 1) (by omega) (fun x ↦ hk x.succ) (k := t) rfl rfl rfl rfl rfl
    rw [repTensorBraid_cons_succ, repTensorBraid_cons_succ, repTensorBraid_cons_succ,
      repTensorBraid_cons_succ, repTensorBraid_cons_succ, repTensorBraid_cons_succ]
    exact (whiskerLeft_comp₃ _ _ _ _).symm.trans
      ((congrArg (_ ◁ ·) e).trans (whiskerLeft_comp₃ _ _ _ _))

/-- **Braid relation** for the braidings of adjacent strands of a tensor product of fundamental
representations (`arXiv:1210.6437v4`, Lemma 6.1.2 `le:braid`): $T_i T_j T_i = T_j T_i T_j$ for
$j = i + 1$, as morphisms from $\underline{k}$ to an arbitrary tuple $\underline{l}$. It is the
Yang–Baxter equation `fundBraid_yang_baxter` on the strands $i, i + 1, i + 2$. -/
theorem repTensorBraid_braid_rel [CharZero K] {q : K} (hq : Transcendental ℚ q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) {m : ℕ} (i j : Fin (m - 1))
    (hij : i.val + 1 = j.val) {k l₁ l₂ l₁' l₂' : Fin m → ℕ} (l : Fin m → ℕ) (hk : ∀ x, k x ≤ n)
    (h₁ : l₁ = swapNatWeight k i) (h₂ : l₂ = swapNatWeight l₁ j)
    (h₁' : l₁' = swapNatWeight k j) (h₂' : l₂' = swapNatWeight l₁' i) :
    repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n i k l₁ ≫
        repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n j l₁ l₂ ≫
        repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n i l₂ l =
      repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n j k l₁' ≫
        repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n i l₁' l₂' ≫
        repTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n j l₂' l := by
  by_cases h : l = swapNatWeight l₂ i
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain rfl : i + 1 = j := hij
    exact repTensorBraid_braid_rel_aux hq hv i hj hk h₁ h₂ h h₁' h₂'
  · rw [repTensorBraid_eq_zero _ v n i h, repTensorBraid_eq_zero _ v n j (k := l₂') (l := l)
      (by rwa [h₂', h₁', swapNatWeight_braid k hij, ← h₁, ← h₂])]
    simp only [Limits.comp_zero]

private theorem repTensorBraid_comm_aux {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n i : ℕ) :
    ∀ {m : ℕ} (j : ℕ) (hj : j < m - 1) (hij : i + 2 ≤ j) {k l₁ l l₁' : Fin m → ℕ}
      (_h₁ : l₁ = swapNatWeight k ⟨i, by omega⟩) (_h : l = swapNatWeight l₁ ⟨j, hj⟩)
      (_h₁' : l₁' = swapNatWeight k ⟨j, hj⟩),
      repTensorBraid hq v n ⟨i, by omega⟩ k l₁ ≫ repTensorBraid hq v n ⟨j, hj⟩ l₁ l =
        repTensorBraid hq v n ⟨j, hj⟩ k l₁' ≫ repTensorBraid hq v n ⟨i, by omega⟩ l₁' l := by
  induction i with
  | zero =>
    intro m j hj hij k l₁ l l₁' h₁ h h₁'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r', j = r' + 1 + 1 := ⟨j - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    rw [swapNatWeight_cons_zero] at h₁
    subst h₁
    rw [swapNatWeight_cons_succ, swapNatWeight_cons_succ] at h h₁'
    subst h h₁'
    rw [repTensorBraid_cons_zero, repTensorBraid_cons_zero, repTensorBraid_cons_succ,
      repTensorBraid_cons_succ, repTensorBraid_cons_succ, repTensorBraid_cons_succ]
    exact monoidal_comm_whiskerRight _ _ _ _ _ _
  | succ p ih =>
    intro m j hj hij k l₁ l l₁' h₁ h h₁'
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r', j = r' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    rw [swapNatWeight_cons_succ] at h₁ h₁'
    subst h₁ h₁'
    rw [swapNatWeight_cons_succ] at h
    subst h
    have e := ih (m := m + 1) r (by omega) (by omega) (k := t) rfl rfl rfl
    rw [repTensorBraid_cons_succ, repTensorBraid_cons_succ, repTensorBraid_cons_succ,
      repTensorBraid_cons_succ]
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (_ ◁ ·) e).trans (MonoidalCategory.whiskerLeft_comp _ _ _))

/-- **Distant commutation** for the braidings of adjacent strands of a tensor product of
fundamental representations (`arXiv:1210.6437v4`, Lemma 6.1.2 `le:braid`): $T_j T_i = T_i T_j$
for $i + 2 \le j$, as morphisms from $\underline{k}$ to an arbitrary tuple $\underline{l}$. -/
theorem repTensorBraid_comm {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) {m : ℕ}
    (i j : Fin (m - 1)) (hij : i.val + 2 ≤ j.val) {k l₁ l₁' : Fin m → ℕ} (l : Fin m → ℕ)
    (h₁ : l₁ = swapNatWeight k i) (h₁' : l₁' = swapNatWeight k j) :
    repTensorBraid hq v n i k l₁ ≫ repTensorBraid hq v n j l₁ l =
      repTensorBraid hq v n j k l₁' ≫ repTensorBraid hq v n i l₁' l := by
  by_cases h : l = swapNatWeight l₁ j
  · exact repTensorBraid_comm_aux hq v n i.val j.val j.isLt hij h₁ h h₁'
  · rw [repTensorBraid_eq_zero hq v n j h, repTensorBraid_eq_zero hq v n i (k := l₁') (l := l)
      (by rwa [h₁', swapNatWeight_comm k hij, ← h₁])]
    simp only [Limits.comp_zero]

/-- **Lemma 6.1.2 (`le:braid`, part 1)**: for transcendental $q$, the component
$T_i \mathbf{1}_{\underline{k}} : \underline{k} \to s_i \underline{k}$ is an isomorphism in
$\dot{U}^n(\mathfrak{gl}_m)$. Its inverse is the preimage under $\Phi_m^n$ of the inverse
$R$-matrix braiding of the strands $i, i + 1$. -/
theorem isIso_braidGenT [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) {k l : GlWeight m} (hl : l = swapWeight i k) :
    IsIso (braidGenT (q := q) v (n := n) i k l) := by
  subst hl
  have hqg := isGenericQuantumParameter_of_transcendental hq
  have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
  have hmap := phiTruncFunctor_map_braidGenT hqg v (n := n) i k (swapWeight i k)
  obtain ⟨r, hr, hr'⟩ := (isIso_repTensorBraid hqg v n i (weightLabel_swapWeight n i k)).out
  obtain ⟨g, hg⟩ := (phiTruncFunctor_map_bijective_of_weightSum_eq hq m n
    (X := dotTruncObj m n (swapWeight i k)) (Y := dotTruncObj m n k)
    (Or.inl (weightSum_swapWeight i k))).right r
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (phiTruncFunctor hqg m n).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hmap, hg]
    exact hr
  · apply (phiTruncFunctor hqg m n).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, hmap, hg]
    exact hr'

/-- **Lemma 6.1.2 (`le:braid`, part 2, braid relation)**:
$T_i T_j T_i \mathbf{1}_{\underline{k}} = T_j T_i T_j \mathbf{1}_{\underline{k}}$ whenever
$i + 1 = j$, as morphisms from $\underline{k}$ to an arbitrary weight $\underline{l}$. The
relation is detected by the faithful functor $\Phi_m^n$, which sends $T_i$ to the $R$-matrix
braiding of the strands $i, i + 1$ (`phiTruncFunctor_map_braidGenT`), where it is the
Yang–Baxter equation. -/
theorem braidGenT_braid_rel [CharZero K] {q : K} (hq : Transcendental ℚ q)
    {v : Kˣ} {m n : ℕ} (hv : (v : K) ^ n = q)
    {i j : Fin (m - 1)} (hij : i.val + 1 = j.val) {k a b c d : GlWeight m} (l : GlWeight m)
    (ha : a = swapWeight i k) (hb : b = swapWeight j a)
    (hc : c = swapWeight j k) (hd : d = swapWeight i c) :
    braidGenT (q := q) v (n := n) i k a ≫ braidGenT v j a b ≫ braidGenT v i b l =
      braidGenT v j k c ≫ braidGenT v i c d ≫ braidGenT v j d l := by
  subst ha hb hc hd
  by_cases hk : IsNBounded n k
  swap
  · exact (hom_eq_zero_of_not_isNBounded_left hk _).trans
      (hom_eq_zero_of_not_isNBounded_left hk _).symm
  have hqg := isGenericQuantumParameter_of_transcendental hq
  have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
  apply (phiTruncFunctor hqg m n).map_injective
  simp only [Functor.map_comp, phiTruncFunctor_map_braidGenT]
  exact repTensorBraid_braid_rel hq hv i j hij _
    (fun x ↦ by
      have := hk x
      have := congrFun (weightLabel_of_isNBounded hk) x
      omega)
    (weightLabel_swapWeight n i k) (weightLabel_swapWeight n j _)
    (weightLabel_swapWeight n j k) (weightLabel_swapWeight n i _)

/-- **Lemma 6.1.2 (`le:braid`, part 3, distant commutation)**:
$T_j T_i \mathbf{1}_{\underline{k}} = T_i T_j \mathbf{1}_{\underline{k}}$ whenever
$i + 2 \le j$, as morphisms from $\underline{k}$ to an arbitrary weight $\underline{l}$. The
relation is detected by the faithful functor $\Phi_m^n$, which sends $T_i$ to the $R$-matrix
braiding of the strands $i, i + 1$ (`phiTruncFunctor_map_braidGenT`). -/
theorem braidGenT_comm [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ)
    {m n : ℕ} {i j : Fin (m - 1)} (hij : i.val + 2 ≤ j.val) {k a b : GlWeight m}
    (l : GlWeight m) (ha : a = swapWeight i k) (hb : b = swapWeight j k) :
    braidGenT (q := q) v (n := n) i k a ≫ braidGenT v j a l =
      braidGenT v j k b ≫ braidGenT v i b l := by
  subst ha hb
  have hqg := isGenericQuantumParameter_of_transcendental hq
  have : (phiTruncFunctor hqg m n).Faithful := phiTruncFunctor_faithful hq m n
  apply (phiTruncFunctor hqg m n).map_injective
  simp only [Functor.map_comp, phiTruncFunctor_map_braidGenT]
  exact repTensorBraid_comm hqg v n i j hij _ (weightLabel_swapWeight n i k)
    (weightLabel_swapWeight n j k)

end DotPhiBraidRel

end Papers.arxiv_1210_6437

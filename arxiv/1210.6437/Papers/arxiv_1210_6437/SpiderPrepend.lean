/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.PsiFunctor
public import Papers.arxiv_1210_6437.SpiderTagIso

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-Nested Weight Prepending and Ladder Extension Functors

Provides the cast-free right-nested weight concatenation `finPrepend` / `glPrepend`, the
associativity isomorphism `spiderUpTensorPrependIso` (and its naturality with respect to left
ladder rungs), and the ladder extension functors `ladderCons`, `ladderExtendRight`, and
`ladderExtendLeft` together with their compatibility with `ladderToSpider`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. `natToGlWeight`, `glCons`, `finPrepend`, and `spiderUpTensorPrependIso` -/

section Prepend

variable {K : Type u} [Field K] {q : K}

/-- Cast a `ℕ`-valued weight tuple to a `GlWeight` via `Int.ofNat` so that
`(natToGlWeight k j).toNat` is definitionally `k j`. -/
@[expose] def natToGlWeight {m : ℕ} (k : Fin m → ℕ) : GlWeight m :=
  fun j ↦ Int.ofNat (k j)

theorem isNBounded_natToGlWeight {m n : ℕ} {k : Fin m → ℕ} (hk : ∀ j, k j ≤ n) :
    IsNBounded n (natToGlWeight k) := fun j ↦
  ⟨Int.natCast_nonneg (k j), Int.ofNat_le.mpr (hk j)⟩

/-- Cast `spiderUpTensor` along an equality of lengths and pointwise equal entries. -/
theorem spiderUpTensorCast {n m m' : ℕ} (hm : m = m') (k : Fin m → ℕ) (k' : Fin m' → ℕ)
    (hk : ∀ i : Fin m, k i = k' ⟨i.val, hm ▸ i.isLt⟩) :
    spiderUpTensor K q n k = spiderUpTensor K q n k' := by
  subst hm
  congr 1
  funext i
  exact hk i

/-- Definitional `Fin.cons` for `GlWeight`. -/
@[expose] def glCons {m : ℕ} (a : ℤ) (t : GlWeight m) : GlWeight (m + 1)
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => t ⟨j, Nat.lt_of_succ_lt_succ hj⟩

@[simp] theorem glCons_zero {m : ℕ} (a : ℤ) (t : GlWeight m) : glCons a t 0 = a := rfl
@[simp] theorem glCons_succ {m : ℕ} (a : ℤ) (t : GlWeight m) (j : Fin m) :
    glCons a t j.succ = t j := rfl

theorem toNat_glCons {m : ℕ} (a : ℤ) (t : GlWeight m) :
    (fun j : Fin (m + 1) ↦ (glCons a t j).toNat) = finCons a.toNat (fun j ↦ (t j).toNat) := by
  ext ⟨j, hj⟩; cases j <;> rfl

theorem natToGlWeight_finCons {m : ℕ} (a : ℕ) (t : Fin m → ℕ) :
    natToGlWeight (finCons a t) = glCons (Int.ofNat a) (natToGlWeight t) := by
  ext ⟨j, hj⟩; cases j <;> rfl

theorem isNBounded_glCons {m n : ℕ} {a : ℤ} {t : GlWeight m}
    (ha : 0 ≤ a ∧ a ≤ n) (ht : IsNBounded n t) : IsNBounded n (glCons a t) := by
  rintro ⟨j, hj⟩; cases j with
  | zero => exact ha
  | succ j' => exact ht ⟨j', Nat.lt_of_succ_lt_succ hj⟩

/-- Prepend a length-`m₁` weight `k` in front of a length-`m₂` weight `l` into `Fin (m₂ + m₁)`.
Because `Nat.add` recurses on its second argument, `spiderUpTensor (finPrepend k l)` unfolds
definitionally on `m₁ = 0` and `m₁ = m₁' + 1` with zero casts. -/
@[expose] def finPrepend : ∀ {m₁ m₂ : ℕ}, (Fin m₁ → ℕ) → (Fin m₂ → ℕ) → (Fin (m₂ + m₁) → ℕ)
  | 0, _, _, l => l
  | _ + 1, _, k, l => finCons (k 0) (finPrepend (fun j ↦ k j.succ) l)

/-- Prepend a `GlWeight m₁` in front of a `GlWeight m₂` into `GlWeight (m₂ + m₁)`. -/
@[expose] def glPrepend : ∀ {m₁ m₂ : ℕ}, GlWeight m₁ → GlWeight m₂ → GlWeight (m₂ + m₁)
  | 0, _, _, l => l
  | _ + 1, _, k, l => glCons (k 0) (glPrepend (fun j ↦ k j.succ) l)

theorem natToGlWeight_finPrepend :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      natToGlWeight (finPrepend k l) = glPrepend (natToGlWeight k) (natToGlWeight l)
  | 0, _, _, _ => rfl
  | _ + 1, _, k, l => by
    simp only [finPrepend, glPrepend, natToGlWeight_finCons]
    congr 1
    exact natToGlWeight_finPrepend (fun j ↦ k j.succ) l

theorem toNat_glPrepend :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂),
      (fun j : Fin (m₂ + m₁) ↦ (glPrepend k l j).toNat) =
        finPrepend (fun j ↦ (k j).toNat) (fun j ↦ (l j).toNat)
  | 0, _, _, _ => rfl
  | _ + 1, _, k, l => by
    -- Unfold `glPrepend`/`finPrepend` and reassociate `Fin (m₂ + (m₁ + 1))` to `((m₂ + m₁) + 1)`.
    change (fun j ↦ (glCons (k 0) (glPrepend (fun i ↦ k i.succ) l) j).toNat) =
      finCons (k 0).toNat (finPrepend (fun i ↦ (k i.succ).toNat) (fun j ↦ (l j).toNat))
    rw [toNat_glCons, toNat_glPrepend (fun i ↦ k i.succ) l]

theorem isNBounded_glPrepend :
    ∀ {m₁ m₂ n : ℕ} {k : GlWeight m₁} {l : GlWeight m₂},
      IsNBounded n k → IsNBounded n l → IsNBounded n (glPrepend k l)
  | 0, _, _, _, _, _, hl => hl
  | _ + 1, _, _, _, _, hk, hl =>
    isNBounded_glCons (hk 0) (isNBounded_glPrepend (fun j ↦ hk j.succ) hl)

theorem finPrepend_le :
    ∀ {m₁ m₂ n : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ},
      (∀ i, k i ≤ n) → (∀ j, l j ≤ n) → ∀ i, finPrepend k l i ≤ n
  | 0, _, _, _, _, _, hl => hl
  | _ + 1, _, _, _, _, hk, hl => by
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact hk 0
    | succ i' => exact finPrepend_le (fun j ↦ hk j.succ) hl ⟨i', Nat.lt_of_succ_lt_succ hi⟩

theorem sum_finPrepend :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      ∑ i : Fin (m₂ + m₁), finPrepend k l i = (∑ i : Fin m₁, k i) + ∑ j : Fin m₂, l j
  | 0, _, _, _ => by simp [finPrepend]
  | m₁ + 1, m₂, k, l => by
    -- Unfold `finPrepend` and reassociate `Fin (m₂ + (m₁ + 1))` as `Fin ((m₂ + m₁) + 1)`.
    change ∑ i : Fin ((m₂ + m₁) + 1), finCons (k 0) (finPrepend (fun j ↦ k j.succ) l) i = _
    rw [Fin.sum_univ_succ (n := m₂ + m₁), Fin.sum_univ_succ (n := m₁)]
    simp only [finCons_zero, finCons_succ]
    rw [sum_finPrepend (fun j ↦ k j.succ) l, Nat.add_assoc]

theorem finPrepend_finCons {m₁ m₂ : ℕ} (a : ℕ) (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) :
    finPrepend (finCons a k) l = finCons a (finPrepend k l) := rfl

/-- Cast-free associativity isomorphism
`spiderUpTensor (finPrepend k l) ≅ spiderUpTensor k ⊗ spiderUpTensor l`. -/
@[expose]
def spiderUpTensorPrependIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend k l) ≅
        spiderUpTensor K q n k ⊗ spiderUpTensor K q n l
  | 0, _, _, l => (λ_ (spiderUpTensor K q n l)).symm
  | m₁ + 1, _, k, l =>
    (Iso.refl (Spider.strandObj K q n (k 0) .up) ⊗ᵢ
      spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l) ≪≫
    (α_ (Spider.strandObj K q n (k 0) .up)
      (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
      (spiderUpTensor K q n l)).symm

theorem spiderUpTensorPrependIso_zero_hom {n m₂ : ℕ} (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).hom = (λ_ (spiderUpTensor K q n l)).inv := rfl

theorem spiderUpTensorPrependIso_zero_inv {n m₂ : ℕ} (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).inv = (λ_ (spiderUpTensor K q n l)).hom := rfl

theorem spiderUpTensorPrependIso_succ_hom {n m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).hom =
      (Spider.strandObj K q n (k 0) .up ◁
        (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (Spider.strandObj K q n (k 0) .up)
        (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
        (spiderUpTensor K q n l)).inv := by
  -- Unfold `spiderUpTensorPrependIso` (`Iso.trans` / `tensorIso` / `Iso.refl`) to `𝟙 _ ⊗ₘ _`.
  change (𝟙 _ ⊗ₘ (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫ _ = _
  rw [MonoidalCategory.id_tensorHom]; rfl

theorem spiderUpTensorPrependIso_succ_inv {n m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).inv =
      (α_ (Spider.strandObj K q n (k 0) .up)
        (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
        (spiderUpTensor K q n l)).hom ≫
      (Spider.strandObj K q n (k 0) .up ◁
        (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).inv) := by
  -- Unfold `spiderUpTensorPrependIso` (`Iso.trans` / `tensorIso` / `Iso.refl`) to `𝟙 _ ⊗ₘ _`.
  change _ ≫ (𝟙 _ ⊗ₘ (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).inv) = _
  rw [MonoidalCategory.id_tensorHom]; rfl

theorem finPrepend_natWeightAddR_left :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (p : Fin (m₁ - 1)) (r : ℕ),
      natWeightAddR (finPrepend k l) ⟨p.val, by omega⟩ r = finPrepend (natWeightAddR k p r) l
  | 0, _, _, _, p, _ => Fin.elim0 p
  | 1, _, _, _, p, _ => Fin.elim0 p
  | _ + 2, _, _, _, ⟨0, _⟩, _ => rfl
  | _ + 2, _, k, l, ⟨i + 1, hi⟩, r => by
    simp only [finPrepend, natWeightAddR]
    congr 1
    exact finPrepend_natWeightAddR_left (fun j ↦ k j.succ) l ⟨i, by omega⟩ r

theorem finPrepend_natWeightSubR_left :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (p : Fin (m₁ - 1)) (r : ℕ),
      natWeightSubR (finPrepend k l) ⟨p.val, by omega⟩ r = finPrepend (natWeightSubR k p r) l
  | 0, _, _, _, p, _ => Fin.elim0 p
  | 1, _, _, _, p, _ => Fin.elim0 p
  | _ + 2, _, _, _, ⟨0, _⟩, _ => rfl
  | _ + 2, _, k, l, ⟨i + 1, hi⟩, r => by
    simp only [finPrepend, natWeightSubR]
    congr 1
    exact finPrepend_natWeightSubR_left (fun j ↦ k j.succ) l ⟨i, by omega⟩ r

private theorem spiderUpTensorPrependIso_cons_hom {n m₁ m₂ : ℕ} (a : ℕ)
    (t : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n (finCons a t) l).hom =
      (Spider.strandObj K q n a .up ◁ (spiderUpTensorPrependIso K q n t l).hom) ≫
      (α_ (Spider.strandObj K q n a .up) (spiderUpTensor K q n t) (spiderUpTensor K q n l)).inv :=
  spiderUpTensorPrependIso_succ_hom (finCons a t) l

/-- Naturality of `spiderUpTensorPrependIso` with respect to a raising rung on the left block. -/
theorem spiderUpTensorPrependIso_natural_left_F {n : ℕ} {m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (p : Fin (m₁ - 1)) (r : ℕ),
      spiderTensorLadderF K q n (finPrepend k l) ⟨p.val, by omega⟩ r ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (finPrepend_natWeightAddR_left k l p r))).hom ≫
        (spiderUpTensorPrependIso K q n (natWeightAddR k p r) l).hom =
      (spiderUpTensorPrependIso K q n k l).hom ≫
        (spiderTensorLadderF K q n k p r ▷ spiderUpTensor K q n l) := by
  induction m₁ with
  | zero => intro _ _ p _; exact Fin.elim0 p
  | succ m₁ ih =>
    cases m₁ with
    | zero => intro _ _ p _; exact Fin.elim0 p
    | succ m₁' =>
      intro k l ⟨p, hp⟩ r
      have hk : k = finCons (k 0) (finCons (k 1) (fun j : Fin m₁' ↦ k j.succ.succ)) := by
        ext ⟨j, hj⟩
        cases j with
        | zero => rfl
        | succ j' => cases j' with | zero => rfl | succ j'' => rfl
      cases p with
      | zero =>
        generalize ha : k 0 = a
        generalize hb : k 1 = b
        generalize hk2 : (fun j : Fin m₁' ↦ k j.succ.succ) = k2
        rw [ha, hb, hk2] at hk
        subst hk
        let S0 := Spider.strandObj K q n a .up
        let S1 := Spider.strandObj K q n b .up
        let S0' := Spider.strandObj K q n (a + r) .up
        let S1' := Spider.strandObj K q n (b - r) .up
        let T2 := spiderUpTensor K q n k2
        let L := spiderUpTensor K q n l
        let e2 := spiderUpTensorPrependIso K q n k2 l
        let f : S0 ⊗ S1 ⟶ S0' ⊗ S1' := Spider.ladderF K q n a b r
        dsimp only [finPrepend, natWeightAddR, finCons_zero, finCons_one, finCons_succ]
        rw [spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom,
          spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom]
        -- Unfold `spiderTensorLadderF` / `eqToIso` and fold local `S0`..`f` abbreviations.
        change ((α_ S0 S1 (spiderUpTensor K q n (finPrepend k2 l))).inv ≫
            (f ▷ spiderUpTensor K q n (finPrepend k2 l)) ≫
            (α_ S0' S1' (spiderUpTensor K q n (finPrepend k2 l))).hom) ≫
          (𝟙 (S0' ⊗ (S1' ⊗ spiderUpTensor K q n (finPrepend k2 l)))) ≫
          ((S0' ◁ ((S1' ◁ e2.hom) ≫ (α_ S1' T2 L).inv)) ≫ (α_ S0' (S1' ⊗ T2) L).inv) =
          ((S0 ◁ ((S1 ◁ e2.hom) ≫ (α_ S1 T2 L).inv)) ≫ (α_ S0 (S1 ⊗ T2) L).inv) ≫
          (((α_ S0 S1 T2).inv ≫ (f ▷ T2) ≫ (α_ S0' S1' T2).hom) ▷ L)
        rw [Category.id_comp]
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        have hn1 : (α_ S0' S1' (spiderUpTensor K q n (finPrepend k2 l))).hom ≫
            (S0' ◁ (S1' ◁ e2.hom)) =
            ((S0' ⊗ S1') ◁ e2.hom) ≫ (α_ S0' S1' (T2 ⊗ L)).hom :=
          (associator_naturality_right S0' S1' e2.hom).symm
        have hn2 : (f ▷ spiderUpTensor K q n (finPrepend k2 l)) ≫ ((S0' ⊗ S1') ◁ e2.hom) =
            ((S0 ⊗ S1) ◁ e2.hom) ≫ (f ▷ (T2 ⊗ L)) :=
          (MonoidalCategory.whisker_exchange f e2.hom).symm
        have hn3 : (α_ S0 S1 (spiderUpTensor K q n (finPrepend k2 l))).inv ≫
            ((S0 ⊗ S1) ◁ e2.hom) =
            (S0 ◁ (S1 ◁ e2.hom)) ≫ (α_ S0 S1 (T2 ⊗ L)).inv :=
          (associator_inv_naturality_right S0 S1 e2.hom).symm
        rw [← Category.assoc (α_ S0' S1' _).hom, hn1, Category.assoc,
          ← Category.assoc (f ▷ _), hn2, Category.assoc,
          ← Category.assoc (α_ S0 S1 _).inv, hn3, Category.assoc]
        congr 1
        have hnat : (f ▷ (T2 ⊗ L)) ≫ (α_ (S0' ⊗ S1') T2 L).inv =
            (α_ (S0 ⊗ S1) T2 L).inv ≫ ((f ▷ T2) ▷ L) :=
          associator_inv_naturality_left f T2 L
        have hp1 : (α_ S0' S1' (T2 ⊗ L)).hom ≫ (S0' ◁ (α_ S1' T2 L).inv) ≫
            (α_ S0' (S1' ⊗ T2) L).inv =
            (α_ (S0' ⊗ S1') T2 L).inv ≫ ((α_ S0' S1' T2).hom ▷ L) := by monoidal
        have hp2 : (α_ S0 S1 (T2 ⊗ L)).inv ≫ (α_ (S0 ⊗ S1) T2 L).inv =
            (S0 ◁ (α_ S1 T2 L).inv) ≫ (α_ S0 (S1 ⊗ T2) L).inv ≫ ((α_ S0 S1 T2).inv ▷ L) := by
          monoidal
        rw [hp1, ← Category.assoc (f ▷ (T2 ⊗ L)), hnat, Category.assoc,
          ← Category.assoc (α_ S0 S1 (T2 ⊗ L)).inv, hp2, Category.assoc, Category.assoc]
      | succ i =>
        have hk' : k = finCons (k 0) (fun j : Fin (m₁' + 1) ↦ k j.succ) := by
          ext ⟨j, hj⟩; cases j <;> rfl
        generalize ha : k 0 = a
        generalize hk1 : (fun j : Fin (m₁' + 1) ↦ k j.succ) = k1
        rw [ha, hk1] at hk'
        subst hk'
        have ih' := ih k1 l ⟨i, by omega⟩ r
        dsimp only [finPrepend, natWeightAddR, spiderTensorLadderF]
        rw [spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom]
        -- Align `eqToIso (congrArg (spiderUpTensor _) _)` with `congrArg (finCons a)` on LHS.
        change (Spider.strandObj K q n a .up ◁
              spiderTensorLadderF K q n (finPrepend k1 l) ⟨i, by omega⟩ r) ≫
            (eqToIso (congrArg (spiderUpTensor K q n)
              (congrArg (finCons a) (finPrepend_natWeightAddR_left k1 l ⟨i, by omega⟩ r)))).hom ≫
            ((Spider.strandObj K q n a .up ◁
              (spiderUpTensorPrependIso K q n (natWeightAddR k1 ⟨i, by omega⟩ r) l).hom) ≫
              (α_ (Spider.strandObj K q n a .up)
                (spiderUpTensor K q n (natWeightAddR k1 ⟨i, by omega⟩ r))
                (spiderUpTensor K q n l)).inv) =
          ((Spider.strandObj K q n a .up ◁ (spiderUpTensorPrependIso K q n k1 l).hom) ≫
            (α_ (Spider.strandObj K q n a .up) (spiderUpTensor K q n k1)
              (spiderUpTensor K q n l)).inv) ≫
            ((Spider.strandObj K q n a .up ◁
              spiderTensorLadderF K q n k1 ⟨i, by omega⟩ r) ▷ spiderUpTensor K q n l)
        rw [eqToIso_spiderUpTensor_cons a (finPrepend_natWeightAddR_left k1 l ⟨i, by omega⟩ r)]
        have hstep := congrArg (Spider.strandObj K q n a .up ◁ ·) ih'
        simp only [MonoidalCategory.whiskerLeft_comp] at hstep
        have hstep' := congrArg (· ≫ (α_ (Spider.strandObj K q n a .up)
          (spiderUpTensor K q n (natWeightAddR k1 ⟨i, by omega⟩ r))
          (spiderUpTensor K q n l)).inv) hstep
        simp only [Category.assoc, associator_inv_naturality_middle] at hstep'
        exact hstep'.trans (Category.assoc _ _ _).symm

/-- Naturality of `spiderUpTensorPrependIso` with respect to a lowering rung on the left block. -/
theorem spiderUpTensorPrependIso_natural_left_E {n : ℕ} {m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (p : Fin (m₁ - 1)) (r : ℕ),
      spiderTensorLadderE K q n (finPrepend k l) ⟨p.val, by omega⟩ r ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (finPrepend_natWeightSubR_left k l p r))).hom ≫
        (spiderUpTensorPrependIso K q n (natWeightSubR k p r) l).hom =
      (spiderUpTensorPrependIso K q n k l).hom ≫
        (spiderTensorLadderE K q n k p r ▷ spiderUpTensor K q n l) := by
  induction m₁ with
  | zero => intro _ _ p _; exact Fin.elim0 p
  | succ m₁ ih =>
    cases m₁ with
    | zero => intro _ _ p _; exact Fin.elim0 p
    | succ m₁' =>
      intro k l ⟨p, hp⟩ r
      have hk : k = finCons (k 0) (finCons (k 1) (fun j : Fin m₁' ↦ k j.succ.succ)) := by
        ext ⟨j, hj⟩
        cases j with
        | zero => rfl
        | succ j' => cases j' with | zero => rfl | succ j'' => rfl
      cases p with
      | zero =>
        generalize ha : k 0 = a
        generalize hb : k 1 = b
        generalize hk2 : (fun j : Fin m₁' ↦ k j.succ.succ) = k2
        rw [ha, hb, hk2] at hk
        subst hk
        let S0 := Spider.strandObj K q n a .up
        let S1 := Spider.strandObj K q n b .up
        let S0' := Spider.strandObj K q n (a - r) .up
        let S1' := Spider.strandObj K q n (b + r) .up
        let T2 := spiderUpTensor K q n k2
        let L := spiderUpTensor K q n l
        let e2 := spiderUpTensorPrependIso K q n k2 l
        let f : S0 ⊗ S1 ⟶ S0' ⊗ S1' := Spider.ladderE K q n a b r
        dsimp only [finPrepend, natWeightSubR, finCons_zero, finCons_one, finCons_succ]
        rw [spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom,
          spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom]
        -- Unfold `spiderTensorLadderE` / `eqToIso` and fold local `S0`..`f` abbreviations.
        change ((α_ S0 S1 (spiderUpTensor K q n (finPrepend k2 l))).inv ≫
            (f ▷ spiderUpTensor K q n (finPrepend k2 l)) ≫
            (α_ S0' S1' (spiderUpTensor K q n (finPrepend k2 l))).hom) ≫
          (𝟙 (S0' ⊗ (S1' ⊗ spiderUpTensor K q n (finPrepend k2 l)))) ≫
          ((S0' ◁ ((S1' ◁ e2.hom) ≫ (α_ S1' T2 L).inv)) ≫ (α_ S0' (S1' ⊗ T2) L).inv) =
          ((S0 ◁ ((S1 ◁ e2.hom) ≫ (α_ S1 T2 L).inv)) ≫ (α_ S0 (S1 ⊗ T2) L).inv) ≫
          (((α_ S0 S1 T2).inv ≫ (f ▷ T2) ≫ (α_ S0' S1' T2).hom) ▷ L)
        rw [Category.id_comp]
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
          Category.assoc]
        have hn1 : (α_ S0' S1' (spiderUpTensor K q n (finPrepend k2 l))).hom ≫
            (S0' ◁ (S1' ◁ e2.hom)) =
            ((S0' ⊗ S1') ◁ e2.hom) ≫ (α_ S0' S1' (T2 ⊗ L)).hom :=
          (associator_naturality_right S0' S1' e2.hom).symm
        have hn2 : (f ▷ spiderUpTensor K q n (finPrepend k2 l)) ≫ ((S0' ⊗ S1') ◁ e2.hom) =
            ((S0 ⊗ S1) ◁ e2.hom) ≫ (f ▷ (T2 ⊗ L)) :=
          (MonoidalCategory.whisker_exchange f e2.hom).symm
        have hn3 : (α_ S0 S1 (spiderUpTensor K q n (finPrepend k2 l))).inv ≫
            ((S0 ⊗ S1) ◁ e2.hom) =
            (S0 ◁ (S1 ◁ e2.hom)) ≫ (α_ S0 S1 (T2 ⊗ L)).inv :=
          (associator_inv_naturality_right S0 S1 e2.hom).symm
        rw [← Category.assoc (α_ S0' S1' _).hom, hn1, Category.assoc,
          ← Category.assoc (f ▷ _), hn2, Category.assoc,
          ← Category.assoc (α_ S0 S1 _).inv, hn3, Category.assoc]
        congr 1
        have hnat : (f ▷ (T2 ⊗ L)) ≫ (α_ (S0' ⊗ S1') T2 L).inv =
            (α_ (S0 ⊗ S1) T2 L).inv ≫ ((f ▷ T2) ▷ L) :=
          associator_inv_naturality_left f T2 L
        have hp1 : (α_ S0' S1' (T2 ⊗ L)).hom ≫ (S0' ◁ (α_ S1' T2 L).inv) ≫
            (α_ S0' (S1' ⊗ T2) L).inv =
            (α_ (S0' ⊗ S1') T2 L).inv ≫ ((α_ S0' S1' T2).hom ▷ L) := by monoidal
        have hp2 : (α_ S0 S1 (T2 ⊗ L)).inv ≫ (α_ (S0 ⊗ S1) T2 L).inv =
            (S0 ◁ (α_ S1 T2 L).inv) ≫ (α_ S0 (S1 ⊗ T2) L).inv ≫ ((α_ S0 S1 T2).inv ▷ L) := by
          monoidal
        rw [hp1, ← Category.assoc (f ▷ (T2 ⊗ L)), hnat, Category.assoc,
          ← Category.assoc (α_ S0 S1 (T2 ⊗ L)).inv, hp2, Category.assoc, Category.assoc]
      | succ i =>
        have hk' : k = finCons (k 0) (fun j : Fin (m₁' + 1) ↦ k j.succ) := by
          ext ⟨j, hj⟩; cases j <;> rfl
        generalize ha : k 0 = a
        generalize hk1 : (fun j : Fin (m₁' + 1) ↦ k j.succ) = k1
        rw [ha, hk1] at hk'
        subst hk'
        have ih' := ih k1 l ⟨i, by omega⟩ r
        dsimp only [finPrepend, natWeightSubR, spiderTensorLadderE]
        rw [spiderUpTensorPrependIso_cons_hom, spiderUpTensorPrependIso_cons_hom]
        -- Align `eqToIso (congrArg (spiderUpTensor _) _)` with `congrArg (finCons a)` on LHS.
        change (Spider.strandObj K q n a .up ◁
              spiderTensorLadderE K q n (finPrepend k1 l) ⟨i, by omega⟩ r) ≫
            (eqToIso (congrArg (spiderUpTensor K q n)
              (congrArg (finCons a) (finPrepend_natWeightSubR_left k1 l ⟨i, by omega⟩ r)))).hom ≫
            ((Spider.strandObj K q n a .up ◁
              (spiderUpTensorPrependIso K q n (natWeightSubR k1 ⟨i, by omega⟩ r) l).hom) ≫
              (α_ (Spider.strandObj K q n a .up)
                (spiderUpTensor K q n (natWeightSubR k1 ⟨i, by omega⟩ r))
                (spiderUpTensor K q n l)).inv) =
          ((Spider.strandObj K q n a .up ◁ (spiderUpTensorPrependIso K q n k1 l).hom) ≫
            (α_ (Spider.strandObj K q n a .up) (spiderUpTensor K q n k1)
              (spiderUpTensor K q n l)).inv) ≫
            ((Spider.strandObj K q n a .up ◁
              spiderTensorLadderE K q n k1 ⟨i, by omega⟩ r) ▷ spiderUpTensor K q n l)
        rw [eqToIso_spiderUpTensor_cons a (finPrepend_natWeightSubR_left k1 l ⟨i, by omega⟩ r)]
        have hstep := congrArg (Spider.strandObj K q n a .up ◁ ·) ih'
        simp only [MonoidalCategory.whiskerLeft_comp] at hstep
        have hstep' := congrArg (· ≫ (α_ (Spider.strandObj K q n a .up)
          (spiderUpTensor K q n (natWeightSubR k1 ⟨i, by omega⟩ r))
          (spiderUpTensor K q n l)).inv) hstep
        simp only [Category.assoc, associator_inv_naturality_middle] at hstep'
        exact hstep'.trans (Category.assoc _ _ _).symm

end Prepend

/-! ### 2. Ladder Extension Functors (`ladderCons`, `ladderExtendRight`, `ladderExtendLeft`) -/

section LadderExtend

variable (K : Type u) [Field K]

theorem glCons_add_simpleRoot {m : ℕ} (a : ℤ) (k : GlWeight m)
    (i : Fin (m - 1)) (r : ℕ) :
    glCons a k + r • simpleRoot (⟨i.val + 1, by omega⟩ : Fin (m + 1 - 1)) =
      glCons a (k + r • simpleRoot i) := by
  ext ⟨j, hj⟩
  rw [add_nsmul_simpleRoot_apply]
  cases j with
  | zero => simp [glCons]
  | succ j' =>
    simp only [glCons]
    rw [add_nsmul_simpleRoot_apply]
    have h1 : (⟨j' + 1, hj⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ ↔
        (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m) = ⟨i.val, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    have h2 : (⟨j' + 1, hj⟩ : Fin (m + 1)) = ⟨i.val + 1 + 1, by omega⟩ ↔
        (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    split_ifs with c1 c2 c3 c4 <;> simp_all

theorem glCons_sub_simpleRoot {m : ℕ} (a : ℤ) (k : GlWeight m)
    (i : Fin (m - 1)) (r : ℕ) :
    glCons a k - r • simpleRoot (⟨i.val + 1, by omega⟩ : Fin (m + 1 - 1)) =
      glCons a (k - r • simpleRoot i) := by
  ext ⟨j, hj⟩
  rw [sub_nsmul_simpleRoot_apply]
  cases j with
  | zero => simp [glCons]
  | succ j' =>
    simp only [glCons]
    rw [sub_nsmul_simpleRoot_apply]
    have h1 : (⟨j' + 1, hj⟩ : Fin (m + 1)) = ⟨i.val + 1, by omega⟩ ↔
        (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m) = ⟨i.val, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    have h2 : (⟨j' + 1, hj⟩ : Fin (m + 1)) = ⟨i.val + 1 + 1, by omega⟩ ↔
        (⟨j', Nat.lt_of_succ_lt_succ hj⟩ : Fin m) = ⟨i.val + 1, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    split_ifs with c1 c2 c3 c4 <;> simp_all

theorem glPrepend_add_simpleRoot_left {m₁ m₂ : ℕ} :
    ∀ (k : GlWeight m₁) (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ),
      glPrepend k l + r • simpleRoot (⟨i.val, by omega⟩ : Fin (m₂ + m₁ - 1)) =
        glPrepend (k + r • simpleRoot i) l := by
  induction m₁ with
  | zero => intro _ _ i _; exact Fin.elim0 i
  | succ m₁ ih =>
    cases m₁ with
    | zero => intro _ _ i _; exact Fin.elim0 i
    | succ m₁' =>
      intro k l ⟨i, hi⟩ r
      cases i with
      | zero =>
        ext ⟨j, hj⟩
        rw [add_nsmul_simpleRoot_apply]
        cases j with
        | zero =>
          simp only [↓reduceIte]
          -- Unfold `glPrepend` on index `0` and normalize `⟨0, hj⟩` to `0`.
          change glPrepend k l 0 + r = (k + r • simpleRoot ⟨0, hi⟩) 0
          rw [add_nsmul_simpleRoot_apply]; simp [glPrepend]
        | succ j' =>
          cases j' with
          | zero =>
            have h0 : ¬ ((⟨1, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0, by omega⟩) := fun h ↦ by cases h
            have h1 : (⟨1, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0 + 1, by omega⟩ := rfl
            simp only [h0, h1, ↓reduceIte]
            -- Unfold `glPrepend` on index `1` and normalize `⟨1, hj⟩` to `1`.
            change glPrepend k l 1 - r = (k + r • simpleRoot ⟨0, hi⟩) 1
            rw [add_nsmul_simpleRoot_apply]
            have h1' : (1 : Fin (m₁' + 2)) = ⟨0 + 1, by omega⟩ := by ext; simp
            simp only [h1', ↓reduceIte]; rfl
          | succ j'' =>
            have h0 : ¬ ((⟨j'' + 2, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0, by omega⟩) := fun h ↦ by
              cases h
            have h1 : ¬ ((⟨j'' + 2, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0 + 1, by omega⟩) := fun h ↦ by
              cases h
            simp only [h0, h1, ↓reduceIte]
            have hrest : (fun t : Fin m₁' ↦
                (k + r • simpleRoot (⟨0, hi⟩ : Fin (m₁' + 2 - 1))) t.succ.succ) =
                fun t : Fin m₁' ↦ k t.succ.succ := by
              ext t; rw [add_nsmul_simpleRoot_apply]
              have c1 : ¬ (t.succ.succ = ⟨0, by omega⟩) := by
                intro h; have := congrArg Fin.val h; simp at this
              have c2 : ¬ (t.succ.succ = ⟨0 + 1, by omega⟩) := by
                intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
              simp only [c1, c2, ↓reduceIte]
            -- Unfold `glPrepend` twice on `⟨j'' + 2, hj⟩` to the tail `glPrepend` at `j''`.
            change glPrepend (fun t : Fin m₁' ↦ k t.succ.succ) l ⟨j'', by omega⟩ =
              glPrepend (fun t : Fin m₁' ↦ (k + r • simpleRoot ⟨0, hi⟩) t.succ.succ) l
                ⟨j'', by omega⟩
            rw [hrest]
      | succ i' =>
        have h0 : (k + r • simpleRoot (⟨i' + 1, hi⟩ : Fin (m₁' + 2 - 1))) 0 = k 0 := by
          rw [add_nsmul_simpleRoot_apply]
          have c1 : ¬ ((0 : Fin (m₁' + 2)) = ⟨i' + 1, by omega⟩) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have c2 : ¬ ((0 : Fin (m₁' + 2)) = ⟨i' + 1 + 1, by omega⟩) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [c1, c2, ↓reduceIte]
        have htail : (fun j : Fin (m₁' + 1) ↦
            (k + r • simpleRoot (⟨i' + 1, hi⟩ : Fin (m₁' + 2 - 1))) j.succ) =
            (fun j : Fin (m₁' + 1) ↦ k j.succ) +
              r • simpleRoot (⟨i', by omega⟩ : Fin (m₁' + 1 - 1)) := by
          ext j; rw [add_nsmul_simpleRoot_apply, add_nsmul_simpleRoot_apply]
          have c1 : j.succ = ⟨i' + 1, by omega⟩ ↔ j = ⟨i', by omega⟩ := by
            simp only [Fin.ext_iff, Fin.val_succ]; omega
          have c2 : j.succ = ⟨i' + 1 + 1, by omega⟩ ↔ j = ⟨i' + 1, by omega⟩ := by
            simp only [Fin.ext_iff, Fin.val_succ]; omega
          split_ifs <;> simp_all
        -- Unfold `glPrepend` on both sides as `glCons (k 0) (glPrepend _ l)`.
        change glCons (k 0) (glPrepend (fun j ↦ k j.succ) l) +
            r • simpleRoot (⟨i' + 1, by omega⟩ : Fin ((m₂ + (m₁' + 1)) + 1 - 1)) =
          glCons ((k + r • simpleRoot ⟨i' + 1, hi⟩) 0)
            (glPrepend (fun j ↦ (k + r • simpleRoot ⟨i' + 1, hi⟩) j.succ) l)
        rw [h0, htail, ← ih (fun j ↦ k j.succ) l ⟨i', by omega⟩ r]
        exact glCons_add_simpleRoot (k 0) (glPrepend (fun j ↦ k j.succ) l) ⟨i', by omega⟩ r

theorem glPrepend_sub_simpleRoot_left {m₁ m₂ : ℕ} :
    ∀ (k : GlWeight m₁) (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ),
      glPrepend k l - r • simpleRoot (⟨i.val, by omega⟩ : Fin (m₂ + m₁ - 1)) =
        glPrepend (k - r • simpleRoot i) l := by
  induction m₁ with
  | zero => intro _ _ i _; exact Fin.elim0 i
  | succ m₁ ih =>
    cases m₁ with
    | zero => intro _ _ i _; exact Fin.elim0 i
    | succ m₁' =>
      intro k l ⟨i, hi⟩ r
      cases i with
      | zero =>
        ext ⟨j, hj⟩
        rw [sub_nsmul_simpleRoot_apply]
        cases j with
        | zero =>
          simp only [↓reduceIte]
          -- Unfold `glPrepend` on index `0` and normalize `⟨0, hj⟩` to `0`.
          change glPrepend k l 0 - r = (k - r • simpleRoot ⟨0, hi⟩) 0
          rw [sub_nsmul_simpleRoot_apply]; simp [glPrepend]
        | succ j' =>
          cases j' with
          | zero =>
            have h0 : ¬ ((⟨1, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0, by omega⟩) := fun h ↦ by cases h
            have h1 : (⟨1, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0 + 1, by omega⟩ := rfl
            simp only [h0, h1, ↓reduceIte]
            -- Unfold `glPrepend` on index `1` and normalize `⟨1, hj⟩` to `1`.
            change glPrepend k l 1 + r = (k - r • simpleRoot ⟨0, hi⟩) 1
            rw [sub_nsmul_simpleRoot_apply]
            have h1' : (1 : Fin (m₁' + 2)) = ⟨0 + 1, by omega⟩ := by ext; simp
            simp only [h1', ↓reduceIte]; rfl
          | succ j'' =>
            have h0 : ¬ ((⟨j'' + 2, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0, by omega⟩) := fun h ↦ by
              cases h
            have h1 : ¬ ((⟨j'' + 2, hj⟩ : Fin (m₂ + (m₁' + 2))) = ⟨0 + 1, by omega⟩) := fun h ↦ by
              cases h
            simp only [h0, h1, ↓reduceIte]
            have hrest : (fun t : Fin m₁' ↦
                (k - r • simpleRoot (⟨0, hi⟩ : Fin (m₁' + 2 - 1))) t.succ.succ) =
                fun t : Fin m₁' ↦ k t.succ.succ := by
              ext t; rw [sub_nsmul_simpleRoot_apply]
              have c1 : ¬ (t.succ.succ = ⟨0, by omega⟩) := by
                intro h; have := congrArg Fin.val h; simp at this
              have c2 : ¬ (t.succ.succ = ⟨0 + 1, by omega⟩) := by
                intro h; have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
              simp only [c1, c2, ↓reduceIte]
            -- Unfold `glPrepend` twice on `⟨j'' + 2, hj⟩` to the tail `glPrepend` at `j''`.
            change glPrepend (fun t : Fin m₁' ↦ k t.succ.succ) l ⟨j'', by omega⟩ =
              glPrepend (fun t : Fin m₁' ↦ (k - r • simpleRoot ⟨0, hi⟩) t.succ.succ) l
                ⟨j'', by omega⟩
            rw [hrest]
      | succ i' =>
        have h0 : (k - r • simpleRoot (⟨i' + 1, hi⟩ : Fin (m₁' + 2 - 1))) 0 = k 0 := by
          rw [sub_nsmul_simpleRoot_apply]
          have c1 : ¬ ((0 : Fin (m₁' + 2)) = ⟨i' + 1, by omega⟩) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have c2 : ¬ ((0 : Fin (m₁' + 2)) = ⟨i' + 1 + 1, by omega⟩) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [c1, c2, ↓reduceIte]
        have htail : (fun j : Fin (m₁' + 1) ↦
            (k - r • simpleRoot (⟨i' + 1, hi⟩ : Fin (m₁' + 2 - 1))) j.succ) =
            (fun j : Fin (m₁' + 1) ↦ k j.succ) -
              r • simpleRoot (⟨i', by omega⟩ : Fin (m₁' + 1 - 1)) := by
          ext j; rw [sub_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply]
          have c1 : j.succ = ⟨i' + 1, by omega⟩ ↔ j = ⟨i', by omega⟩ := by
            simp only [Fin.ext_iff, Fin.val_succ]; omega
          have c2 : j.succ = ⟨i' + 1 + 1, by omega⟩ ↔ j = ⟨i' + 1, by omega⟩ := by
            simp only [Fin.ext_iff, Fin.val_succ]; omega
          split_ifs <;> simp_all
        -- Unfold `glPrepend` on both sides as `glCons (k 0) (glPrepend _ l)`.
        change glCons (k 0) (glPrepend (fun j ↦ k j.succ) l) -
            r • simpleRoot (⟨i' + 1, by omega⟩ : Fin ((m₂ + (m₁' + 1)) + 1 - 1)) =
          glCons ((k - r • simpleRoot ⟨i' + 1, hi⟩) 0)
            (glPrepend (fun j ↦ (k - r • simpleRoot ⟨i' + 1, hi⟩) j.succ) l)
        rw [h0, htail, ← ih (fun j ↦ k j.succ) l ⟨i', by omega⟩ r]
        exact glCons_sub_simpleRoot (k 0) (glPrepend (fun j ↦ k j.succ) l) ⟨i', by omega⟩ r

/-- Functor prepending a single constant upright strand `a` on the left of `LadderCat K m n`. -/
@[expose]
def ladderCons {m n : ℕ} (a : ℕ) (ha : a ≤ n) : LadderCat K m n ⥤ LadderCat K (m + 1) n :=
  LadderCat.lift {
    obj := fun k hk ↦ LadderCat.ofWeight (glCons (Int.ofNat a) k)
      (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk)
    mapF := fun i r k hk hl ↦
      LadderCat.rungF ⟨i.val + 1, by omega⟩ r (glCons (Int.ofNat a) k)
        (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk)
        (isNBounded_of_eq (glCons_add_simpleRoot (Int.ofNat a) k i r)
          (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl)) ≫
      eqToHom (ladder_ofWeight_eq (glCons_add_simpleRoot (Int.ofNat a) k i r) _ _)
    mapE := fun i r k hk hl ↦
      LadderCat.rungE ⟨i.val + 1, by omega⟩ r (glCons (Int.ofNat a) k)
        (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk)
        (isNBounded_of_eq (glCons_sub_simpleRoot (Int.ofNat a) k i r)
          (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl)) ≫
      eqToHom (ladder_ofWeight_eq (glCons_sub_simpleRoot (Int.ofNat a) k i r) _ _)
  }

/-- Functor extending a ladder in `LadderCat K m₁ n` on the right by constant upright strands
`c`. -/
@[expose]
def ladderExtendRight {m₁ m₂ n : ℕ} (c : GlWeight m₂) (hc : IsNBounded n c) :
    LadderCat K m₁ n ⥤ LadderCat K (m₂ + m₁) n :=
  LadderCat.lift {
    obj := fun k hk ↦ LadderCat.ofWeight (glPrepend k c) (isNBounded_glPrepend hk hc)
    mapF := fun i r k hk hl ↦
      LadderCat.rungF ⟨i.val, by omega⟩ r (glPrepend k c) (isNBounded_glPrepend hk hc)
        (isNBounded_of_eq (glPrepend_add_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc)) ≫
      eqToHom (ladder_ofWeight_eq (glPrepend_add_simpleRoot_left k c i r) _ _)
    mapE := fun i r k hk hl ↦
      LadderCat.rungE ⟨i.val, by omega⟩ r (glPrepend k c) (isNBounded_glPrepend hk hc)
        (isNBounded_of_eq (glPrepend_sub_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc)) ≫
      eqToHom (ladder_ofWeight_eq (glPrepend_sub_simpleRoot_left k c i r) _ _)
  }

theorem ladderToSpider_cons_obj {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (X : LadderCat K m n) :
    (ladderToSpider K q (m + 1) n).obj ((ladderCons K a ha).obj X) =
      Spider.strandObj K q n a .up ⊗ (ladderToSpider K q m n).obj X :=
  congrArg (spiderUpTensor K q n) (toNat_glCons (Int.ofNat a) X.vertex.weight)

theorem ladderToSpider_obj_eq {q : K} {m n : ℕ} (X : LadderCat K m n) :
    (ladderToSpider K q m n).obj X = spiderUpTensor K q n (fun j ↦ (X.vertex.weight j).toNat) := rfl

/-- Left-whiskering an `eqToIso` homomorphism equals the `eqToIso` homomorphism of the
congruence equality. -/
theorem whiskerLeft_eqToIso_hom {C : Type*} [Category* C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ (eqToIso h).hom = (eqToIso (congrArg (X ⊗ ·) h)).hom := by
  subst h; simp

private theorem ladderToSpider_rungF_cod {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightAddR (fun j ↦ (k j).toNat) i r) =
      (ladderToSpider K q m n).obj ⟨⟨k + r • simpleRoot i, hl⟩⟩ :=
  congrArg (spiderUpTensor K q n) (toNat_add_nsmul_simpleRoot hk hl).symm

private theorem ladderToSpider_rungE_cod {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightSubR (fun j ↦ (k j).toNat) i r) =
      (ladderToSpider K q m n).obj ⟨⟨k - r • simpleRoot i, hl⟩⟩ :=
  congrArg (spiderUpTensor K q n) (toNat_sub_nsmul_simpleRoot hk hl).symm

/-- `ladderToSpider_map_rungF` restated with explicit `eqToIso` casts at source and target. -/
private theorem ladderToSpider_map_rungF_eqToIso {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ladderToSpider K q m n).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m n) ⟶ ⟨⟨k + r • simpleRoot i, hl⟩⟩) =
      (eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩)).hom ≫
      spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (ladderToSpider_rungF_cod K (q := q) i r k hk hl)).hom :=
  (ladderToSpider_map_rungF (K := K) (q := q) i r k hk hl).trans (Category.id_comp _).symm

/-- `ladderToSpider_map_rungE` restated with explicit `eqToIso` casts at source and target. -/
private theorem ladderToSpider_map_rungE_eqToIso {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ladderToSpider K q m n).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m n) ⟶ ⟨⟨k - r • simpleRoot i, hl⟩⟩) =
      (eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩)).hom ≫
      spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (ladderToSpider_rungE_cod K (q := q) i r k hk hl)).hom :=
  (ladderToSpider_map_rungE (K := K) (q := q) i r k hk hl).trans (Category.id_comp _).symm

private theorem ladderToSpider_cons_obj_raw {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (k : GlWeight m) (hk : IsNBounded n k) :
    (ladderToSpider K q (m + 1) n).obj ((ladderCons K a ha).obj ⟨⟨k, hk⟩⟩) =
      spiderUpTensor K q n (fun j ↦ (glCons (Int.ofNat a) k j).toNat) := rfl

private theorem ladderToSpider_cons_rungF_cod {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightAddR (fun j ↦ (glCons (Int.ofNat a) k j).toNat)
      ⟨i.val + 1, by omega⟩ r) =
    (ladderToSpider K q (m + 1) n).obj
      ((ladderCons K a ha).obj ⟨⟨k + r • simpleRoot i, hl⟩⟩) := by
  have h1 := toNat_add_nsmul_simpleRoot
    (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk)
    (isNBounded_of_eq (glCons_add_simpleRoot (Int.ofNat a) k i r)
      (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl))
  have h2 := congrArg (fun w j ↦ (w j).toNat) (glCons_add_simpleRoot (Int.ofNat a) k i r)
  exact congrArg (spiderUpTensor K q n) (h1.symm.trans h2)

private theorem ladderToSpider_cons_rungE_cod {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightSubR (fun j ↦ (glCons (Int.ofNat a) k j).toNat)
      ⟨i.val + 1, by omega⟩ r) =
    (ladderToSpider K q (m + 1) n).obj
      ((ladderCons K a ha).obj ⟨⟨k - r • simpleRoot i, hl⟩⟩) := by
  have h1 := toNat_sub_nsmul_simpleRoot
    (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk)
    (isNBounded_of_eq (glCons_sub_simpleRoot (Int.ofNat a) k i r)
      (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl))
  have h2 := congrArg (fun w j ↦ (w j).toNat) (glCons_sub_simpleRoot (Int.ofNat a) k i r)
  exact congrArg (spiderUpTensor K q n) (h1.symm.trans h2)

private theorem ladderToSpider_map_cons_rungF {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m n) ⟶ ⟨⟨k + r • simpleRoot i, hl⟩⟩)) =
      (eqToIso (ladderToSpider_cons_obj_raw K (q := q) a ha k hk)).hom ≫
      spiderTensorLadderF K q n (fun j ↦ (glCons (Int.ofNat a) k j).toNat)
        ⟨i.val + 1, by omega⟩ r ≫
      (eqToIso (ladderToSpider_cons_rungF_cod K (q := q) a ha i r k hk hl)).hom := by
  have hk' := isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk
  have hl' := isNBounded_of_eq (glCons_add_simpleRoot (Int.ofNat a) k i r)
    (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl)
  have h1 : (ladderCons K a ha).map (LadderCat.rungF i r k hk hl) =
      LadderCat.rungF ⟨i.val + 1, by omega⟩ r (glCons (Int.ofNat a) k) hk' hl' ≫
      eqToHom (ladder_ofWeight_eq (glCons_add_simpleRoot (Int.ofNat a) k i r) hl' _) :=
    LadderCat.lift_map_rungF _ i r k hk hl
  have h2 := (congrArg (ladderToSpider K q (m + 1) n).map h1).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  have h3 := h2.trans
    (congrArg (· ≫ _) (ladderToSpider_map_rungF_eqToIso (K := K) (q := q) _ _ _ hk' hl'))
  have h4 := h3.trans (congrArg (_ ≫ ·) (eqToHom_map (ladderToSpider K q (m + 1) n) _))
  exact h4.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans (ladderToSpider_rungF_cod K (q := q) _ _ _ hk' hl') _)))))

private theorem ladderToSpider_map_cons_rungE {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m n) ⟶ ⟨⟨k - r • simpleRoot i, hl⟩⟩)) =
      (eqToIso (ladderToSpider_cons_obj_raw K (q := q) a ha k hk)).hom ≫
      spiderTensorLadderE K q n (fun j ↦ (glCons (Int.ofNat a) k j).toNat)
        ⟨i.val + 1, by omega⟩ r ≫
      (eqToIso (ladderToSpider_cons_rungE_cod K (q := q) a ha i r k hk hl)).hom := by
  have hk' := isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk
  have hl' := isNBounded_of_eq (glCons_sub_simpleRoot (Int.ofNat a) k i r)
    (isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl)
  have h1 : (ladderCons K a ha).map (LadderCat.rungE i r k hk hl) =
      LadderCat.rungE ⟨i.val + 1, by omega⟩ r (glCons (Int.ofNat a) k) hk' hl' ≫
      eqToHom (ladder_ofWeight_eq (glCons_sub_simpleRoot (Int.ofNat a) k i r) hl' _) :=
    LadderCat.lift_map_rungE _ i r k hk hl
  have h2 := (congrArg (ladderToSpider K q (m + 1) n).map h1).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  have h3 := h2.trans
    (congrArg (· ≫ _) (ladderToSpider_map_rungE_eqToIso (K := K) (q := q) _ _ _ hk' hl'))
  have h4 := h3.trans (congrArg (_ ≫ ·) (eqToHom_map (ladderToSpider K q (m + 1) n) _))
  exact h4.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans (ladderToSpider_rungE_cod K (q := q) _ _ _ hk' hl') _)))))

private theorem spiderTensorLadderF_cons_nat {q : K} {m n : ℕ} (a : ℕ)
    (w : Fin (m + 1) → ℕ) (k : Fin m → ℕ) (hw : w = finCons a k)
    (i : Fin (m - 1)) (r : ℕ) :
    spiderTensorLadderF K q n w ⟨i.val + 1, by omega⟩ r =
      (eqToIso (congrArg (spiderUpTensor K q n) hw)).hom ≫
      (Spider.strandObj K q n a .up ◁ spiderTensorLadderF K q n k i r) ≫
      (eqToIso (by
        subst hw
        cases m with
        | zero => exact Fin.elim0 i
        | succ m' =>
          cases m' with
          | zero => exact Fin.elim0 i
          | succ m'' => rfl)).hom := by
  subst hw
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    cases m' with
    | zero => exact Fin.elim0 i
    | succ m'' =>
      simp only [spiderTensorLadderF, Nat.add_one_sub_one, eqToIso_refl, Iso.refl_hom,
        finCons_succ, eqToIso.hom, Category.id_comp]
      exact (Category.comp_id _).symm

private theorem spiderTensorLadderE_cons_nat {q : K} {m n : ℕ} (a : ℕ)
    (w : Fin (m + 1) → ℕ) (k : Fin m → ℕ) (hw : w = finCons a k)
    (i : Fin (m - 1)) (r : ℕ) :
    spiderTensorLadderE K q n w ⟨i.val + 1, by omega⟩ r =
      (eqToIso (congrArg (spiderUpTensor K q n) hw)).hom ≫
      (Spider.strandObj K q n a .up ◁ spiderTensorLadderE K q n k i r) ≫
      (eqToIso (by
        subst hw
        cases m with
        | zero => exact Fin.elim0 i
        | succ m' =>
          cases m' with
          | zero => exact Fin.elim0 i
          | succ m'' => rfl)).hom := by
  subst hw
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    cases m' with
    | zero => exact Fin.elim0 i
    | succ m'' =>
      simp only [spiderTensorLadderE, Nat.add_one_sub_one, eqToIso_refl, Iso.refl_hom,
        finCons_succ, eqToIso.hom, Category.id_comp]
      exact (Category.comp_id _).symm

/-- Compatibility of `ladderCons a` with `ladderToSpider`: it is literally `a⁺ ◁ ·`. -/
theorem ladderToSpider_map_cons {q : K} {m n : ℕ} (a : ℕ) (ha : a ≤ n)
    {X Y : LadderCat K m n} (E : X ⟶ Y) :
    (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map E) ≫
      (eqToIso (ladderToSpider_cons_obj K (q := q) a ha Y)).hom =
    (eqToIso (ladderToSpider_cons_obj K (q := q) a ha X)).hom ≫
      (Spider.strandObj K q n a .up ◁ (ladderToSpider K q m n).map E) := by
  let e : ∀ (Z : LadderCat K m n),
      (ladderToSpider K q (m + 1) n).obj ((ladderCons K a ha).obj Z) ⟶
        Spider.strandObj K q n a .up ⊗ (ladderToSpider K q m n).obj Z :=
    fun Z ↦ (eqToIso (ladderToSpider_cons_obj K (q := q) a ha Z)).hom
  have hpath : ∀ {A B : LadderVertex m n} (p : Quiver.Path A B),
      (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map
        (LadderCat.ofPath p : (⟨A⟩ : LadderCat K m n) ⟶ ⟨B⟩)) ≫ e ⟨B⟩ =
      e ⟨A⟩ ≫ (Spider.strandObj K q n a .up ◁
        (ladderToSpider K q m n).map (LadderCat.ofPath p)) := by
    intro A B p
    induction p with
    | nil =>
      have hnil : (LadderCat.ofPath Quiver.Path.nil : (⟨A⟩ : LadderCat K m n) ⟶ ⟨A⟩) =
          𝟙 (⟨A⟩ : LadderCat K m n) := rfl
      rw [hnil, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    | cons p ar ih =>
      rename_i B' C'
      have hcomp : (LadderCat.ofPath (p.cons ar) : (⟨A⟩ : LadderCat K m n) ⟶ ⟨C'⟩) =
          LadderCat.ofPath p ≫ LadderCat.ofPath (Quiver.Hom.toPath ar) := by
        -- Unfold `LadderCat.ofPath` and categorical composition `≫` as `ladderPathComp`.
        change Finsupp.single (p.cons ar) (1 : K) =
          ladderPathComp (Finsupp.single p 1) (Finsupp.single (Quiver.Hom.toPath ar) 1)
        rw [ladderPathComp_single, mul_one]; rfl
      rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have har : (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map
          (LadderCat.ofPath (Quiver.Hom.toPath ar) : (⟨B'⟩ : LadderCat K m n) ⟶ ⟨C'⟩)) ≫ e ⟨C'⟩ =
          e ⟨B'⟩ ≫ (Spider.strandObj K q n a .up ◁
            (ladderToSpider K q m n).map (LadderCat.ofPath (Quiver.Hom.toPath ar))) := by
        cases ar with
        | rungF i r k hk hl =>
          rw [ladderToSpider_map_cons_rungF, ladderToSpider_map_rungF_eqToIso,
            spiderTensorLadderF_cons_nat K a _ _ (toNat_glCons (Int.ofNat a) k) i r,
            MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
            whiskerLeft_eqToIso_hom, whiskerLeft_eqToIso_hom]
          simp only [e, Category.assoc, eqToIso.hom, eqToHom_trans_assoc, eqToHom_trans]
          exact congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
        | rungE i r k hk hl =>
          rw [ladderToSpider_map_cons_rungE, ladderToSpider_map_rungE_eqToIso,
            spiderTensorLadderE_cons_nat K a _ _ (toNat_glCons (Int.ofNat a) k) i r,
            MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
            whiskerLeft_eqToIso_hom, whiskerLeft_eqToIso_hom]
          simp only [e, Category.assoc, eqToIso.hom, eqToHom_trans_assoc, eqToHom_trans]
          exact congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))
      rw [har, ← Category.assoc, ih, Category.assoc]
  rcases X with ⟨A⟩; rcases Y with ⟨B⟩
  induction E using Finsupp.induction_linear with
  | zero =>
    have : (ladderCons (m := m) K a ha).Additive := LadderCat.lift_additive _
    -- Fold `e ⟨A⟩` / `e ⟨B⟩` and expose `(0 : _ ⟶ _)` in `LadderCat`.
    change (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map 0) ≫ e ⟨B⟩ =
      e ⟨A⟩ ≫ (_ ◁ (ladderToSpider K q m n).map 0)
    simp
  | add f g ihf ihg =>
    have : (ladderCons (m := m) K a ha).Additive := LadderCat.lift_additive _
    -- Fold `e ⟨A⟩` / `e ⟨B⟩` and expose `f + g` in `LadderCat`.
    change (ladderToSpider K q (m + 1) n).map ((ladderCons K a ha).map (f + g)) ≫ e ⟨B⟩ =
      e ⟨A⟩ ≫ (_ ◁ (ladderToSpider K q m n).map (f + g))
    rw [Functor.map_add, Functor.map_add, Functor.map_add, Preadditive.add_comp,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, ihf, ihg]
  | single p c =>
    have hsm : (Finsupp.single p c : (⟨A⟩ : LadderCat K m n) ⟶ ⟨B⟩) =
        c • (LadderCat.ofPath p : (⟨A⟩ : LadderCat K m n) ⟶ ⟨B⟩) := by
      -- Unfold `LadderCat.ofPath` as `Finsupp.single p 1` and scalar action on `→₀ K`.
      change Finsupp.single p c = c • Finsupp.single p 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have : (ladderCons (m := m) K a ha).Additive := LadderCat.lift_additive _
    have : (ladderCons (m := m) K a ha).Linear K := LadderCat.lift_linear _
    rw [hsm, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, hpath p]

theorem ladderToSpider_extendRight_obj {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c) (X : LadderCat K m₁ n) :
    (ladderToSpider K q (m₂ + m₁) n).obj ((ladderExtendRight K c hc).obj X) =
      spiderUpTensor K q n (finPrepend (fun j ↦ (X.vertex.weight j).toNat)
        (fun j ↦ (c j).toNat)) :=
  congrArg (spiderUpTensor K q n) (toNat_glPrepend X.vertex.weight c)

private theorem ladderToSpider_extendRight_obj_raw {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c) (k : GlWeight m₁) (hk : IsNBounded n k) :
    (ladderToSpider K q (m₂ + m₁) n).obj ((ladderExtendRight K c hc).obj ⟨⟨k, hk⟩⟩) =
      spiderUpTensor K q n (fun j ↦ (glPrepend k c j).toNat) := rfl

private theorem ladderToSpider_extendRight_rungF_cod {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightAddR (fun j ↦ (glPrepend k c j).toNat)
      ⟨i.val, by omega⟩ r) =
    (ladderToSpider K q (m₂ + m₁) n).obj
      ((ladderExtendRight K c hc).obj ⟨⟨k + r • simpleRoot i, hl⟩⟩) := by
  have h1 := toNat_add_nsmul_simpleRoot (isNBounded_glPrepend hk hc)
    (isNBounded_of_eq (glPrepend_add_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc))
  have h2 := congrArg (fun w j ↦ (w j).toNat) (glPrepend_add_simpleRoot_left k c i r)
  exact congrArg (spiderUpTensor K q n) (h1.symm.trans h2)

private theorem ladderToSpider_extendRight_rungE_cod {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    spiderUpTensor K q n (natWeightSubR (fun j ↦ (glPrepend k c j).toNat)
      ⟨i.val, by omega⟩ r) =
    (ladderToSpider K q (m₂ + m₁) n).obj
      ((ladderExtendRight K c hc).obj ⟨⟨k - r • simpleRoot i, hl⟩⟩) := by
  have h1 := toNat_sub_nsmul_simpleRoot (isNBounded_glPrepend hk hc)
    (isNBounded_of_eq (glPrepend_sub_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc))
  have h2 := congrArg (fun w j ↦ (w j).toNat) (glPrepend_sub_simpleRoot_left k c i r)
  exact congrArg (spiderUpTensor K q n) (h1.symm.trans h2)

private theorem ladderToSpider_map_extendRight_rungF {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) (hk : IsNBounded n k)
    (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m₁ n) ⟶ ⟨⟨k + r • simpleRoot i, hl⟩⟩)) =
      (eqToIso (ladderToSpider_extendRight_obj_raw K (q := q) c hc k hk)).hom ≫
      spiderTensorLadderF K q n (fun j ↦ (glPrepend k c j).toNat) ⟨i.val, by omega⟩ r ≫
      (eqToIso (ladderToSpider_extendRight_rungF_cod K (q := q) c hc i r k hk hl)).hom := by
  have hk' := isNBounded_glPrepend hk hc
  have hl' := isNBounded_of_eq (glPrepend_add_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc)
  have h1 : (ladderExtendRight K c hc).map (LadderCat.rungF i r k hk hl) =
      LadderCat.rungF ⟨i.val, by omega⟩ r (glPrepend k c) hk' hl' ≫
      eqToHom (ladder_ofWeight_eq (glPrepend_add_simpleRoot_left k c i r) hl' _) :=
    LadderCat.lift_map_rungF _ i r k hk hl
  have h2 := (congrArg (ladderToSpider K q (m₂ + m₁) n).map h1).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  have h3 := h2.trans
    (congrArg (· ≫ _) (ladderToSpider_map_rungF_eqToIso (K := K) (q := q) _ _ _ hk' hl'))
  have h4 := h3.trans (congrArg (_ ≫ ·) (eqToHom_map (ladderToSpider K q (m₂ + m₁) n) _))
  exact h4.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans (ladderToSpider_rungF_cod K (q := q) _ _ _ hk' hl') _)))))

private theorem ladderToSpider_map_extendRight_rungE {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map
      (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl)) :
        (⟨⟨k, hk⟩⟩ : LadderCat K m₁ n) ⟶ ⟨⟨k - r • simpleRoot i, hl⟩⟩)) =
      (eqToIso (ladderToSpider_extendRight_obj_raw K (q := q) c hc k hk)).hom ≫
      spiderTensorLadderE K q n (fun j ↦ (glPrepend k c j).toNat) ⟨i.val, by omega⟩ r ≫
      (eqToIso (ladderToSpider_extendRight_rungE_cod K (q := q) c hc i r k hk hl)).hom := by
  have hk' := isNBounded_glPrepend hk hc
  have hl' := isNBounded_of_eq (glPrepend_sub_simpleRoot_left k c i r) (isNBounded_glPrepend hl hc)
  have h1 : (ladderExtendRight K c hc).map (LadderCat.rungE i r k hk hl) =
      LadderCat.rungE ⟨i.val, by omega⟩ r (glPrepend k c) hk' hl' ≫
      eqToHom (ladder_ofWeight_eq (glPrepend_sub_simpleRoot_left k c i r) hl' _) :=
    LadderCat.lift_map_rungE _ i r k hk hl
  have h2 := (congrArg (ladderToSpider K q (m₂ + m₁) n).map h1).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  have h3 := h2.trans
    (congrArg (· ≫ _) (ladderToSpider_map_rungE_eqToIso (K := K) (q := q) _ _ _ hk' hl'))
  have h4 := h3.trans (congrArg (_ ≫ ·) (eqToHom_map (ladderToSpider K q (m₂ + m₁) n) _))
  exact h4.trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans (ladderToSpider_rungE_cod K (q := q) _ _ _ hk' hl') _)))))

/-- Compatibility of `ladderExtendRight` with `ladderToSpider` and `spiderUpTensorPrependIso`. -/
theorem ladderToSpider_map_extendRight {q : K} {m₁ m₂ n : ℕ}
    (c : GlWeight m₂) (hc : IsNBounded n c)
    {X Y : LadderCat K m₁ n} (E : X ⟶ Y) :
    (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map E) ≫
      (eqToIso (ladderToSpider_extendRight_obj K (q := q) c hc Y)).hom ≫
      (spiderUpTensorPrependIso K q n (fun j ↦ (Y.vertex.weight j).toNat)
        (fun j ↦ (c j).toNat)).hom ≫
      ((eqToIso (ladderToSpider_obj_eq K (q := q) Y).symm).hom ▷
        spiderUpTensor K q n (fun j ↦ (c j).toNat)) =
    (eqToIso (ladderToSpider_extendRight_obj K (q := q) c hc X)).hom ≫
      (spiderUpTensorPrependIso K q n (fun j ↦ (X.vertex.weight j).toNat)
        (fun j ↦ (c j).toNat)).hom ≫
      ((eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom ▷
        spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
      ((ladderToSpider K q m₁ n).map E ▷ spiderUpTensor K q n (fun j ↦ (c j).toNat)) := by
  let e : ∀ (Z : LadderCat K m₁ n),
      (ladderToSpider K q (m₂ + m₁) n).obj ((ladderExtendRight K c hc).obj Z) ⟶
        (ladderToSpider K q m₁ n).obj Z ⊗ spiderUpTensor K q n (fun j ↦ (c j).toNat) :=
    fun Z ↦
      (eqToIso (ladderToSpider_extendRight_obj K (q := q) c hc Z)).hom ≫
      (spiderUpTensorPrependIso K q n (fun j ↦ (Z.vertex.weight j).toNat)
        (fun j ↦ (c j).toNat)).hom ≫
      ((eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom ▷
        spiderUpTensor K q n (fun j ↦ (c j).toNat))
  have hpath : ∀ {A B : LadderVertex m₁ n} (p : Quiver.Path A B),
      (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map
        (LadderCat.ofPath p : (⟨A⟩ : LadderCat K m₁ n) ⟶ ⟨B⟩)) ≫ e ⟨B⟩ =
      e ⟨A⟩ ≫ ((ladderToSpider K q m₁ n).map (LadderCat.ofPath p) ▷
        spiderUpTensor K q n (fun j ↦ (c j).toNat)) := by
    intro A B p
    induction p with
    | nil =>
      have hnil : (LadderCat.ofPath Quiver.Path.nil : (⟨A⟩ : LadderCat K m₁ n) ⟶ ⟨A⟩) =
          𝟙 (⟨A⟩ : LadderCat K m₁ n) := rfl
      rw [hnil, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight,
        Category.id_comp, Category.comp_id]
    | cons p ar ih =>
      rename_i B' C'
      have hcomp : (LadderCat.ofPath (p.cons ar) : (⟨A⟩ : LadderCat K m₁ n) ⟶ ⟨C'⟩) =
          LadderCat.ofPath p ≫ LadderCat.ofPath (Quiver.Hom.toPath ar) := by
        -- Unfold `LadderCat.ofPath` and categorical composition `≫` as `ladderPathComp`.
        change Finsupp.single (p.cons ar) (1 : K) =
          ladderPathComp (Finsupp.single p 1) (Finsupp.single (Quiver.Hom.toPath ar) 1)
        rw [ladderPathComp_single, mul_one]; rfl
      rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        MonoidalCategory.comp_whiskerRight, Category.assoc]
      have har : (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map
          (LadderCat.ofPath (Quiver.Hom.toPath ar) : (⟨B'⟩ : LadderCat K m₁ n) ⟶ ⟨C'⟩)) ≫ e ⟨C'⟩ =
          e ⟨B'⟩ ≫ ((ladderToSpider K q m₁ n).map (LadderCat.ofPath (Quiver.Hom.toPath ar)) ▷
            spiderUpTensor K q n (fun j ↦ (c j).toNat)) := by
        cases ar with
        | rungF i r k hk hl =>
          rw [ladderToSpider_map_extendRight_rungF, ladderToSpider_map_rungF_eqToIso]
          have hcast : spiderTensorLadderF K q n (fun j ↦ (glPrepend k c j).toNat)
              ⟨i.val, by omega⟩ r =
              (eqToIso (congrArg (spiderUpTensor K q n) (toNat_glPrepend k c))).hom ≫
              spiderTensorLadderF K q n
                (finPrepend (fun j ↦ (k j).toNat) (fun j ↦ (c j).toNat)) ⟨i.val, by omega⟩ r ≫
              (eqToIso (congrArg (spiderUpTensor K q n) (by rw [toNat_glPrepend]))).hom :=
            (fun (w₁ w₂ : Fin (m₂ + m₁) → ℕ) (h : w₁ = w₂) ↦ by
              subst h; simp : ∀ (w₁ w₂ : Fin (m₂ + m₁) → ℕ) (h : w₁ = w₂),
              spiderTensorLadderF K q n w₁ ⟨i.val, by omega⟩ r =
              (eqToIso (congrArg (spiderUpTensor K q n) h)).hom ≫
              spiderTensorLadderF K q n w₂ ⟨i.val, by omega⟩ r ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ natWeightAddR w ⟨i.val, by omega⟩ r) h.symm))).hom)
              _ _ (toNat_glPrepend k c)
          rw [hcast]
          have hnat := spiderUpTensorPrependIso_natural_left_F (K := K) (q := q) (n := n)
            (fun j ↦ (k j).toNat) (fun j ↦ (c j).toNat) i r
          have hnat_eq : (eqToIso (congrArg (spiderUpTensor K q n)
              (toNat_add_nsmul_simpleRoot hk hl).symm)).hom ▷
              spiderUpTensor K q n (fun j ↦ (c j).toNat) =
              (spiderUpTensorPrependIso K q n (natWeightAddR (fun j ↦ (k j).toNat) i r)
                (fun j ↦ (c j).toNat)).inv ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ finPrepend w (fun j ↦ (c j).toNat))
                  (toNat_add_nsmul_simpleRoot hk hl).symm))).hom ≫
              (spiderUpTensorPrependIso K q n (fun j ↦ ((k + r • simpleRoot i) j).toNat)
                (fun j ↦ (c j).toNat)).hom :=
            (fun (w₁ w₂ : Fin m₁ → ℕ) (h : w₁ = w₂) ↦ by
              subst h; simp : ∀ (w₁ w₂ : Fin m₁ → ℕ) (h : w₁ = w₂),
              (eqToIso (congrArg (spiderUpTensor K q n) h)).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat) =
              (spiderUpTensorPrependIso K q n w₁ (fun j ↦ (c j).toNat)).inv ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ finPrepend w (fun j ↦ (c j).toNat)) h))).hom ≫
              (spiderUpTensorPrependIso K q n w₂ (fun j ↦ (c j).toNat)).hom)
              _ _ (toNat_add_nsmul_simpleRoot hk hl).symm
          have hwh : ((eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩).symm).hom ▷
              spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              (((eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩)).hom ≫
                spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ≫
                (eqToIso (ladderToSpider_rungF_cod K (q := q) i r k hk hl)).hom) ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) =
              (spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              ((eqToIso (congrArg (spiderUpTensor K q n)
                (toNat_add_nsmul_simpleRoot hk hl).symm)).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              ((eqToIso (ladderToSpider_obj_eq K (q := q)
                ⟨⟨k + r • simpleRoot i, hl⟩⟩).symm).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) := by
            rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
              ← MonoidalCategory.comp_whiskerRight]
            congr 1
            simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, eqToHom_trans]
          simp only [e, Category.assoc]
          rw [hwh, hnat_eq]
          simp only [← Category.assoc _ (_ ▷ _)]
          rw [← hnat]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToIso.hom, eqToHom_trans_assoc]
        | rungE i r k hk hl =>
          rw [ladderToSpider_map_extendRight_rungE, ladderToSpider_map_rungE_eqToIso]
          have hcast : spiderTensorLadderE K q n (fun j ↦ (glPrepend k c j).toNat)
              ⟨i.val, by omega⟩ r =
              (eqToIso (congrArg (spiderUpTensor K q n) (toNat_glPrepend k c))).hom ≫
              spiderTensorLadderE K q n
                (finPrepend (fun j ↦ (k j).toNat) (fun j ↦ (c j).toNat)) ⟨i.val, by omega⟩ r ≫
              (eqToIso (congrArg (spiderUpTensor K q n) (by rw [toNat_glPrepend]))).hom :=
            (fun (w₁ w₂ : Fin (m₂ + m₁) → ℕ) (h : w₁ = w₂) ↦ by
              subst h; simp : ∀ (w₁ w₂ : Fin (m₂ + m₁) → ℕ) (h : w₁ = w₂),
              spiderTensorLadderE K q n w₁ ⟨i.val, by omega⟩ r =
              (eqToIso (congrArg (spiderUpTensor K q n) h)).hom ≫
              spiderTensorLadderE K q n w₂ ⟨i.val, by omega⟩ r ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ natWeightSubR w ⟨i.val, by omega⟩ r) h.symm))).hom)
              _ _ (toNat_glPrepend k c)
          rw [hcast]
          have hnat := spiderUpTensorPrependIso_natural_left_E (K := K) (q := q) (n := n)
            (fun j ↦ (k j).toNat) (fun j ↦ (c j).toNat) i r
          have hnat_eq : (eqToIso (congrArg (spiderUpTensor K q n)
              (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom ▷
              spiderUpTensor K q n (fun j ↦ (c j).toNat) =
              (spiderUpTensorPrependIso K q n (natWeightSubR (fun j ↦ (k j).toNat) i r)
                (fun j ↦ (c j).toNat)).inv ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ finPrepend w (fun j ↦ (c j).toNat))
                  (toNat_sub_nsmul_simpleRoot hk hl).symm))).hom ≫
              (spiderUpTensorPrependIso K q n (fun j ↦ ((k - r • simpleRoot i) j).toNat)
                (fun j ↦ (c j).toNat)).hom :=
            (fun (w₁ w₂ : Fin m₁ → ℕ) (h : w₁ = w₂) ↦ by
              subst h; simp : ∀ (w₁ w₂ : Fin m₁ → ℕ) (h : w₁ = w₂),
              (eqToIso (congrArg (spiderUpTensor K q n) h)).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat) =
              (spiderUpTensorPrependIso K q n w₁ (fun j ↦ (c j).toNat)).inv ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (congrArg (fun w ↦ finPrepend w (fun j ↦ (c j).toNat)) h))).hom ≫
              (spiderUpTensorPrependIso K q n w₂ (fun j ↦ (c j).toNat)).hom)
              _ _ (toNat_sub_nsmul_simpleRoot hk hl).symm
          have hwh : ((eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩).symm).hom ▷
              spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              (((eqToIso (ladderToSpider_obj_eq K (q := q) ⟨⟨k, hk⟩⟩)).hom ≫
                spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ≫
                (eqToIso (ladderToSpider_rungE_cod K (q := q) i r k hk hl)).hom) ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) =
              (spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              ((eqToIso (congrArg (spiderUpTensor K q n)
                (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) ≫
              ((eqToIso (ladderToSpider_obj_eq K (q := q)
                ⟨⟨k - r • simpleRoot i, hl⟩⟩).symm).hom ▷
                spiderUpTensor K q n (fun j ↦ (c j).toNat)) := by
            rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
              ← MonoidalCategory.comp_whiskerRight]
            congr 1
            simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, eqToHom_trans]
          simp only [e, Category.assoc]
          rw [hwh, hnat_eq]
          simp only [← Category.assoc _ (_ ▷ _)]
          rw [← hnat]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToIso.hom, eqToHom_trans_assoc]
      rw [har, ← Category.assoc, ih, Category.assoc]
  suffices h : (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendRight K c hc).map E) ≫ e Y =
      e X ≫ ((ladderToSpider K q m₁ n).map E ▷ spiderUpTensor K q n (fun j ↦ (c j).toNat)) by
    simpa only [e, Category.assoc] using h
  rcases X with ⟨A⟩; rcases Y with ⟨B⟩
  induction E using Finsupp.induction_linear with
  | zero =>
    have : (ladderExtendRight (m₁ := m₁) K c hc).Additive := LadderCat.lift_additive _
    simp
  | add f g ihf ihg =>
    have : (ladderExtendRight (m₁ := m₁) K c hc).Additive := LadderCat.lift_additive _
    rw [Functor.map_add, Functor.map_add, Functor.map_add, Preadditive.add_comp,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, ihf, ihg]
  | single p a =>
    have hsm : (Finsupp.single p a : (⟨A⟩ : LadderCat K m₁ n) ⟶ ⟨B⟩) =
        a • (LadderCat.ofPath p : (⟨A⟩ : LadderCat K m₁ n) ⟶ ⟨B⟩) := by
      -- Unfold `LadderCat.ofPath` as `Finsupp.single p 1` and scalar action on `→₀ K`.
      change Finsupp.single p a = a • Finsupp.single p 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have : (ladderExtendRight (m₁ := m₁) K c hc).Additive := LadderCat.lift_additive _
    have : (ladderExtendRight (m₁ := m₁) K c hc).Linear K := LadderCat.lift_linear _
    rw [hsm, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, hpath p]

/-- Functor extending a ladder in `LadderCat K m₂ n` on the left by `c : Fin m₁ → ℕ` (iterated
`ladderCons`). -/
@[expose]
def ladderExtendLeft {n : ℕ} :
    ∀ {m₁ m₂ : ℕ} (c : Fin m₁ → ℕ), (∀ j, c j ≤ n) →
      LadderCat K m₂ n ⥤ LadderCat K (m₂ + m₁) n
  | 0, _, _, _ => 𝟭 _
  | _ + 1, _, c, hc =>
    ladderExtendLeft (fun j ↦ c j.succ) (fun j ↦ hc j.succ) ⋙ ladderCons K (c 0) (hc 0)

theorem ladderToSpider_extendLeft_obj {q : K} {n : ℕ} :
    ∀ {m₁ m₂ : ℕ} (c : Fin m₁ → ℕ) (hc : ∀ j, c j ≤ n) (X : LadderCat K m₂ n),
      (ladderToSpider K q (m₂ + m₁) n).obj ((ladderExtendLeft K c hc).obj X) =
        spiderUpTensor K q n (finPrepend c (fun j ↦ (X.vertex.weight j).toNat))
  | 0, _, _, _, _ => rfl
  | _ + 1, _, c, hc, X =>
    (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
      ((ladderExtendLeft K (fun j ↦ c j.succ) (fun j ↦ hc j.succ)).obj X)).trans
      (congrArg (Spider.strandObj K q n (c 0) .up ⊗ ·)
        (ladderToSpider_extendLeft_obj (fun j ↦ c j.succ) (fun j ↦ hc j.succ) X))

private theorem comp_whiskerLeft_3 {C : Type*} [Category* C] [MonoidalCategory C]
    {W A B D E F : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (k : W ⊗ E ⟶ F) :
    (W ◁ f) ≫ (W ◁ g) ≫ (W ◁ h) ≫ k = (W ◁ (f ≫ g ≫ h)) ≫ k := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

private theorem comp_assoc_3_right {C : Type*} [Category* C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  simp only [Category.assoc]

/-- Compatibility of `ladderExtendLeft` with `ladderToSpider` and `spiderUpTensorPrependIso`. -/
theorem ladderToSpider_map_extendLeft {q : K} {n : ℕ} {m₁ m₂ : ℕ} :
    ∀ (c : Fin m₁ → ℕ) (hc : ∀ j, c j ≤ n) {X Y : LadderCat K m₂ n} (E : X ⟶ Y),
      (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendLeft K c hc).map E) ≫
        (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Y)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (Y.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Y).symm).hom) =
      (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc X)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (X.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom) ≫
        (spiderUpTensor K q n c ◁ (ladderToSpider K q m₂ n).map E) := by
  induction m₁ with
  | zero =>
    intro c hc X Y E
    have hEq : ∀ (Z : LadderCat K m₂ n),
        (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Z)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (Z.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom) =
        (λ_ ((ladderToSpider K q m₂ n).obj Z)).inv := fun Z ↦
      (Category.id_comp _).trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id (𝟙_ (Spider K q n))
          ((ladderToSpider K q m₂ n).obj Z))).trans (Category.comp_id _))
    have hL : (ladderToSpider K q (m₂ + 0) n).map ((ladderExtendLeft K c hc).map E) ≫
        (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Y)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (Y.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Y).symm).hom) =
        (ladderToSpider K q m₂ n).map E ≫ (λ_ ((ladderToSpider K q m₂ n).obj Y)).inv :=
      congrArg ((ladderToSpider K q m₂ n).map E ≫ ·) (hEq Y)
    have hR : (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc X)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (X.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom) ≫
        (spiderUpTensor K q n c ◁ (ladderToSpider K q m₂ n).map E) =
        (λ_ ((ladderToSpider K q m₂ n).obj X)).inv ≫
          (𝟙_ (Spider K q n) ◁ (ladderToSpider K q m₂ n).map E) :=
      (comp_assoc_3_right _ _ _ _).trans (congrArg (· ≫ _) (hEq X))
    exact hL.trans ((leftUnitor_inv_naturality ((ladderToSpider K q m₂ n).map E)).trans hR.symm)
  | succ m₁ ih =>
    intro c hc X Y E
    let c1 : Fin m₁ → ℕ := fun j ↦ c j.succ
    have hc1 : ∀ j, c1 j ≤ n := fun j ↦ hc j.succ
    let S0 := Spider.strandObj K q n (c 0) .up
    let C1 := spiderUpTensor K q n c1
    let eX := (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c1 hc1 X)).hom ≫
      (spiderUpTensorPrependIso K q n c1 (fun j ↦ (X.vertex.weight j).toNat)).hom ≫
      (C1 ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom)
    let eY := (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c1 hc1 Y)).hom ≫
      (spiderUpTensorPrependIso K q n c1 (fun j ↦ (Y.vertex.weight j).toNat)).hom ≫
      (C1 ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Y).symm).hom)
    have ih' : (ladderToSpider K q (m₂ + m₁) n).map ((ladderExtendLeft K c1 hc1).map E) ≫ eY =
        eX ≫ (C1 ◁ (ladderToSpider K q m₂ n).map E) := by
      simpa only [eX, eY, Category.assoc] using ih c1 hc1 E
    have hcons := ladderToSpider_map_cons K (q := q) (c 0) (hc 0)
      ((ladderExtendLeft K c1 hc1).map E)
    have hDecomp : ∀ (Z : LadderCat K m₂ n),
        (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Z)).hom ≫
          (spiderUpTensorPrependIso K q n c (fun j ↦ (Z.vertex.weight j).toNat)).hom ≫
          (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
          ((ladderExtendLeft K c1 hc1).obj Z))).hom ≫
        (S0 ◁ ((eqToIso (ladderToSpider_extendLeft_obj K (q := q) c1 hc1 Z)).hom ≫
          (spiderUpTensorPrependIso K q n c1 (fun j ↦ (Z.vertex.weight j).toNat)).hom ≫
          (C1 ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom))) ≫
        (α_ S0 C1 ((ladderToSpider K q m₂ n).obj Z)).inv := by
      intro Z
      have h1 : (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Z)).hom =
          (eqToIso (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
            ((ladderExtendLeft K c1 hc1).obj Z))).hom ≫
          (S0 ◁ (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c1 hc1 Z)).hom) := by
        rw [whiskerLeft_eqToIso_hom]; simp only [eqToIso.hom, eqToHom_trans]; rfl
      have h2 := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n) c
        (fun j ↦ (Z.vertex.weight j).toNat)
      have h3 : (α_ S0 C1 (spiderUpTensor K q n (fun j ↦ (Z.vertex.weight j).toNat))).inv ≫
          ((S0 ⊗ C1) ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom) =
          (S0 ◁ (C1 ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom)) ≫
          (α_ S0 C1 ((ladderToSpider K q m₂ n).obj Z)).inv :=
        (associator_inv_naturality_right S0 C1
          (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom).symm
      refine (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
      refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h2).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h3)))).trans ?_
      exact comp_whiskerLeft_3 _ _ _ _
    have hL : (ladderToSpider K q (m₂ + (m₁ + 1)) n).map ((ladderExtendLeft K c hc).map E) ≫
        (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc Y)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (Y.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Y).symm).hom) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
          ((ladderExtendLeft K c1 hc1).obj X))).hom ≫
        (S0 ◁ (eX ≫ (C1 ◁ (ladderToSpider K q m₂ n).map E))) ≫
        (α_ S0 C1 ((ladderToSpider K q m₂ n).obj Y)).inv := by
      refine (congrArg (_ ≫ ·) (hDecomp Y)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) hcons).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((MonoidalCategory.whiskerLeft_comp S0 _ _).symm.trans
          (congrArg (S0 ◁ ·) ih')))
    have hR : (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc X)).hom ≫
        (spiderUpTensorPrependIso K q n c (fun j ↦ (X.vertex.weight j).toNat)).hom ≫
        (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom) ≫
        (spiderUpTensor K q n c ◁ (ladderToSpider K q m₂ n).map E) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
          ((ladderExtendLeft K c1 hc1).obj X))).hom ≫
        (S0 ◁ (eX ≫ (C1 ◁ (ladderToSpider K q m₂ n).map E))) ≫
        (α_ S0 C1 ((ladderToSpider K q m₂ n).obj Y)).inv := by
      have h1 : (eqToIso (ladderToSpider_extendLeft_obj K (q := q) c hc X)).hom ≫
          (spiderUpTensorPrependIso K q n c (fun j ↦ (X.vertex.weight j).toNat)).hom ≫
          (spiderUpTensor K q n c ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) X).symm).hom) ≫
          (spiderUpTensor K q n c ◁ (ladderToSpider K q m₂ n).map E) =
          ((eqToIso (ladderToSpider_cons_obj K (q := q) (c 0) (hc 0)
            ((ladderExtendLeft K c1 hc1).obj X))).hom ≫
          (S0 ◁ eX) ≫ (α_ S0 C1 ((ladderToSpider K q m₂ n).obj X)).inv) ≫
          ((S0 ⊗ C1) ◁ (ladderToSpider K q m₂ n).map E) :=
        (comp_assoc_3_right _ _ _ _).trans (congrArg (· ≫ _) (hDecomp X))
      refine h1.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·)
        (associator_inv_naturality_right S0 C1 ((ladderToSpider K q m₂ n).map E)).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp S0 _ _).symm)
    exact hL.trans hR.symm

end LadderExtend

end Papers.arxiv_1210_6437

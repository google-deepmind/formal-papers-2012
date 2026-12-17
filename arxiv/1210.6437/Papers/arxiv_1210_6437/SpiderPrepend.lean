/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.PsiFunctor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-Nested Weight Prepending

Provides the right-nested concatenation of label tuples `finPrepend` / `glPrepend`, the
associativity isomorphism `spiderUpTensorPrependIso` and its naturality with respect to rungs in
the first block (`spiderTensorRungE_finPrepend_comp`, `spiderTensorRungF_finPrepend_comp`), used
to tensor ladders with identity strands (`arXiv:1210.6437v4`, §5.3).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Prepend

variable {K : Type u} [Field K] {q : K}

/-- Cast a `ℕ`-valued weight tuple to a `GlWeight` via `Int.ofNat` so that
`(natToGlWeight k j).toNat` is definitionally `k j`. -/
@[expose] def natToGlWeight {m : ℕ} (k : Fin m → ℕ) : GlWeight m :=
  fun j ↦ Int.ofNat (k j)

theorem isNBounded_natToGlWeight {m n : ℕ} {k : Fin m → ℕ} (hk : ∀ j, k j ≤ n) :
    IsNBounded n (natToGlWeight k) := fun j ↦
  ⟨Int.natCast_nonneg (k j), Int.ofNat_le.mpr (hk j)⟩

/-- Definitional `Fin.cons` for `GlWeight`. -/
@[expose] def glCons {m : ℕ} (a : ℤ) (t : GlWeight m) : GlWeight (m + 1)
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => t ⟨j, Nat.lt_of_succ_lt_succ hj⟩

@[simp] theorem glCons_zero {m : ℕ} (a : ℤ) (t : GlWeight m) : glCons a t 0 = a := rfl
@[simp] theorem glCons_succ {m : ℕ} (a : ℤ) (t : GlWeight m) (j : Fin m) :
    glCons a t j.succ = t j := rfl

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

/-- Cast-free associativity isomorphism
`spiderUpTensor (finPrepend k l) ≅ spiderUpTensor k ⊗ spiderUpTensor l`. -/
@[expose]
def spiderUpTensorPrependIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend k l) ≅
        spiderUpTensor K q n k ⊗ spiderUpTensor K q n l
  | 0, _, _, l => (λ_ (spiderUpTensor K q n l)).symm
  | m₁ + 1, _, k, l =>
    (Iso.refl (Spider.strandObj K q n (k 0)) ⊗ᵢ
      spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l) ≪≫
    (α_ (Spider.strandObj K q n (k 0))
      (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
      (spiderUpTensor K q n l)).symm

theorem spiderUpTensorPrependIso_succ_hom {n m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).hom =
      (Spider.strandObj K q n (k 0) ◁
        (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (Spider.strandObj K q n (k 0))
        (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
        (spiderUpTensor K q n l)).inv := by
  -- Unfold `spiderUpTensorPrependIso` (`Iso.trans` / `tensorIso` / `Iso.refl`) to `𝟙 _ ⊗ₘ _`.
  change (𝟙 _ ⊗ₘ (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫ _ = _
  rw [MonoidalCategory.id_tensorHom]; rfl

theorem spiderUpTensorPrependIso_succ_inv {n m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (spiderUpTensorPrependIso K q n k l).inv =
      (α_ (Spider.strandObj K q n (k 0))
        (spiderUpTensor K q n (fun j : Fin m₁ ↦ k j.succ))
        (spiderUpTensor K q n l)).hom ≫
      (Spider.strandObj K q n (k 0) ◁
        (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).inv) := by
  -- Unfold `spiderUpTensorPrependIso` (`Iso.trans` / `tensorIso` / `Iso.refl`) to `𝟙 _ ⊗ₘ _`.
  change _ ≫ (𝟙 _ ⊗ₘ (spiderUpTensorPrependIso K q n (fun j : Fin m₁ ↦ k j.succ) l).inv) = _
  rw [MonoidalCategory.id_tensorHom]; rfl

theorem finPrepend_left_injective :
    ∀ {m₁ m₂ : ℕ} {k l : Fin m₁ → ℕ} {c : Fin m₂ → ℕ}, finPrepend k c = finPrepend l c → k = l
  | 0, _, _, _, _, _ => funext fun j ↦ Fin.elim0 j
  | m₁ + 1, m₂, k, l, c, h => by
    have h0 : k 0 = l 0 := congrFun h (⟨0, Nat.succ_pos _⟩ : Fin (m₂ + m₁ + 1))
    have ht : (fun j : Fin m₁ ↦ k j.succ) = fun j ↦ l j.succ :=
      finPrepend_left_injective (c := c) (funext fun j : Fin (m₂ + m₁) ↦
        congrFun h (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m₂ + m₁ + 1)))
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht j

/-- The identity-or-zero morphism between two tuples with a common appended block corresponds,
under `spiderUpTensorPrependIso`, to the identity-or-zero morphism on the first blocks. -/
theorem idOrZero_finPrepend_comp {n m₁ m₂ : ℕ} (k l : Fin m₁ → ℕ) (c : Fin m₂ → ℕ) :
    idOrZero (spiderUpTensor K q n) (finPrepend k c) (finPrepend l c) ≫
        (spiderUpTensorPrependIso K q n l c).hom =
      (spiderUpTensorPrependIso K q n k c).hom ≫
        idOrZero (spiderUpTensor K q n) k l ▷ spiderUpTensor K q n c := by
  by_cases h : k = l
  · subst h
    simp only [idOrZero_self, Category.id_comp, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  · rw [idOrZero_of_ne _ h, idOrZero_of_ne _ fun h' ↦ h (finPrepend_left_injective h'),
      Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- A morphism on the first tensor factor commutes with reassociating a third block. -/
private theorem tail_naturality {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' P P' T T' L : C} (u : A ⟶ A') (g : P ⟶ P') (g' : T ⟶ T')
    (e : P ⟶ T ⊗ L) (e' : P' ⟶ T' ⊗ L) (h : g ≫ e' = e ≫ g' ▷ L) :
    (u ⊗ₘ g) ≫ (𝟙 A' ⊗ₘ e') ≫ (α_ A' T' L).inv =
      ((𝟙 A ⊗ₘ e) ≫ (α_ A T L).inv) ≫ (u ⊗ₘ g') ▷ L := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, h, Category.assoc,
    ← MonoidalCategory.tensorHom_id (u ⊗ₘ g') L, ← associator_inv_naturality,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp,
    MonoidalCategory.tensorHom_id]

/-- A morphism on the first two tensor factors commutes with reassociating a third block. -/
private theorem head_naturality {C : Type*} [Category* C] [MonoidalCategory C]
    {S₀ S₁ S₀' S₁' P P' T T' L : C} (f : S₀ ⊗ S₁ ⟶ S₀' ⊗ S₁') (g : P ⟶ P') (g' : T ⟶ T')
    (e : P ⟶ T ⊗ L) (e' : P' ⟶ T' ⊗ L) (h : g ≫ e' = e ≫ g' ▷ L) :
    ((α_ S₀ S₁ P).inv ≫ (f ⊗ₘ g) ≫ (α_ S₀' S₁' P').hom) ≫
        (𝟙 S₀' ⊗ₘ ((𝟙 S₁' ⊗ₘ e') ≫ (α_ S₁' T' L).inv)) ≫ (α_ S₀' (S₁' ⊗ T') L).inv =
      ((𝟙 S₀ ⊗ₘ ((𝟙 S₁ ⊗ₘ e) ≫ (α_ S₁ T L).inv)) ≫ (α_ S₀ (S₁ ⊗ T) L).inv) ≫
        ((α_ S₀ S₁ T).inv ≫ (f ⊗ₘ g') ≫ (α_ S₀' S₁' T').hom) ▷ L := by
  have c' : (α_ S₀' S₁' P').hom ≫ (𝟙 S₀' ⊗ₘ ((𝟙 S₁' ⊗ₘ e') ≫ (α_ S₁' T' L).inv)) ≫
        (α_ S₀' (S₁' ⊗ T') L).inv =
      (𝟙 (S₀' ⊗ S₁') ⊗ₘ e') ≫ (α_ (S₀' ⊗ S₁') T' L).inv ≫ (α_ S₀' S₁' T').hom ▷ L := by
    simp only [MonoidalCategory.id_tensorHom]
    monoidal
  have c : ((𝟙 S₀ ⊗ₘ ((𝟙 S₁ ⊗ₘ e) ≫ (α_ S₁ T L).inv)) ≫ (α_ S₀ (S₁ ⊗ T) L).inv) ≫
        (α_ S₀ S₁ T).inv ▷ L =
      (α_ S₀ S₁ P).inv ≫ (𝟙 (S₀ ⊗ S₁) ⊗ₘ e) ≫ (α_ (S₀ ⊗ S₁) T L).inv := by
    simp only [MonoidalCategory.id_tensorHom]
    monoidal
  calc _ = (α_ S₀ S₁ P).inv ≫ ((f ⊗ₘ g) ≫ (𝟙 _ ⊗ₘ e') ≫ (α_ _ T' L).inv) ≫
        (α_ S₀' S₁' T').hom ▷ L := by simp only [Category.assoc, c']
    _ = ((α_ S₀ S₁ P).inv ≫ (𝟙 _ ⊗ₘ e) ≫ (α_ _ T L).inv) ≫ (f ⊗ₘ g') ▷ L ≫
        (α_ S₀' S₁' T').hom ▷ L := by
      rw [tail_naturality f g g' e e' h]
      simp only [Category.assoc]
    _ = _ := by
      rw [← c]
      simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]

/-- Naturality of `spiderUpTensorPrependIso` in the first block with respect to the rung
$E_p^{(r)}$: a rung among the first $m_1$ strands of a tensor product of $m_1 + m_2$ upward
strands is the rung on the first $m_1$ strands tensored with the identity. -/
theorem spiderTensorRungE_finPrepend_comp {n : ℕ} :
    ∀ {m₁ m₂ : ℕ} (p : Fin (m₁ - 1)) (r : ℕ) (k l : Fin m₁ → ℕ) (c : Fin m₂ → ℕ),
      spiderTensorRungE K q n (⟨p.val, by omega⟩ : Fin (m₂ + m₁ - 1)) r
          (finPrepend k c) (finPrepend l c) ≫ (spiderUpTensorPrependIso K q n l c).hom =
        (spiderUpTensorPrependIso K q n k c).hom ≫
          spiderTensorRungE K q n p r k l ▷ spiderUpTensor K q n c
  | 0, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, _, ⟨0, _⟩, r, k, l, c =>
    head_naturality (Spider.rungE K q n r (k 0) (k 1) (l 0) (l 1)) _
      (idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ) fun j ↦ l j.succ.succ)
      _ _ (idOrZero_finPrepend_comp (fun j : Fin m ↦ k j.succ.succ) (fun j ↦ l j.succ.succ) c)
  | m + 2, _, ⟨i + 1, hi⟩, r, k, l, c =>
    tail_naturality (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0)) _
      (spiderTensorRungE K q n (⟨i, by omega⟩ : Fin (m + 1 - 1)) r (fun j ↦ k j.succ)
        fun j ↦ l j.succ) _ _
      (spiderTensorRungE_finPrepend_comp (⟨i, by omega⟩ : Fin (m + 1 - 1)) r
        (fun j ↦ k j.succ) (fun j ↦ l j.succ) c)

/-- Naturality of `spiderUpTensorPrependIso` in the first block with respect to the rung
$F_p^{(r)}$: a rung among the first $m_1$ strands of a tensor product of $m_1 + m_2$ upward
strands is the rung on the first $m_1$ strands tensored with the identity. -/
theorem spiderTensorRungF_finPrepend_comp {n : ℕ} :
    ∀ {m₁ m₂ : ℕ} (p : Fin (m₁ - 1)) (r : ℕ) (k l : Fin m₁ → ℕ) (c : Fin m₂ → ℕ),
      spiderTensorRungF K q n (⟨p.val, by omega⟩ : Fin (m₂ + m₁ - 1)) r
          (finPrepend k c) (finPrepend l c) ≫ (spiderUpTensorPrependIso K q n l c).hom =
        (spiderUpTensorPrependIso K q n k c).hom ≫
          spiderTensorRungF K q n p r k l ▷ spiderUpTensor K q n c
  | 0, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, _, ⟨0, _⟩, r, k, l, c =>
    head_naturality (Spider.rungF K q n r (k 0) (k 1) (l 0) (l 1)) _
      (idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ) fun j ↦ l j.succ.succ)
      _ _ (idOrZero_finPrepend_comp (fun j : Fin m ↦ k j.succ.succ) (fun j ↦ l j.succ.succ) c)
  | m + 2, _, ⟨i + 1, hi⟩, r, k, l, c =>
    tail_naturality (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0)) _
      (spiderTensorRungF K q n (⟨i, by omega⟩ : Fin (m + 1 - 1)) r (fun j ↦ k j.succ)
        fun j ↦ l j.succ) _ _
      (spiderTensorRungF_finPrepend_comp (⟨i, by omega⟩ : Fin (m + 1 - 1)) r
        (fun j ↦ k j.succ) (fun j ↦ l j.succ) c)

end Prepend

end Papers.arxiv_1210_6437

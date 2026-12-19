/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLadders
public import Papers.arxiv_1210_6437.SpiderSerreSym

/-!
# Divided-Power Serre and $E/F$ Commutation Relations on Multi-Strand Upward Webs

For the multi-strand rungs `spiderTensorRungE` and `spiderTensorRungF` with free endpoints on a
tensor product of upward strands, this file proves:

1. the divided-power Serre relations (Eq. (5.5) of `arXiv:1210.6437v4`),
   `spiderTensorRungF_serre` and `spiderTensorRungE_serre`;
2. the commutation of $E_{p'}^{(s)}$ and $F_p^{(r)}$ for `p ≠ p'` (Eqs. (5.1) and (5.2) for
   adjacent positions, and isotopy for distant ones), `spiderTensorRung_comm_EF`;
3. the square switch (Eq. (2.10)) for $E_p^{(s)}$ and $F_p^{(r)}$ at the same position,
   `spiderTensorRung_switch`, including the case where the intermediate labels leave $[0, n]$
   and the left-hand side vanishes.

Each relation is reduced to a relation on the first three strands (`threeStrand`), where it is
`Spider.rungF_serre_010`, `Spider.rungF_serre_101`, `Spider.rungE_serre_010`,
`Spider.rungE_serre_101`, `Spider.rungE_whiskerRight_comp_rungF` or
`Spider.rungF_whiskerRight_comp_rungE`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory TauCeti

namespace Papers.arxiv_1210_6437

universe u

section SpiderTensorSerre

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-! ### 1. Rungs on the first three strands -/

/-- The reassociation isolating the first three of four tensor factors. -/
def threeIso {C : Type*} [Category* C] [MonoidalCategory C] (A B D T : C) :
    A ⊗ (B ⊗ (D ⊗ T)) ≅ ((A ⊗ B) ⊗ D) ⊗ T :=
  (α_ A B (D ⊗ T)).symm ≪≫ (α_ (A ⊗ B) D T).symm

/-- A morphism on the first three of four tensor factors, the identity on the last. -/
def threeStrand {C : Type*} [Category* C] [MonoidalCategory C] {A B D A' B' D' : C}
    (X : (A ⊗ B) ⊗ D ⟶ (A' ⊗ B') ⊗ D') (T : C) : A ⊗ (B ⊗ (D ⊗ T)) ⟶ A' ⊗ (B' ⊗ (D' ⊗ T)) :=
  (threeIso A B D T).hom ≫ X ▷ T ≫ (threeIso A' B' D' T).inv

/-- Morphisms on the first three of four tensor factors compose. -/
theorem threeStrand_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D A' B' D' A'' B'' D'' : C} (X : (A ⊗ B) ⊗ D ⟶ (A' ⊗ B') ⊗ D')
    (Y : (A' ⊗ B') ⊗ D' ⟶ (A'' ⊗ B'') ⊗ D'') (T : C) :
    threeStrand X T ≫ threeStrand Y T = threeStrand (X ≫ Y) T := by
  simp only [threeStrand, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- A relation between two-step composites on three tensor factors holds on four. -/
theorem threeStrand_comm {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D A₁ B₁ D₁ A₂ B₂ D₂ A' B' D' : C} {X₁ : (A ⊗ B) ⊗ D ⟶ (A₁ ⊗ B₁) ⊗ D₁}
    {X₂ : (A₁ ⊗ B₁) ⊗ D₁ ⟶ (A' ⊗ B') ⊗ D'} {Y₁ : (A ⊗ B) ⊗ D ⟶ (A₂ ⊗ B₂) ⊗ D₂}
    {Y₂ : (A₂ ⊗ B₂) ⊗ D₂ ⟶ (A' ⊗ B') ⊗ D'} (h : X₁ ≫ X₂ = Y₁ ≫ Y₂) (T : C) :
    threeStrand X₁ T ≫ threeStrand X₂ T = threeStrand Y₁ T ≫ threeStrand Y₂ T := by
  rw [threeStrand_comp, threeStrand_comp, h]

/-- A relation of Serre shape on three tensor factors holds on four. -/
theorem threeStrand_serre {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {A B D A₁ B₁ D₁ A₂ B₂ D₂ A₃ B₃ D₃ A₄ B₄ D₄ A' B' D' : C}
    {X₁ : (A ⊗ B) ⊗ D ⟶ (A₁ ⊗ B₁) ⊗ D₁} {X₂ : (A₁ ⊗ B₁) ⊗ D₁ ⟶ (A₂ ⊗ B₂) ⊗ D₂}
    {X₃ : (A₂ ⊗ B₂) ⊗ D₂ ⟶ (A' ⊗ B') ⊗ D'} {Y₁ : (A ⊗ B) ⊗ D ⟶ (A₃ ⊗ B₃) ⊗ D₃}
    {Y₂ : (A₃ ⊗ B₃) ⊗ D₃ ⟶ (A' ⊗ B') ⊗ D'} {Z₁ : (A ⊗ B) ⊗ D ⟶ (A₄ ⊗ B₄) ⊗ D₄}
    {Z₂ : (A₄ ⊗ B₄) ⊗ D₄ ⟶ (A' ⊗ B') ⊗ D'} (h : X₁ ≫ X₂ ≫ X₃ = Y₁ ≫ Y₂ + Z₁ ≫ Z₂) (T : C) :
    threeStrand X₁ T ≫ threeStrand X₂ T ≫ threeStrand X₃ T =
      threeStrand Y₁ T ≫ threeStrand Y₂ T + threeStrand Z₁ T ≫ threeStrand Z₂ T := by
  rw [threeStrand_comp, threeStrand_comp, threeStrand_comp, threeStrand_comp, h]
  simp only [threeStrand, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
    Preadditive.add_comp]

/-- A relation of Serre shape is preserved by left whiskering. -/
theorem whiskerLeft_serre {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {P P₁ P₂ P₃ P₄ P' : C} {X₁ : P ⟶ P₁} {X₂ : P₁ ⟶ P₂} {X₃ : P₂ ⟶ P'}
    {Y₁ : P ⟶ P₃} {Y₂ : P₃ ⟶ P'} {Z₁ : P ⟶ P₄} {Z₂ : P₄ ⟶ P'}
    (h : X₁ ≫ X₂ ≫ X₃ = Y₁ ≫ Y₂ + Z₁ ≫ Z₂) (A : C) :
    A ◁ X₁ ≫ A ◁ X₂ ≫ A ◁ X₃ = A ◁ Y₁ ≫ A ◁ Y₂ + A ◁ Z₁ ≫ A ◁ Z₂ := by
  simp only [← MonoidalCategory.whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add, h]

/-- A rung on the first two strands, as a morphism on the first three. -/
theorem spiderTensorRungF_threeStrand_zero {m : ℕ} (r a b c a' b' : ℕ) (t : Fin m → ℕ)
    (h : 0 < m + 3 - 1) :
    spiderTensorRungF K q n ⟨0, h⟩ r (finCons a (finCons b (finCons c t)))
        (finCons a' (finCons b' (finCons c t))) =
      threeStrand (Spider.rungF K q n r a b a' b' ▷ Spider.strandObj K q n c)
        (spiderUpTensor K q n t) := by
  -- Unfold the rung at position `0` and split the third strand off the others.
  rw [spiderTensorRungF_finCons_zero]
  dsimp only [spiderUpTensor_finCons]
  simp only [threeStrand, threeIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  monoidal

/-- A rung on the second and third strands, as a morphism on the first three. -/
theorem spiderTensorRungF_threeStrand_one {m : ℕ} (r a b c b' c' : ℕ) (t : Fin m → ℕ)
    (h : 1 < m + 3 - 1) :
    spiderTensorRungF K q n ⟨1, h⟩ r (finCons a (finCons b (finCons c t)))
        (finCons a (finCons b' (finCons c' t))) =
      threeStrand ((α_ _ _ _).hom ≫ Spider.strandObj K q n a ◁ Spider.rungF K q n r b c b' c' ≫
        (α_ _ _ _).inv) (spiderUpTensor K q n t) := by
  -- Unfold the rung at position `1`.
  rw [spiderTensorRungF_finCons_succ, spiderTensorRungF_finCons_zero]
  dsimp only [spiderUpTensor_finCons]
  simp only [threeStrand, threeIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  monoidal

/-- A rung on the first two strands, as a morphism on the first three. -/
theorem spiderTensorRungE_threeStrand_zero {m : ℕ} (r a b c a' b' : ℕ) (t : Fin m → ℕ)
    (h : 0 < m + 3 - 1) :
    spiderTensorRungE K q n ⟨0, h⟩ r (finCons a (finCons b (finCons c t)))
        (finCons a' (finCons b' (finCons c t))) =
      threeStrand (Spider.rungE K q n r a b a' b' ▷ Spider.strandObj K q n c)
        (spiderUpTensor K q n t) := by
  -- Unfold the rung at position `0` and split the third strand off the others.
  rw [spiderTensorRungE_finCons_zero]
  dsimp only [spiderUpTensor_finCons]
  simp only [threeStrand, threeIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  monoidal

/-- A rung on the second and third strands, as a morphism on the first three. -/
theorem spiderTensorRungE_threeStrand_one {m : ℕ} (r a b c b' c' : ℕ) (t : Fin m → ℕ)
    (h : 1 < m + 3 - 1) :
    spiderTensorRungE K q n ⟨1, h⟩ r (finCons a (finCons b (finCons c t)))
        (finCons a (finCons b' (finCons c' t))) =
      threeStrand ((α_ _ _ _).hom ≫ Spider.strandObj K q n a ◁ Spider.rungE K q n r b c b' c' ≫
        (α_ _ _ _).inv) (spiderUpTensor K q n t) := by
  -- Unfold the rung at position `1`.
  rw [spiderTensorRungE_finCons_succ, spiderTensorRungE_finCons_zero]
  dsimp only [spiderUpTensor_finCons]
  simp only [threeStrand, threeIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  monoidal

/-! ### 2. Serre relations (Eq. (5.5)) -/

/-- **Eq. (5.5)** of `arXiv:1210.6437v4` for $F$ in divided-power form: on a tensor product of
upward strands, $F_p F_{p'} F_p = F_{p'} F_p^{(2)} + F_p^{(2)} F_{p'}$ for $|p - p'| = 1$. -/
theorem spiderTensorRungF_serre :
    ∀ {m : ℕ} (p p' : Fin (m - 1)) (_hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
      {k l₁ l₂ l l₁' l₂' : Fin m → ℕ} (_hpos : 1 ≤ k ⟨p.val + 1, by omega⟩)
      (_h₁ : l₁ = natWeightAddR k p 1) (_h₂ : l₂ = natWeightAddR l₁ p' 1)
      (_h : l = natWeightAddR l₂ p 1) (_h₁' : l₁' = natWeightAddR k p' 1)
      (_h₂' : l₂' = natWeightAddR k p 2),
      spiderTensorRungF K q n p 1 k l₁ ≫ spiderTensorRungF K q n p' 1 l₁ l₂ ≫
          spiderTensorRungF K q n p 1 l₂ l =
        spiderTensorRungF K q n p' 1 k l₁' ≫ spiderTensorRungF K q n p 2 l₁' l +
          spiderTensorRungF K q n p 2 k l₂' ≫ spiderTensorRungF K q n p' 1 l₂' l
  | 0, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, ⟨0, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | m + 2, ⟨0, _⟩, ⟨j + 2, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only at hadj; omega
  | m + 2, ⟨i + 2, _⟩, ⟨0, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only at hadj; omega
  | m + 2, ⟨0, _⟩, ⟨1, hp'⟩, _, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁', h₂' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    have hb : 1 ≤ b := hpos
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ,
      Nat.sub_add_cancel hb] at h₂
    subst h₂
    simp only [natWeightAddR_cons_zero, Nat.add_assoc, Nat.reduceAdd] at h
    subst h
    simp only [spiderTensorRungF_threeStrand_zero, spiderTensorRungF_threeStrand_one]
    exact threeStrand_serre (by
      simpa only [Category.assoc] using
        Spider.rungF_serre_010 (K := K) (n := n) (a' := a + 2) (b₀ := b - 2) rfl (by omega)
          (by omega) (by omega)) _
  | m + 2, ⟨1, hp⟩, ⟨0, _⟩, _, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁', h₂' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    have hc : 1 ≤ c := hpos
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightAddR_cons_zero, Nat.add_sub_cancel] at h₂
    subst h₂
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ, Nat.sub_sub,
      Nat.reduceAdd] at h
    subst h
    simp only [spiderTensorRungF_threeStrand_zero, spiderTensorRungF_threeStrand_one]
    refine (threeStrand_serre (by
      simpa only [Category.assoc] using
        Spider.rungF_serre_101 (K := K) (n := n) (by omega) rfl rfl rfl) _).trans
      (add_comm _ _)
  | m + 2, ⟨i + 1, hp⟩, ⟨j + 1, hp'⟩, hadj, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁',
      h₂' => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightAddR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightAddR_cons_succ] at h₂
    subst h₂
    simp only [natWeightAddR_cons_succ] at h
    subst h
    simp only [spiderTensorRungF_finCons_succ]
    exact whiskerLeft_serre (spiderTensorRungF_serre ⟨i, by omega⟩ ⟨j, by omega⟩
      (by dsimp only at hadj ⊢; omega) hpos rfl rfl rfl rfl rfl) _

/-- **Eq. (5.5)** of `arXiv:1210.6437v4` for $E$ in divided-power form: on a tensor product of
upward strands, $E_p E_{p'} E_p = E_{p'} E_p^{(2)} + E_p^{(2)} E_{p'}$ for $|p - p'| = 1$. -/
theorem spiderTensorRungE_serre :
    ∀ {m : ℕ} (p p' : Fin (m - 1)) (_hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
      {k l₁ l₂ l l₁' l₂' : Fin m → ℕ} (_hpos : 1 ≤ k ⟨p.val, by omega⟩)
      (_h₁ : l₁ = natWeightSubR k p 1) (_h₂ : l₂ = natWeightSubR l₁ p' 1)
      (_h : l = natWeightSubR l₂ p 1) (_h₁' : l₁' = natWeightSubR k p' 1)
      (_h₂' : l₂' = natWeightSubR k p 2),
      spiderTensorRungE K q n p 1 k l₁ ≫ spiderTensorRungE K q n p' 1 l₁ l₂ ≫
          spiderTensorRungE K q n p 1 l₂ l =
        spiderTensorRungE K q n p' 1 k l₁' ≫ spiderTensorRungE K q n p 2 l₁' l +
          spiderTensorRungE K q n p 2 k l₂' ≫ spiderTensorRungE K q n p' 1 l₂' l
  | 0, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, ⟨0, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | m + 2, ⟨0, _⟩, ⟨j + 2, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only at hadj; omega
  | m + 2, ⟨i + 2, _⟩, ⟨0, _⟩, hadj, _, _, _, _, _, _, _, _, _, _, _, _ => by
    dsimp only at hadj; omega
  | m + 2, ⟨0, _⟩, ⟨1, hp'⟩, _, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁', h₂' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    have ha : 1 ≤ a := hpos
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ,
      Nat.add_sub_cancel] at h₂
    subst h₂
    simp only [natWeightSubR_cons_zero, Nat.sub_sub, Nat.reduceAdd] at h
    subst h
    simp only [spiderTensorRungE_threeStrand_zero, spiderTensorRungE_threeStrand_one]
    refine (threeStrand_serre (by
      simpa only [Category.assoc] using
        Spider.rungE_serre_010 (K := K) (n := n) (by omega) rfl rfl rfl) _).trans
      (add_comm _ _)
  | m + 2, ⟨1, hp⟩, ⟨0, _⟩, _, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁', h₂' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    have hb : 1 ≤ b := hpos
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightSubR_cons_zero, Nat.sub_add_cancel hb] at h₂
    subst h₂
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ, Nat.add_assoc,
      Nat.reduceAdd] at h
    subst h
    simp only [spiderTensorRungE_threeStrand_zero, spiderTensorRungE_threeStrand_one]
    exact threeStrand_serre (by
      simpa only [Category.assoc] using
        Spider.rungE_serre_101 (K := K) (n := n) (b₀ := b - 2) rfl (by omega) (by omega)
          (by omega)) _
  | m + 2, ⟨i + 1, hp⟩, ⟨j + 1, hp'⟩, hadj, k, l₁, l₂, l, l₁', l₂', hpos, h₁, h₂, h, h₁',
      h₂' => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_succ] at h₁ h₁' h₂'
    subst h₁ h₁' h₂'
    simp only [natWeightSubR_cons_succ] at h₂
    subst h₂
    simp only [natWeightSubR_cons_succ] at h
    subst h
    simp only [spiderTensorRungE_finCons_succ]
    exact whiskerLeft_serre (spiderTensorRungE_serre ⟨i, by omega⟩ ⟨j, by omega⟩
      (by dsimp only at hadj ⊢; omega) hpos rfl rfl rfl rfl rfl) _

/-! ### 3. Commutation of $E$ and $F$ at distinct positions (Eqs. (5.1), (5.2)) -/

/-- **Eqs. (5.1), (5.2)** of `arXiv:1210.6437v4` and distant isotopy: on a tensor product of
upward strands, the rungs $E_{p'}^{(s)}$ and $F_p^{(r)}$ commute for $p \ne p'$. -/
theorem spiderTensorRung_comm_EF :
    ∀ {m : ℕ} (p p' : Fin (m - 1)) (_hne : p ≠ p') (r s : ℕ) {k l l' l'' : Fin m → ℕ}
      (_hsum : p.val + 1 = p'.val →
        r + s ≤ k ⟨p.val + 1, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ ≤ n)
      (_hsum' : p'.val + 1 = p.val → k ⟨p'.val + 1, by omega⟩ + r + s ≤ n)
      (_hl : l = natWeightSubR k p' s) (_hl' : l' = natWeightAddR k p r)
      (_hl'' : l'' = natWeightAddR l p r),
      spiderTensorRungE K q n p' s k l ≫ spiderTensorRungF K q n p r l l'' =
        spiderTensorRungF K q n p r k l' ≫ spiderTensorRungE K q n p' s l' l''
  | 0, p, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, ⟨0, _⟩, hne, _, _, _, _, _, _, _, _, _, _, _ => (hne rfl).elim
  | m + 2, ⟨1, hp⟩, ⟨0, _⟩, _, r, s, k, l, l', l'', _, _, hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    simp only [natWeightSubR_cons_zero, natWeightAddR_cons_zero,
      natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungF_threeStrand_one, spiderTensorRungE_threeStrand_zero]
    exact threeStrand_comm (by
      simpa only [Category.assoc] using
        Spider.rungE_whiskerRight_comp_rungF (K := K) (n := n) (b' := b + s + r)
          (Nat.add_comm s b) rfl rfl) _
  | m + 2, ⟨0, _⟩, ⟨1, hp'⟩, _, r, s, k, l, l', l'', hsum, _, hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b, c, t, rfl⟩ := exists_eq_finCons₃ k
    obtain ⟨hrs, -⟩ : r + s ≤ b ∧ b ≤ n := hsum rfl
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ,
      natWeightAddR_cons_zero] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_zero] at hl''
    subst hl''
    simp only [spiderTensorRungF_threeStrand_zero, spiderTensorRungE_threeStrand_one]
    refine Eq.symm (threeStrand_comm (by
      simpa only [Category.assoc] using
        Spider.rungF_whiskerRight_comp_rungE (K := K) (n := n) (r := r) (s := s) (a := a)
          (b := b) (b' := b - s - r) (b₂ := b - s) (b₁ := b - r) (by omega) (by omega)
          (by omega)) _)
  | m + 2, ⟨i + 2, hp⟩, ⟨0, _⟩, _, r, s, k, l, l', l'', _, _, hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_zero, natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungE_finCons_zero, spiderTensorRungF_finCons_succ]
    exact conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _
  | m + 2, ⟨0, _⟩, ⟨j + 2, hp'⟩, _, r, s, k, l, l', l'', _, _, hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_succ, natWeightAddR_cons_zero] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_zero] at hl''
    subst hl''
    simp only [spiderTensorRungF_finCons_zero, spiderTensorRungE_finCons_succ]
    exact (conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _).symm
  | m + 2, ⟨i + 1, hp⟩, ⟨j + 1, hp'⟩, hne, r, s, k, l, l', l'', hsum, hsum', hl, hl', hl'' => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_succ, natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungF_finCons_succ, spiderTensorRungE_finCons_succ]
    exact whiskerLeft_comm (spiderTensorRung_comm_EF ⟨i, by omega⟩ ⟨j, by omega⟩
      (fun h ↦ hne (by simpa only [Fin.mk.injEq, Nat.add_right_cancel_iff] using h)) r s
      (fun h ↦ hsum (by dsimp only at h ⊢; omega))
      (fun h ↦ hsum' (by dsimp only at h ⊢; omega)) rfl rfl rfl) _

/-! ### 4. The square switch (Eq. (2.10)) on a tensor product of strands -/

/-- A relation expressing a two-step composite as a linear combination of two-step composites is
preserved by left whiskering. -/
theorem whiskerLeft_switch {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] {P P₁ P' : C} {ι : Type*}
    {S : Finset ι} {c : ι → K} {P₂ : ι → C} {X₁ : P ⟶ P₁} {X₂ : P₁ ⟶ P'} {Y₁ : ∀ i, P ⟶ P₂ i}
    {Y₂ : ∀ i, P₂ i ⟶ P'} (h : X₁ ≫ X₂ = ∑ i ∈ S, c i • (Y₁ i ≫ Y₂ i)) (A : C) :
    A ◁ X₁ ≫ A ◁ X₂ = ∑ i ∈ S, c i • (A ◁ Y₁ i ≫ A ◁ Y₂ i) := by
  simp only [← MonoidalCategory.whiskerLeft_comp, h, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul]

/-- A relation expressing a two-step composite on two tensor factors as a linear combination of
two-step composites holds on three. -/
theorem conj_whiskerRight_switch {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] {A B A₁ B₁ A' B' : C}
    {ι : Type*} {S : Finset ι} {c : ι → K} {A₂ B₂ : ι → C} {X₁ : A ⊗ B ⟶ A₁ ⊗ B₁}
    {X₂ : A₁ ⊗ B₁ ⟶ A' ⊗ B'} {Y₁ : ∀ i, A ⊗ B ⟶ A₂ i ⊗ B₂ i} {Y₂ : ∀ i, A₂ i ⊗ B₂ i ⟶ A' ⊗ B'}
    (h : X₁ ≫ X₂ = ∑ i ∈ S, c i • (Y₁ i ≫ Y₂ i)) (T : C) :
    ((α_ _ _ _).inv ≫ X₁ ▷ T ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ X₂ ▷ T ≫ (α_ _ _ _).hom =
      ∑ i ∈ S, c i • (((α_ _ _ _).inv ≫ Y₁ i ▷ T ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ Y₂ i ▷ T ≫ (α_ _ _ _).hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h,
    whiskerRight_sum, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]

/-- **Eq. (2.10)** of `arXiv:1210.6437v4`, the square switch, on a tensor product of upward
strands: $F_p^{(r)} E_p^{(s)} = \sum_t \begin{bmatrix} k_p - k_{p+1} + r - s \\ t
\end{bmatrix}_q E_p^{(s - t)} F_p^{(r - t)}$ from $\underline{k}$ to the weight $\underline{l}$
with $l_p = k_p - s + r$ and $l_{p+1} = k_{p+1} + s - r$, when the labels of $\underline{k}$ and
$\underline{l}$ at $p$ and $p + 1$ lie in $[0, n]$. When the intermediate weight of the
left-hand side has a label outside $[0, n]$ both sides vanish. -/
theorem spiderTensorRung_switch :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r s : ℕ) {k l₁ l : Fin m → ℕ}
      (_hkn : k ⟨p.val, by omega⟩ ≤ n) (_hkn' : k ⟨p.val + 1, by omega⟩ ≤ n)
      (_hln : l ⟨p.val, by omega⟩ ≤ n) (_hln' : l ⟨p.val + 1, by omega⟩ ≤ n)
      (_hp : l ⟨p.val, by omega⟩ + s = k ⟨p.val, by omega⟩ + r)
      (_hp' : l ⟨p.val + 1, by omega⟩ + r = k ⟨p.val + 1, by omega⟩ + s)
      (_hj : ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p.val + 1 → l j = k j)
      (_hl₁ : l₁ = natWeightSubR k p s),
      spiderTensorRungE K q n p s k l₁ ≫ spiderTensorRungF K q n p r l₁ l =
        ∑ t ∈ Finset.range (min r s + 1),
          qBinom q ((k ⟨p.val, by omega⟩ : ℤ) - k ⟨p.val + 1, by omega⟩ + r - s) t •
            (spiderTensorRungF K q n p (r - t) k (natWeightAddR k p (r - t)) ≫
              spiderTensorRungE K q n p (s - t) (natWeightAddR k p (r - t)) l)
  | 0, p, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, s, k, l₁, l, hkn, hkn', hln, hln', hp, hp', hj, hl₁ => by
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    obtain ⟨a', l, rfl⟩ := exists_eq_finCons l
    obtain ⟨b', t', rfl⟩ := exists_eq_finCons l
    obtain rfl : t' = t := funext fun j ↦ hj j.succ.succ (by simp) (by simp)
    simp only [natWeightSubR_cons_zero] at hl₁
    subst hl₁
    dsimp only [natWeightAddR_cons_zero]
    simp only [spiderTensorRungE_finCons_zero, spiderTensorRungF_finCons_zero]
    exact conj_whiskerRight_switch
      (Spider.rungE_comp_rungF (n := n) hp hp') _
  | m + 2, ⟨i + 1, hi⟩, r, s, k, l₁, l, hkn, hkn', hln, hln', hp, hp', hj, hl₁ => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    obtain ⟨a', t', rfl⟩ := exists_eq_finCons l
    obtain rfl : a' = a := hj 0 (by simp) (by simp)
    simp only [natWeightSubR_cons_succ] at hl₁
    subst hl₁
    dsimp only [natWeightAddR_cons_succ]
    simp only [spiderTensorRungE_finCons_succ, spiderTensorRungF_finCons_succ]
    exact whiskerLeft_switch (spiderTensorRung_switch ⟨i, by omega⟩ r s hkn hkn' hln hln'
      hp hp' (fun j h1 h2 ↦ hj j.succ (by simpa using h1) (by simpa using h2)) rfl) _

end SpiderTensorSerre

end Papers.arxiv_1210_6437

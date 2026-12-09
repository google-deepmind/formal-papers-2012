/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderPrepend

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left Padding and `0`/`n`-Strand Swap Ladders

Defines `padZero`, `padTop`, `pad0n`, their canonical unitor isomorphisms `padIso`, and
`IsLadderIso`, and proves that sliding `0`- and `n`-strands past arbitrary $n$-bounded weight
blocks is realized by invertible ladder morphisms in `LadderCat`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section PaddingAndSwaps

variable {K : Type u} [Field K] {q : K}

private theorem eqToIso_hom_comp {C : Type*} [Category* C] {A B D : C}
    (h1 : A = B) (h2 : B = D) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

private theorem eqToIso_hom_comp_assoc {C : Type*} [Category* C] {A B D E : C}
    (h1 : A = B) (h2 : B = D) (f : D ⟶ E) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom ≫ f = (eqToIso (h1.trans h2)).hom ≫ f := by
  subst h1 h2; simp

/-- Prepend `a` zero-strands on the left of `k`. -/
@[expose] def padZero : ∀ (a : ℕ) {m : ℕ}, (Fin m → ℕ) → (Fin (m + a) → ℕ)
  | 0, _, k => k
  | a + 1, _, k => finCons 0 (padZero a k)

/-- Prepend `b` top (`n`)-strands on the left of `k`. -/
@[expose] def padTop (n : ℕ) : ∀ (b : ℕ) {m : ℕ}, (Fin m → ℕ) → (Fin (m + b) → ℕ)
  | 0, _, k => k
  | b + 1, _, k => finCons n (padTop n b k)

/-- Left-pad `k` with `a` zero-strands followed by `b` `n`-strands (`0^a, n^b, k`). -/
@[expose] def pad0n (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) : Fin ((m + b) + a) → ℕ :=
  padZero a (padTop n b k)

theorem padZero_le {n m : ℕ} :
    ∀ (a : ℕ) {k : Fin m → ℕ}, (∀ i, k i ≤ n) → ∀ i, padZero a k i ≤ n
  | 0, _, hk => hk
  | a + 1, _, hk => fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact Nat.zero_le n
    | succ i' => exact padZero_le a hk ⟨i', Nat.lt_of_succ_lt_succ hi⟩

theorem padTop_le {n m : ℕ} :
    ∀ (b : ℕ) {k : Fin m → ℕ}, (∀ i, k i ≤ n) → ∀ i, padTop n b k i ≤ n
  | 0, _, hk => hk
  | b + 1, _, hk => fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact le_rfl
    | succ i' => exact padTop_le b hk ⟨i', Nat.lt_of_succ_lt_succ hi⟩

theorem pad0n_le {n m : ℕ} (a b : ℕ) {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    ∀ i, pad0n n a b k i ≤ n :=
  padZero_le a (padTop_le b hk)

theorem sum_padZero :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ), ∑ i : Fin (m + a), padZero a k i = ∑ i : Fin m, k i
  | 0, _, _ => rfl
  | a + 1, m, k => by
    change ∑ i : Fin ((m + a) + 1), finCons 0 (padZero a k) i = ∑ i : Fin m, k i
    rw [Fin.sum_univ_succ (n := m + a)]
    simp only [finCons_zero, finCons_succ, zero_add]
    exact sum_padZero a k

theorem sum_padTop (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      ∑ i : Fin (m + b), padTop n b k i = b * n + ∑ i : Fin m, k i
  | 0, _, _ => by simp [padTop]
  | b + 1, m, k => by
    change ∑ i : Fin ((m + b) + 1), finCons n (padTop n b k) i = _
    rw [Fin.sum_univ_succ (n := m + b)]
    simp only [finCons_zero, finCons_succ]
    rw [sum_padTop n b k]; ring

theorem sum_pad0n (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    ∑ i : Fin ((m + b) + a), pad0n n a b k i = b * n + ∑ i : Fin m, k i := by
  rw [pad0n, sum_padZero, sum_padTop]

/-- Canonical unitor isomorphism eliminating a single leading `0`-strand. -/
@[expose]
def elimZeroIso (K : Type u) [Field K] (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (finCons 0 k) ≅ spiderUpTensor K q n k :=
  (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)) ⊗ᵢ Iso.refl _) ≪≫
    λ_ (spiderUpTensor K q n k)

/-- Canonical unitor isomorphism eliminating a single leading `n`-strand. -/
@[expose]
def elimTopIso (K : Type u) [Field K] (q : K) (n : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (finCons n k) ≅ spiderUpTensor K q n k :=
  (eqToIso (Spider.strandObj_top (K := K) (q := q) (n := n)) ⊗ᵢ Iso.refl _) ≪≫
    λ_ (spiderUpTensor K q n k)

/-- Canonical unitor isomorphism eliminating `a` leading `0`-strands. -/
@[expose]
def padZeroIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (a : ℕ) {m : ℕ} (k : Fin m → ℕ),
      spiderUpTensor K q n (padZero a k) ≅ spiderUpTensor K q n k
  | 0, _, k => Iso.refl (spiderUpTensor K q n k)
  | a + 1, _, k => elimZeroIso K q n (padZero a k) ≪≫ padZeroIso K q n a k

/-- Canonical unitor isomorphism eliminating `b` leading `n`-strands. -/
@[expose]
def padTopIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (b : ℕ) {m : ℕ} (k : Fin m → ℕ),
      spiderUpTensor K q n (padTop n b k) ≅ spiderUpTensor K q n k
  | 0, _, k => Iso.refl (spiderUpTensor K q n k)
  | b + 1, _, k => elimTopIso K q n (padTop n b k) ≪≫ padTopIso K q n b k

/-- Canonical unitor isomorphism eliminating `a` leading `0`-strands and `b` leading `n`-strands. -/
@[expose]
def padIso (K : Type u) [Field K] (q : K) (n : ℕ) (a b : ℕ) {m : ℕ} (k : Fin m → ℕ) :
    spiderUpTensor K q n (pad0n n a b k) ≅ spiderUpTensor K q n k :=
  padZeroIso K q n a (padTop n b k) ≪≫ padTopIso K q n b k

/-- An isomorphism `e : spiderUpTensor k ≅ spiderUpTensor l` (between equal-length tuples, allowing
propositionally equal lengths `hm : m₁ = m₂`) whose `hom` and `inv` both lie in the image of
`ladderToSpider`. -/
@[expose]
def IsLadderIso (K : Type u) [Field K] (q : K) (n : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l) : Prop :=
  ∃ (hm : m₁ = m₂),
    let l' : Fin m₁ → ℕ := fun i ↦ l ⟨i.1, hm ▸ i.2⟩
    ∃ (hk : IsNBounded n (natToGlWeight k)) (hl' : IsNBounded n (natToGlWeight l'))
      (E₁ : LadderCat.ofWeight (natToGlWeight k) hk ⟶
        (LadderCat.ofWeight (natToGlWeight l') hl' : LadderCat K m₁ n))
      (E₂ : LadderCat.ofWeight (natToGlWeight l') hl' ⟶
        (LadderCat.ofWeight (natToGlWeight k) hk : LadderCat K m₁ n)),
      (ladderToSpider K q m₁ n).map E₁ ≫
        (eqToIso (spiderUpTensorCast hm l' l (fun _ ↦ rfl))).hom = e.hom ∧
      (eqToIso (spiderUpTensorCast hm l' l (fun _ ↦ rfl))).inv ≫
        (ladderToSpider K q m₁ n).map E₂ = e.inv

private theorem elimZeroIso_natural {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (Spider.strandObj K q n 0 .up ◁ f) ≫ (elimZeroIso K q n l).hom =
      (elimZeroIso K q n k).hom ≫ f := by
  have hgen : ∀ {Z A B : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (g : A ⟶ B),
      (Z ◁ g) ≫ (((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) =
      (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ g := by
    intro Z A B hZ g; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact leftUnitor_naturality g
  exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n)) f

private theorem elimTopIso_natural {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (Spider.strandObj K q n n .up ◁ f) ≫ (elimTopIso K q n l).hom =
      (elimTopIso K q n k).hom ≫ f := by
  have hgen : ∀ {Z A B : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (g : A ⟶ B),
      (Z ◁ g) ≫ (((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) =
      (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ g := by
    intro Z A B hZ g; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact leftUnitor_naturality g
  exact hgen (Spider.strandObj_top (K := K) (q := q) (n := n)) f

private theorem comp_assoc_3_1 {C : Type*} [Category* C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  simp only [Category.assoc]

private theorem comp_assoc_pad {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    a ≫ (b ≫ c) ≫ d ≫ e = ((a ≫ b) ≫ c ≫ d) ≫ e := by
  simp only [Category.assoc]

private theorem smul_smul_comp_cancel {n : ℕ} {X Y Z : Spider K q n} {s : K}
    (hs : s * s = 1) (f : X ⟶ Y) (g : Y ⟶ Z) :
    s • ((s • f) ≫ g) = f ≫ g := by
  rw [Linear.smul_comp, smul_smul, hs, one_smul]

private theorem swap_iso_hom_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' T : C} (e : A ⊗ B ≅ A' ⊗ B') :
    ((α_ A B T).symm ≪≫ (e ⊗ᵢ Iso.refl T) ≪≫ α_ A' B' T).hom =
      (α_ A B T).inv ≫ (e.hom ▷ T) ≫ (α_ A' B' T).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom,
    MonoidalCategory.tensorHom_id]

private theorem swap_iso_inv_eq {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' T : C} (e : A ⊗ B ≅ A' ⊗ B') :
    ((α_ A B T).symm ≪≫ (e ⊗ᵢ Iso.refl T) ≪≫ α_ A' B' T).inv =
      (α_ A' B' T).inv ≫ (e.inv ▷ T) ≫ (α_ A B T).hom := by
  simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv,
    MonoidalCategory.tensorHom_id, Category.assoc]

private theorem comp_assoc_swap {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

private theorem assoc_cast_cancel_right {n m : ℕ} {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (t : Fin m → ℕ) (hfull : spiderUpTensor K q n (finCons a (finCons b t)) =
      spiderUpTensor K q n (finCons a' (finCons b' t))) :
    (((eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) ha.symm)).hom ⊗ₘ
        (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hb.symm)).hom) ▷
        spiderUpTensor K q n t) ≫
      (α_ (Spider.strandObj K q n a .up) (Spider.strandObj K q n b .up)
        (spiderUpTensor K q n t)).hom ≫
      (eqToIso hfull).hom =
      (α_ (Spider.strandObj K q n a' .up) (Spider.strandObj K q n b' .up)
        (spiderUpTensor K q n t)).hom := by
  subst ha hb
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact Category.comp_id _

private theorem functor_map_eqToHom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = (eqToIso (congrArg F.obj h)).hom := by
  subst h; simp

private theorem whiskerLeft_eqToIso_hom {C : Type*} [Category* C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ (eqToIso h).hom = (eqToIso (congrArg (X ⊗ ·) h)).hom := by
  subst h; simp

theorem IsLadderIso.of_same_len {n m : ℕ} {k l : Fin m → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l}
    (hk : IsNBounded n (natToGlWeight k)) (hl : IsNBounded n (natToGlWeight l))
    (E₁ : LadderCat.ofWeight (natToGlWeight k) hk ⟶
      (LadderCat.ofWeight (natToGlWeight l) hl : LadderCat K m n))
    (E₂ : LadderCat.ofWeight (natToGlWeight l) hl ⟶
      (LadderCat.ofWeight (natToGlWeight k) hk : LadderCat K m n))
    (h1 : (ladderToSpider K q m n).map E₁ = e.hom)
    (h2 : (ladderToSpider K q m n).map E₂ = e.inv) :
    IsLadderIso K q n k l e :=
  ⟨rfl, hk, hl, E₁, E₂, (Category.comp_id _).trans h1, (Category.id_comp _).trans h2⟩

theorem IsLadderIso.refl {n m : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    IsLadderIso K q n k k (Iso.refl (spiderUpTensor K q n k)) :=
  IsLadderIso.of_same_len (isNBounded_natToGlWeight hk) (isNBounded_natToGlWeight hk)
    (𝟙 _) (𝟙 _) ((ladderToSpider K q m n).map_id _) ((ladderToSpider K q m n).map_id _)

theorem IsLadderIso.symm {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l}
    (h : IsLadderIso K q n k l e) : IsLadderIso K q n l k e.symm := by
  rcases h with ⟨hm, hk, hl', E₁, E₂, h1, h2⟩
  subst hm
  exact IsLadderIso.of_same_len hl' hk E₂ E₁
    ((Category.id_comp _).symm.trans h2) ((Category.comp_id _).symm.trans h1)

theorem IsLadderIso.trans {n m₁ m₂ m₃ : ℕ}
    {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ} {k₃ : Fin m₃ → ℕ}
    {e₁ : spiderUpTensor K q n k₁ ≅ spiderUpTensor K q n k₂}
    {e₂ : spiderUpTensor K q n k₂ ≅ spiderUpTensor K q n k₃}
    (h₁ : IsLadderIso K q n k₁ k₂ e₁) (h₂ : IsLadderIso K q n k₂ k₃ e₂) :
    IsLadderIso K q n k₁ k₃ (e₁ ≪≫ e₂) := by
  rcases h₁ with ⟨hm1, hk₁, hk₂, E₁, E₁', h1, h1'⟩
  subst hm1
  rcases h₂ with ⟨hm2, hk₂', hk₃, E₂, E₂', h2, h2'⟩
  subst hm2
  have h1c : (ladderToSpider K q m₁ n).map E₁ = e₁.hom := (Category.comp_id _).symm.trans h1
  have h1'c : (ladderToSpider K q m₁ n).map E₁' = e₁.inv := (Category.id_comp _).symm.trans h1'
  have h2c : (ladderToSpider K q m₁ n).map E₂ = e₂.hom := (Category.comp_id _).symm.trans h2
  have h2'c : (ladderToSpider K q m₁ n).map E₂' = e₂.inv := (Category.id_comp _).symm.trans h2'
  refine IsLadderIso.of_same_len hk₁ hk₃ (E₁ ≫ E₂) (E₂' ≫ E₁') ?_ ?_
  · exact ((ladderToSpider K q m₁ n).map_comp E₁ E₂).trans
      ((congrArg (· ≫ _) h1c).trans (congrArg (_ ≫ ·) h2c))
  · exact ((ladderToSpider K q m₁ n).map_comp E₂' E₁').trans
      ((congrArg (· ≫ _) h2'c).trans (congrArg (_ ≫ ·) h1'c))

theorem IsLadderIso.cons {n m₁ m₂ : ℕ} (a : ℕ) (ha : a ≤ n)
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l}
    (he : IsLadderIso K q n k l e) :
    IsLadderIso K q n (finCons a k) (finCons a l)
      (Iso.refl (Spider.strandObj K q n a .up) ⊗ᵢ e) := by
  rcases he with ⟨hm, hk, hl, E₁, E₂, h1, h2⟩
  subst hm
  have h1c : (ladderToSpider K q m₁ n).map E₁ = e.hom := (Category.comp_id _).symm.trans h1
  have h2c : (ladderToSpider K q m₁ n).map E₂ = e.inv := (Category.id_comp _).symm.trans h2
  have hk' : IsNBounded n (natToGlWeight (finCons a k)) :=
    natToGlWeight_finCons a k ▸
      isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hk
  have hl' : IsNBounded n (natToGlWeight (finCons a l)) :=
    natToGlWeight_finCons a l ▸
      isNBounded_glCons ⟨Int.natCast_nonneg a, Int.ofNat_le.mpr ha⟩ hl
  let E₁' : LadderCat.ofWeight (natToGlWeight (finCons a k)) hk' ⟶
      (LadderCat.ofWeight (natToGlWeight (finCons a l)) hl' : LadderCat K (m₁ + 1) n) :=
    eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a k) hk' _) ≫
      (ladderCons K a ha).map E₁ ≫
      eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a l).symm _ hl')
  let E₂' : LadderCat.ofWeight (natToGlWeight (finCons a l)) hl' ⟶
      (LadderCat.ofWeight (natToGlWeight (finCons a k)) hk' : LadderCat K (m₁ + 1) n) :=
    eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a l) hl' _) ≫
      (ladderCons K a ha).map E₂ ≫
      eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a k).symm _ hk')
  refine IsLadderIso.of_same_len hk' hl' E₁' E₂' ?_ ?_
  · have hnat := ladderToSpider_map_cons K (q := q) a ha E₁
    have hm1 : (ladderToSpider K q (m₁ + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a k) hk' _)) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight k) hk)).symm).hom :=
      functor_map_eqToHom (ladderToSpider K q (m₁ + 1) n) _
    have hm2 : (ladderToSpider K q (m₁ + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a l).symm _ hl')) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight l) hl))).hom :=
      functor_map_eqToHom (ladderToSpider K q (m₁ + 1) n) _
    have hcomp : (ladderToSpider K q (m₁ + 1) n).map E₁' =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight k) hk)).symm).hom ≫
        (ladderToSpider K q (m₁ + 1) n).map ((ladderCons K a ha).map E₁) ≫
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight l) hl))).hom :=
      ((ladderToSpider K q (m₁ + 1) n).map_comp _ _).trans
        ((congrArg (· ≫ _) hm1).trans
          (congrArg (_ ≫ ·) (((ladderToSpider K q (m₁ + 1) n).map_comp _ _).trans
            (congrArg (_ ≫ ·) hm2))))
    have hstep := congrArg ((eqToIso (ladderToSpider_cons_obj K (q := q) a ha
      (LadderCat.ofWeight (natToGlWeight k) hk)).symm).hom ≫ ·) hnat
    have hstep2 : (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
        (LadderCat.ofWeight (natToGlWeight k) hk)).symm).hom ≫
        (ladderToSpider K q (m₁ + 1) n).map ((ladderCons K a ha).map E₁) ≫
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight l) hl))).hom =
        Spider.strandObj K q n a .up ◁ (ladderToSpider K q m₁ n).map E₁ := by
      simpa only [Category.assoc, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
        Category.id_comp] using hstep
    exact hcomp.trans (hstep2.trans
      ((congrArg (Spider.strandObj K q n a .up ◁ ·) h1c).trans
        (MonoidalCategory.id_tensorHom _ _).symm))
  · have hnat := ladderToSpider_map_cons K (q := q) a ha E₂
    have hm1 : (ladderToSpider K q (m₁ + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a l) hl' _)) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight l) hl)).symm).hom :=
      functor_map_eqToHom (ladderToSpider K q (m₁ + 1) n) _
    have hm2 : (ladderToSpider K q (m₁ + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons a k).symm _ hk')) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight k) hk))).hom :=
      functor_map_eqToHom (ladderToSpider K q (m₁ + 1) n) _
    have hcomp : (ladderToSpider K q (m₁ + 1) n).map E₂' =
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight l) hl)).symm).hom ≫
        (ladderToSpider K q (m₁ + 1) n).map ((ladderCons K a ha).map E₂) ≫
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight k) hk))).hom :=
      ((ladderToSpider K q (m₁ + 1) n).map_comp _ _).trans
        ((congrArg (· ≫ _) hm1).trans
          (congrArg (_ ≫ ·) (((ladderToSpider K q (m₁ + 1) n).map_comp _ _).trans
            (congrArg (_ ≫ ·) hm2))))
    have hstep := congrArg ((eqToIso (ladderToSpider_cons_obj K (q := q) a ha
      (LadderCat.ofWeight (natToGlWeight l) hl)).symm).hom ≫ ·) hnat
    have hstep2 : (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
        (LadderCat.ofWeight (natToGlWeight l) hl)).symm).hom ≫
        (ladderToSpider K q (m₁ + 1) n).map ((ladderCons K a ha).map E₂) ≫
        (eqToIso (ladderToSpider_cons_obj K (q := q) a ha
          (LadderCat.ofWeight (natToGlWeight k) hk))).hom =
        Spider.strandObj K q n a .up ◁ (ladderToSpider K q m₁ n).map E₂ := by
      simpa only [Category.assoc, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
        Category.id_comp] using hstep
    exact hcomp.trans (hstep2.trans
      ((congrArg (Spider.strandObj K q n a .up ◁ ·) h2c).trans
        (MonoidalCategory.id_tensorHom _ _).symm))

/-! #### Elementary adjacent swaps (`0` right, `n` left) with coherence -/

/-- Single adjacent swap `0⁺ ⊗ x⁺ ⊗ T ≅ x⁺ ⊗ 0⁺ ⊗ T` is a ladder isomorphism. -/
theorem isLadderIso_swapZero_head {n m : ℕ} (x : ℕ) (hx : x ≤ n)
    (t : Fin m → ℕ) (ht : ∀ j, t j ≤ n) :
    IsLadderIso K q n (finCons 0 (finCons x t)) (finCons x (finCons 0 t))
      ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).symm ≪≫
        (swapZeroRightIso (K := K) (q := q) (n := n) x ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n t)) := by
  let k : Fin (m + 2) → ℕ := finCons 0 (finCons x t)
  let l : Fin (m + 2) → ℕ := finCons x (finCons 0 t)
  have hk : IsNBounded n (natToGlWeight k) := isNBounded_natToGlWeight fun ⟨j, hj⟩ ↦ by
    cases j with
    | zero => exact Nat.zero_le n
    | succ j' => cases j' with
      | zero => exact hx
      | succ j'' => exact ht ⟨j'', by omega⟩
  have hl : IsNBounded n (natToGlWeight l) := isNBounded_natToGlWeight fun ⟨j, hj⟩ ↦ by
    cases j with
    | zero => exact hx
    | succ j' => cases j' with
      | zero => exact Nat.zero_le n
      | succ j'' => exact ht ⟨j'', by omega⟩
  have hF : natToGlWeight k + x • simpleRoot (⟨0, by omega⟩ : Fin (m + 2 - 1)) =
      natToGlWeight l := by
    ext ⟨j, hj⟩; rw [add_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [k, l, natToGlWeight]
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [k, l, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ j'' =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_right_cancel_iff]
        dsimp only [k, l, natToGlWeight, finCons]
  have hE : natToGlWeight l - x • simpleRoot (⟨0, by omega⟩ : Fin (m + 2 - 1)) =
      natToGlWeight k := by
    ext ⟨j, hj⟩; rw [sub_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [k, l, natToGlWeight]
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [k, l, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ j'' =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_right_cancel_iff]
        dsimp only [k, l, natToGlWeight, finCons]
  let E₁ : LadderCat.ofWeight (natToGlWeight k) hk ⟶
      (LadderCat.ofWeight (natToGlWeight l) hl : LadderCat K (m + 2) n) :=
    LadderCat.rungF ⟨0, by omega⟩ x (natToGlWeight k) hk (isNBounded_of_eq hF hl) ≫
      eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hl) hl)
  let E₂ : LadderCat.ofWeight (natToGlWeight l) hl ⟶
      (LadderCat.ofWeight (natToGlWeight k) hk : LadderCat K (m + 2) n) :=
    LadderCat.rungE ⟨0, by omega⟩ x (natToGlWeight l) hl (isNBounded_of_eq hE hk) ≫
      eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hk) hk)
  refine IsLadderIso.of_same_len hk hl E₁ E₂ ?_ ?_
  · have hklF : natWeightAddR k ⟨0, by omega⟩ x = l := by
      ext ⟨j, hj⟩
      cases j with
      | zero => change 0 + x = x; omega
      | succ j' => cases j' with
        | zero => change x - x = 0; omega
        | succ j'' => rfl
    have hstep1 : (ladderToSpider K q (m + 2) n).map E₁ =
        spiderTensorLadderF K q n k ⟨0, by omega⟩ x ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom := by
      have h1 := ((ladderToSpider K q (m + 2) n).map_comp
        (LadderCat.rungF ⟨0, by omega⟩ x (natToGlWeight k) hk (isNBounded_of_eq hF hl))
        (eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hl) hl)))
      have h2 := h1.trans (congrArg (· ≫ _) (ladderToSpider_map_rungF _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q (m + 2) n) _))
      exact h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
    have hstep2 : spiderTensorLadderF K q n k ⟨0, by omega⟩ x =
        (α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).inv ≫
        (Spider.ladderF K q n 0 x x ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (0 + x) .up) (Spider.strandObj K q n (x - x) .up)
          (spiderUpTensor K q n t)).hom := rfl
    have hEq := assoc_cast_cancel_right (K := K) (q := q) (n := n)
      (Nat.zero_add x) (Nat.sub_self x) t (congrArg (spiderUpTensor K q n) hklF)
    have hstep3 : spiderTensorLadderF K q n k ⟨0, by omega⟩ x =
        (α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapZeroRightIso (K := K) (q := q) (n := n) x).hom ▷ spiderUpTensor K q n t) ≫
        (((eqToIso (by rw [Nat.zero_add])).hom ⊗ₘ
          (eqToIso (by rw [Nat.sub_self])).hom) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (0 + x) .up) (Spider.strandObj K q n (x - x) .up)
          (spiderUpTensor K q n t)).hom := by
      rw [hstep2, Spider.ladderF_zero_left x hx, MonoidalCategory.comp_whiskerRight, Category.assoc]
    have hstep4 := (congrArg (fun f ↦ f ≫ (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom)
      hstep3).trans ((comp_assoc_swap _ _ _ _ _).trans
        (congrArg ((α_ _ _ _).inv ≫ ·) (congrArg (((swapZeroRightIso x).hom ▷ _) ≫ ·) hEq)))
    exact hstep1.trans (hstep4.trans (swap_iso_hom_eq _).symm)
  · have hklE : natWeightSubR l ⟨0, by omega⟩ x = k := by
      ext ⟨j, hj⟩
      cases j with
      | zero => change x - x = 0; omega
      | succ j' => cases j' with
        | zero => change 0 + x = x; omega
        | succ j'' => rfl
    have hstep1 : (ladderToSpider K q (m + 2) n).map E₂ =
        spiderTensorLadderE K q n l ⟨0, by omega⟩ x ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom := by
      have h1 := ((ladderToSpider K q (m + 2) n).map_comp
        (LadderCat.rungE ⟨0, by omega⟩ x (natToGlWeight l) hl (isNBounded_of_eq hE hk))
        (eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hk) hk)))
      have h2 := h1.trans (congrArg (· ≫ _) (ladderToSpider_map_rungE _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q (m + 2) n) _))
      exact h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
    have hstep2 : spiderTensorLadderE K q n l ⟨0, by omega⟩ x =
        (α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n t)).inv ≫
        (Spider.ladderE K q n x 0 x ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (x - x) .up) (Spider.strandObj K q n (0 + x) .up)
          (spiderUpTensor K q n t)).hom := rfl
    have hEq := assoc_cast_cancel_right (K := K) (q := q) (n := n)
      (Nat.sub_self x) (Nat.zero_add x) t (congrArg (spiderUpTensor K q n) hklE)
    have hstep3 : spiderTensorLadderE K q n l ⟨0, by omega⟩ x =
        (α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapZeroRightIso (K := K) (q := q) (n := n) x).inv ▷ spiderUpTensor K q n t) ≫
        (((eqToIso (by rw [Nat.sub_self])).hom ⊗ₘ
          (eqToIso (by rw [Nat.zero_add])).hom) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (x - x) .up) (Spider.strandObj K q n (0 + x) .up)
          (spiderUpTensor K q n t)).hom := by
      rw [hstep2, Spider.ladderE_zero_right x hx, MonoidalCategory.comp_whiskerRight,
        Category.assoc]
    have hstep4 := (congrArg (fun f ↦ f ≫ (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom)
      hstep3).trans ((comp_assoc_swap _ _ _ _ _).trans
        (congrArg ((α_ _ _ _).inv ≫ ·) (congrArg (((swapZeroRightIso x).inv ▷ _) ≫ ·) hEq)))
    exact hstep1.trans (hstep4.trans (swap_iso_inv_eq _).symm)

/-- Coherence of `isLadderIso_swapZero_head` with `elimZeroIso`. -/
theorem swapZero_head_elim {n m : ℕ} (x : ℕ) (t : Fin m → ℕ) :
    ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n x .up)
        (spiderUpTensor K q n t)).symm ≪≫
      (swapZeroRightIso (K := K) (q := q) (n := n) x ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n 0 .up)
        (spiderUpTensor K q n t)).hom ≫
    (Spider.strandObj K q n x .up ◁ (elimZeroIso K q n t).hom) =
    (elimZeroIso K q n (finCons x t)).hom := by
  have hgen : ∀ {Z X T : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)),
      ((α_ Z X T).inv ≫
        ((((eqToIso hZ).hom ⊗ₘ 𝟙 X) ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫
          (𝟙 X ⊗ₘ (eqToIso hZ).inv)) ⊗ₘ 𝟙 T) ≫
        (α_ X Z T).hom) ≫
        (X ◁ (((eqToIso hZ).hom ⊗ₘ 𝟙 T) ≫ (λ_ T).hom)) =
      ((eqToIso hZ).hom ⊗ₘ 𝟙 (X ⊗ T)) ≫ (λ_ (X ⊗ T)).hom := by
    intro Z X T hZ; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]
    monoidal
  exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))

/-- Single adjacent swap `x⁺ ⊗ n⁺ ⊗ T ≅ n⁺ ⊗ x⁺ ⊗ T` is a ladder isomorphism. -/
theorem isLadderIso_swapTop_head (hq : IsGenericQuantumParameter q) {n m : ℕ}
    (x : ℕ) (hx : x ≤ n) (t : Fin m → ℕ) (ht : ∀ j, t j ≤ n) :
    IsLadderIso K q n (finCons x (finCons n t)) (finCons n (finCons x t))
      ((α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n t)).symm ≪≫
        (swapTopLeftIso (K := K) (q := q) (n := n) x ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)) := by
  let k : Fin (m + 2) → ℕ := finCons x (finCons n t)
  let l : Fin (m + 2) → ℕ := finCons n (finCons x t)
  have hk : IsNBounded n (natToGlWeight k) := isNBounded_natToGlWeight fun ⟨j, hj⟩ ↦ by
    cases j with
    | zero => exact hx
    | succ j' => cases j' with
      | zero => exact le_rfl
      | succ j'' => exact ht ⟨j'', by omega⟩
  have hl : IsNBounded n (natToGlWeight l) := isNBounded_natToGlWeight fun ⟨j, hj⟩ ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j' => cases j' with
      | zero => exact hx
      | succ j'' => exact ht ⟨j'', by omega⟩
  have hF : natToGlWeight k + (n - x) • simpleRoot (⟨0, by omega⟩ : Fin (m + 2 - 1)) =
      natToGlWeight l := by
    ext ⟨j, hj⟩; rw [add_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [k, l, natToGlWeight]; omega
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [k, l, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ j'' =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_right_cancel_iff]
        dsimp only [k, l, natToGlWeight, finCons]
  have hE : natToGlWeight l - (n - x) • simpleRoot (⟨0, by omega⟩ : Fin (m + 2 - 1)) =
      natToGlWeight k := by
    ext ⟨j, hj⟩; rw [sub_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [k, l, natToGlWeight]; omega
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [k, l, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ j'' =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_right_cancel_iff]
        dsimp only [k, l, natToGlWeight, finCons]
  let sgn : K := (-1 : K) ^ (x * (n - x))
  have hsgn2 : sgn * sgn = 1 := by
    dsimp only [sgn]; rw [← pow_add, ← two_mul, pow_mul]; simp
  let E₁ : LadderCat.ofWeight (natToGlWeight k) hk ⟶
      (LadderCat.ofWeight (natToGlWeight l) hl : LadderCat K (m + 2) n) :=
    sgn • (LadderCat.rungF ⟨0, by omega⟩ (n - x) (natToGlWeight k) hk (isNBounded_of_eq hF hl) ≫
      eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hl) hl))
  let E₂ : LadderCat.ofWeight (natToGlWeight l) hl ⟶
      (LadderCat.ofWeight (natToGlWeight k) hk : LadderCat K (m + 2) n) :=
    sgn • (LadderCat.rungE ⟨0, by omega⟩ (n - x) (natToGlWeight l) hl (isNBounded_of_eq hE hk) ≫
      eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hk) hk))
  refine IsLadderIso.of_same_len hk hl E₁ E₂ ?_ ?_
  · have hklF : natWeightAddR k ⟨0, by omega⟩ (n - x) = l := by
      ext ⟨j, hj⟩
      cases j with
      | zero => change x + (n - x) = n; omega
      | succ j' => cases j' with
        | zero => change n - (n - x) = x; omega
        | succ j'' => rfl
    have hstep1 : (ladderToSpider K q (m + 2) n).map E₁ =
        sgn • (spiderTensorLadderF K q n k ⟨0, by omega⟩ (n - x) ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom) := by
      have h0 := (ladderToSpider K q (m + 2) n).map_smul sgn
        (LadderCat.rungF ⟨0, by omega⟩ (n - x) (natToGlWeight k) hk (isNBounded_of_eq hF hl) ≫
          eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hl) hl))
      have h1 := ((ladderToSpider K q (m + 2) n).map_comp
        (LadderCat.rungF ⟨0, by omega⟩ (n - x) (natToGlWeight k) hk (isNBounded_of_eq hF hl))
        (eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hl) hl)))
      have h2 := h1.trans (congrArg (· ≫ _) (ladderToSpider_map_rungF _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q (m + 2) n) _))
      have h4 := h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
      exact h0.trans (congrArg (sgn • ·) h4)
    have hstep2 : spiderTensorLadderF K q n k ⟨0, by omega⟩ (n - x) =
        (α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n t)).inv ≫
        (Spider.ladderF K q n x n (n - x) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (x + (n - x)) .up) (Spider.strandObj K q n (n - (n - x)) .up)
          (spiderUpTensor K q n t)).hom := rfl
    have hEq := assoc_cast_cancel_right (K := K) (q := q) (n := n)
      (Nat.add_sub_of_le hx) (Nat.sub_sub_self hx) t (congrArg (spiderUpTensor K q n) hklF)
    have hstep3 : spiderTensorLadderF K q n k ⟨0, by omega⟩ (n - x) =
        sgn • ((α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).hom ▷ spiderUpTensor K q n t) ≫
        (((eqToIso (by rw [Nat.add_sub_of_le hx])).hom ⊗ₘ
          (eqToIso (by rw [Nat.sub_sub_self hx])).hom) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (x + (n - x)) .up) (Spider.strandObj K q n (n - (n - x)) .up)
          (spiderUpTensor K q n t)).hom) := by
      rw [hstep2, Spider.ladderF_top_right hq x hx]
      simp only [sgn, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        MonoidalCategory.comp_whiskerRight, Category.assoc]
      rfl
    have hstep4 : sgn • (spiderTensorLadderF K q n k ⟨0, by omega⟩ (n - x) ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom) =
        (α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).hom ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).hom := by
      have ha := congrArg (fun f ↦ sgn • (f ≫ (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom))
        hstep3
      exact ha.trans ((smul_smul_comp_cancel hsgn2 _ _).trans ((comp_assoc_swap _ _ _ _ _).trans
        (congrArg ((α_ _ _ _).inv ≫ ·) (congrArg (((swapTopLeftIso x).hom ▷ _) ≫ ·) hEq))))
    exact hstep1.trans (hstep4.trans (swap_iso_hom_eq _).symm)
  · have hklE : natWeightSubR l ⟨0, by omega⟩ (n - x) = k := by
      ext ⟨j, hj⟩
      cases j with
      | zero => change n - (n - x) = x; omega
      | succ j' => cases j' with
        | zero => change x + (n - x) = n; omega
        | succ j'' => rfl
    have hstep1 : (ladderToSpider K q (m + 2) n).map E₂ =
        sgn • (spiderTensorLadderE K q n l ⟨0, by omega⟩ (n - x) ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom) := by
      have h0 := (ladderToSpider K q (m + 2) n).map_smul sgn
        (LadderCat.rungE ⟨0, by omega⟩ (n - x) (natToGlWeight l) hl (isNBounded_of_eq hE hk) ≫
          eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hk) hk))
      have h1 := ((ladderToSpider K q (m + 2) n).map_comp
        (LadderCat.rungE ⟨0, by omega⟩ (n - x) (natToGlWeight l) hl (isNBounded_of_eq hE hk))
        (eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hk) hk)))
      have h2 := h1.trans (congrArg (· ≫ _) (ladderToSpider_map_rungE _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q (m + 2) n) _))
      have h4 := h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
      exact h0.trans (congrArg (sgn • ·) h4)
    have hstep2 : spiderTensorLadderE K q n l ⟨0, by omega⟩ (n - x) =
        (α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).inv ≫
        (Spider.ladderE K q n n x (n - x) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (n - (n - x)) .up) (Spider.strandObj K q n (x + (n - x)) .up)
          (spiderUpTensor K q n t)).hom := rfl
    have hEq := assoc_cast_cancel_right (K := K) (q := q) (n := n)
      (Nat.sub_sub_self hx) (Nat.add_sub_of_le hx) t (congrArg (spiderUpTensor K q n) hklE)
    have hstep3 : spiderTensorLadderE K q n l ⟨0, by omega⟩ (n - x) =
        sgn • ((α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).inv ▷ spiderUpTensor K q n t) ≫
        (((eqToIso (by rw [Nat.sub_sub_self hx])).hom ⊗ₘ
          (eqToIso (by rw [Nat.add_sub_of_le hx])).hom) ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n (n - (n - x)) .up) (Spider.strandObj K q n (x + (n - x)) .up)
          (spiderUpTensor K q n t)).hom) := by
      rw [hstep2, Spider.ladderE_top_left hq x hx]
      simp only [sgn, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        MonoidalCategory.comp_whiskerRight, Category.assoc]
      rfl
    have hstep4 : sgn • (spiderTensorLadderE K q n l ⟨0, by omega⟩ (n - x) ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom) =
        (α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
          (spiderUpTensor K q n t)).inv ≫
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).inv ▷ spiderUpTensor K q n t) ≫
        (α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n t)).hom := by
      have ha := congrArg (fun f ↦ sgn • (f ≫ (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom))
        hstep3
      exact ha.trans ((smul_smul_comp_cancel hsgn2 _ _).trans ((comp_assoc_swap _ _ _ _ _).trans
        (congrArg ((α_ _ _ _).inv ≫ ·) (congrArg (((swapTopLeftIso x).inv ▷ _) ≫ ·) hEq))))
    exact hstep1.trans (hstep4.trans (swap_iso_inv_eq _).symm)

/-- Coherence of `isLadderIso_swapTop_head` with `elimTopIso`. -/
theorem swapTop_head_elim {n m : ℕ} (x : ℕ) (t : Fin m → ℕ) :
    ((α_ (Spider.strandObj K q n x .up) (Spider.strandObj K q n n .up)
        (spiderUpTensor K q n t)).symm ≪≫
      (swapTopLeftIso (K := K) (q := q) (n := n) x ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n x .up)
        (spiderUpTensor K q n t)).hom ≫
    (elimTopIso K q n (finCons x t)).hom =
    Spider.strandObj K q n x .up ◁ (elimTopIso K q n t).hom := by
  have hgen : ∀ {Z X T : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)),
      ((α_ X Z T).inv ≫
        (((𝟙 X ⊗ₘ (eqToIso hZ).hom) ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫
          ((eqToIso hZ).inv ⊗ₘ 𝟙 X)) ⊗ₘ 𝟙 T) ≫
        (α_ Z X T).hom) ≫
        (((eqToIso hZ).hom ⊗ₘ 𝟙 (X ⊗ T)) ≫ (λ_ (X ⊗ T)).hom) =
      X ◁ (((eqToIso hZ).hom ⊗ₘ 𝟙 T) ≫ (λ_ T).hom) := by
    intro Z X T hZ; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]
    monoidal
  exact hgen (Spider.strandObj_top (K := K) (q := q) (n := n))

/-! #### Inductive multi-strand swaps (`0` and `n` past any prefix `k`) -/

/-- Canonical isomorphism sliding a single `0`-strand right past `k` in front of `t`. -/
@[expose]
def slideZeroRightIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finCons 0 (finPrepend k t)) ≅
        spiderUpTensor K q n (finPrepend k (finCons 0 t))
  | 0, _, _, _ => Iso.refl _
  | _ + 1, _, k, t =>
    ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k 0) .up) _).symm ≪≫
      (swapZeroRightIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n 0 .up) _) ≪≫
    (Iso.refl (Spider.strandObj K q n (k 0) .up) ⊗ᵢ
      slideZeroRightIso K q n (fun j ↦ k j.succ) t)

/-- `slideZeroRightIso` is a ladder isomorphism. -/
theorem isLadderIso_slideZeroRight {n m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (_hk : ∀ i, k i ≤ n) (t : Fin m₂ → ℕ) (_ht : ∀ j, t j ≤ n),
      IsLadderIso K q n (finCons 0 (finPrepend k t)) (finPrepend k (finCons 0 t))
        (slideZeroRightIso K q n k t) := by
  induction m₁ with
  | zero =>
    intro _ _ t ht
    exact IsLadderIso.refl (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => exact Nat.zero_le n
      | succ i' => exact ht ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
  | succ m₁ ih =>
    intro k hk t ht
    exact (isLadderIso_swapZero_head (k 0) (hk 0) (finPrepend (fun j ↦ k j.succ) t)
      (finPrepend_le (fun j ↦ hk j.succ) ht)).trans
      ((ih (fun j ↦ k j.succ) (fun j ↦ hk j.succ) t ht).cons (k 0) (hk 0))

private theorem slideZeroRightIso_succ_hom {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (t : Fin m₂ → ℕ) :
    (slideZeroRightIso K q n k t).hom =
      ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k 0) .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).symm ≪≫
        (swapZeroRightIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).hom ≫
      (Spider.strandObj K q n (k 0) .up ◁
        (slideZeroRightIso K q n (fun j ↦ k j.succ) t).hom) := by
  have h : (slideZeroRightIso K q n k t).hom =
      ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k 0) .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).symm ≪≫
        (swapZeroRightIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).hom ≫
      (𝟙 (Spider.strandObj K q n (k 0) .up) ⊗ₘ
        (slideZeroRightIso K q n (fun j ↦ k j.succ) t).hom) := rfl
  exact h.trans (congrArg (_ ≫ ·) (MonoidalCategory.id_tensorHom _ _))

/-- Coherence of `slideZeroRightIso` with `elimZeroIso` and `spiderUpTensorPrependIso`. -/
theorem slideZeroRightIso_elim {n m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (slideZeroRightIso K q n k t).hom ≫
        (spiderUpTensorPrependIso K q n k (finCons 0 t)).hom ≫
        (spiderUpTensor K q n k ◁ (elimZeroIso K q n t).hom) =
      (elimZeroIso K q n (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom := by
  induction m₁ with
  | zero =>
    intro k t
    dsimp only [slideZeroRightIso, Iso.refl_hom, spiderUpTensorPrependIso, Iso.symm_hom,
      finPrepend, spiderUpTensor]
    rw [Category.id_comp]
    exact (leftUnitor_inv_naturality (elimZeroIso K q n t).hom).symm
  | succ m₁ ih =>
    intro k t
    let k1 : Fin m₁ → ℕ := fun j ↦ k j.succ
    let S0 := Spider.strandObj K q n (k 0) .up
    let sw := ((α_ (Spider.strandObj K q n 0 .up) S0
        (spiderUpTensor K q n (finPrepend k1 t))).symm ≪≫
      (swapZeroRightIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
      α_ S0 (Spider.strandObj K q n 0 .up)
        (spiderUpTensor K q n (finPrepend k1 t))).hom
    have h1 := slideZeroRightIso_succ_hom (K := K) (q := q) (n := n) k t
    have h2 := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n) k (finCons 0 t)
    have h3 := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n) k t
    have hsw := swapZero_head_elim (K := K) (q := q) (n := n) (k 0) (finPrepend k1 t)
    have hnat := associator_inv_naturality_right S0 (spiderUpTensor K q n k1)
      (elimZeroIso K q n t).hom
    have hmid : (S0 ◁ (slideZeroRightIso K q n k1 t).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 (finCons 0 t)).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n (finCons 0 t))).inv ≫
        ((S0 ⊗ spiderUpTensor K q n k1) ◁ (elimZeroIso K q n t).hom) =
        (S0 ◁ (elimZeroIso K q n (finPrepend k1 t)).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 t).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n t)).inv := by
      rw [← hnat, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ih k1 t,
        MonoidalCategory.whiskerLeft_comp_assoc]
    have hstepA : (slideZeroRightIso K q n k t).hom ≫
        (spiderUpTensorPrependIso K q n k (finCons 0 t)).hom ≫
        (spiderUpTensor K q n k ◁ (elimZeroIso K q n t).hom) =
        sw ≫ (S0 ◁ (slideZeroRightIso K q n k1 t).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 (finCons 0 t)).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n (finCons 0 t))).inv ≫
        ((S0 ⊗ spiderUpTensor K q n k1) ◁ (elimZeroIso K q n t).hom) := by
      have ha := congrArg (fun f ↦ f ≫ (spiderUpTensorPrependIso K q n k (finCons 0 t)).hom ≫
        (spiderUpTensor K q n k ◁ (elimZeroIso K q n t).hom)) h1
      have hb := congrArg (fun g ↦ (sw ≫ (S0 ◁ (slideZeroRightIso K q n k1 t).hom)) ≫
        g ≫ ((S0 ⊗ spiderUpTensor K q n k1) ◁ (elimZeroIso K q n t).hom)) h2
      exact ha.trans (hb.trans ((Category.assoc _ _ _).trans
        (congrArg (fun x ↦ sw ≫ (S0 ◁ (slideZeroRightIso K q n k1 t).hom) ≫ x)
          (Category.assoc _ _ _))))
    have hstepB : sw ≫ (S0 ◁ (elimZeroIso K q n (finPrepend k1 t)).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 t).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n t)).inv =
        (elimZeroIso K q n (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ _) hsw)).trans
        (congrArg ((elimZeroIso K q n (finPrepend k t)).hom ≫ ·) h3.symm)
    exact hstepA.trans ((congrArg (sw ≫ ·) hmid).trans hstepB)

/-- Canonical isomorphism sliding a single `n`-strand left past `k` in front of `t`. -/
@[expose]
def slideTopLeftIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend k (finCons n t)) ≅
        spiderUpTensor K q n (finCons n (finPrepend k t))
  | 0, _, _, _ => Iso.refl _
  | _ + 1, _, k, t =>
    (Iso.refl (Spider.strandObj K q n (k 0) .up) ⊗ᵢ
      slideTopLeftIso K q n (fun j ↦ k j.succ) t) ≪≫
    ((α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n n .up) _).symm ≪≫
      (swapTopLeftIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n (k 0) .up) _)

/-- `slideTopLeftIso` is a ladder isomorphism. -/
theorem isLadderIso_slideTopLeft (hq : IsGenericQuantumParameter q) {n m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (_hk : ∀ i, k i ≤ n) (t : Fin m₂ → ℕ) (_ht : ∀ j, t j ≤ n),
      IsLadderIso K q n (finPrepend k (finCons n t)) (finCons n (finPrepend k t))
        (slideTopLeftIso K q n k t) := by
  induction m₁ with
  | zero =>
    intro _ _ t ht
    exact IsLadderIso.refl (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => exact le_rfl
      | succ i' => exact ht ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
  | succ m₁ ih =>
    intro k hk t ht
    exact ((ih (fun j ↦ k j.succ) (fun j ↦ hk j.succ) t ht).cons (k 0) (hk 0)).trans
      (isLadderIso_swapTop_head hq (k 0) (hk 0) (finPrepend (fun j ↦ k j.succ) t)
        (finPrepend_le (fun j ↦ hk j.succ) ht))

private theorem slideTopLeftIso_succ_hom {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (t : Fin m₂ → ℕ) :
    (slideTopLeftIso K q n k t).hom =
      (Spider.strandObj K q n (k 0) .up ◁
        (slideTopLeftIso K q n (fun j ↦ k j.succ) t).hom) ≫
      ((α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).symm ≪≫
        (swapTopLeftIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n (k 0) .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).hom := by
  have h : (slideTopLeftIso K q n k t).hom =
      (𝟙 (Spider.strandObj K q n (k 0) .up) ⊗ₘ
        (slideTopLeftIso K q n (fun j ↦ k j.succ) t).hom) ≫
      ((α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).symm ≪≫
        (swapTopLeftIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n (k 0) .up)
          (spiderUpTensor K q n (finPrepend (fun j ↦ k j.succ) t))).hom := rfl
  exact h.trans (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom _ _))

/-- Coherence of `slideTopLeftIso` with `elimTopIso` and `spiderUpTensorPrependIso`. -/
theorem slideTopLeftIso_elim {n m₁ m₂ : ℕ} :
    ∀ (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (slideTopLeftIso K q n k t).hom ≫
        (elimTopIso K q n (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
      (spiderUpTensorPrependIso K q n k (finCons n t)).hom ≫
        (spiderUpTensor K q n k ◁ (elimTopIso K q n t).hom) := by
  induction m₁ with
  | zero =>
    intro k t
    dsimp only [slideTopLeftIso, Iso.refl_hom, spiderUpTensorPrependIso, Iso.symm_hom,
      finPrepend, spiderUpTensor]
    rw [Category.id_comp]
    exact leftUnitor_inv_naturality (elimTopIso K q n t).hom
  | succ m₁ ih =>
    intro k t
    let k1 : Fin m₁ → ℕ := fun j ↦ k j.succ
    let S0 := Spider.strandObj K q n (k 0) .up
    let sw := ((α_ S0 (Spider.strandObj K q n n .up)
        (spiderUpTensor K q n (finPrepend k1 t))).symm ≪≫
      (swapTopLeftIso (K := K) (q := q) (n := n) (k 0) ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n n .up) S0
        (spiderUpTensor K q n (finPrepend k1 t))).hom
    have h1 := slideTopLeftIso_succ_hom (K := K) (q := q) (n := n) k t
    have h2 := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n) k t
    have h3 := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n) k (finCons n t)
    have hsw := swapTop_head_elim (K := K) (q := q) (n := n) (k 0) (finPrepend k1 t)
    have hnat := associator_inv_naturality_right S0 (spiderUpTensor K q n k1)
      (elimTopIso K q n t).hom
    have hmid : (S0 ◁ (slideTopLeftIso K q n k1 t).hom) ≫
        (S0 ◁ (elimTopIso K q n (finPrepend k1 t)).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 t).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n t)).inv =
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 (finCons n t)).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n (finCons n t))).inv ≫
        ((S0 ⊗ spiderUpTensor K q n k1) ◁ (elimTopIso K q n t).hom) := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Category.assoc, ih k1 t, MonoidalCategory.whiskerLeft_comp_assoc, hnat]
    have hstepA : (slideTopLeftIso K q n k t).hom ≫
        (elimTopIso K q n (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        (S0 ◁ (slideTopLeftIso K q n k1 t).hom) ≫
        (sw ≫ (elimTopIso K q n (finPrepend k t)).hom) ≫
        (S0 ◁ (spiderUpTensorPrependIso K q n k1 t).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n t)).inv := by
      have ha := congrArg (fun f ↦ f ≫ (elimTopIso K q n (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom) h1
      have hb := congrArg (fun g ↦ ((S0 ◁ (slideTopLeftIso K q n k1 t).hom) ≫ sw) ≫
        (elimTopIso K q n (finPrepend k t)).hom ≫ g) h2
      exact ha.trans (hb.trans ((Category.assoc _ _ _).trans
        (congrArg ((S0 ◁ (slideTopLeftIso K q n k1 t).hom) ≫ ·) (Category.assoc _ _ _).symm)))
    have hstepB : (S0 ◁ (spiderUpTensorPrependIso K q n k1 (finCons n t)).hom) ≫
        (α_ S0 (spiderUpTensor K q n k1) (spiderUpTensor K q n (finCons n t))).inv ≫
        ((S0 ⊗ spiderUpTensor K q n k1) ◁ (elimTopIso K q n t).hom) =
        (spiderUpTensorPrependIso K q n k (finCons n t)).hom ≫
        (spiderUpTensor K q n k ◁ (elimTopIso K q n t).hom) :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ _) h3.symm)
    exact hstepA.trans ((congrArg ((S0 ◁ (slideTopLeftIso K q n k1 t).hom) ≫ ·)
      (congrArg (fun f ↦ f ≫ _) hsw)).trans (hmid.trans hstepB))

/-- Sliding a single `n`-strand left past `a` zero-strands (does NOT require `hq`, since `0`/`n`
swaps use `swapZero_head`!). -/
@[expose]
def slideTopLeftPastZerosIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (a : ℕ) {m : ℕ} (t : Fin m → ℕ),
      spiderUpTensor K q n (padZero a (finCons n t)) ≅
        spiderUpTensor K q n (finCons n (padZero a t))
  | 0, _, _ => Iso.refl _
  | a + 1, _, t =>
    (Iso.refl (Spider.strandObj K q n 0 .up) ⊗ᵢ slideTopLeftPastZerosIso K q n a t) ≪≫
    ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n n .up) _).symm ≪≫
      (swapZeroRightIso (K := K) (q := q) (n := n) n ⊗ᵢ Iso.refl _) ≪≫
      α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n 0 .up) _)

theorem isLadderIso_slideTopLeftPastZeros {n m : ℕ} :
    ∀ (a : ℕ) (t : Fin m → ℕ) (_ht : ∀ j, t j ≤ n),
      IsLadderIso K q n (padZero a (finCons n t)) (finCons n (padZero a t))
        (slideTopLeftPastZerosIso K q n a t)
  | 0, t, ht => IsLadderIso.refl (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => exact le_rfl
      | succ i' => exact ht ⟨i', Nat.lt_of_succ_lt_succ hi⟩)
  | a + 1, t, ht =>
    ((isLadderIso_slideTopLeftPastZeros a t ht).cons 0 (Nat.zero_le n)).trans
      (isLadderIso_swapZero_head n le_rfl (padZero a t) (padZero_le a ht))

theorem slideTopLeftPastZerosIso_elim {n m : ℕ} :
    ∀ (a : ℕ) (t : Fin m → ℕ),
      (slideTopLeftPastZerosIso K q n a t).hom ≫
        (elimTopIso K q n (padZero a t)).hom ≫
        (padZeroIso K q n a t).hom =
      (padZeroIso K q n a (finCons n t)).hom ≫
        (elimTopIso K q n t).hom
  | 0, t => by simp [slideTopLeftPastZerosIso, padZeroIso, padZero]
  | a + 1, t => by
    have ih := slideTopLeftPastZerosIso_elim (n := n) a t
    let sw := ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n n .up)
          (spiderUpTensor K q n (padZero a t))).symm ≪≫
        (swapZeroRightIso (K := K) (q := q) (n := n) n ⊗ᵢ Iso.refl _) ≪≫
        α_ (Spider.strandObj K q n n .up) (Spider.strandObj K q n 0 .up)
          (spiderUpTensor K q n (padZero a t))).hom
    have hstep_iso : (slideTopLeftPastZerosIso K q n (a + 1) t).hom =
        (Spider.strandObj K q n 0 .up ◁ (slideTopLeftPastZerosIso K q n a t).hom) ≫ sw :=
      congrArg (· ≫ sw) (MonoidalCategory.id_tensorHom _ _)
    have h0n : sw ≫ (elimTopIso K q n (finCons 0 (padZero a t))).hom =
        (elimZeroIso K q n (finCons n (padZero a t))).hom ≫
        (elimTopIso K q n (padZero a t)).hom ≫
        (elimZeroIso K q n (padZero a t)).inv := by
      have hgen : ∀ {Z T0 X : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n))
          (hT : T0 = 𝟙_ (Spider K q n)),
          ((α_ Z T0 X).inv ≫
            ((((eqToIso hZ).hom ⊗ₘ 𝟙 T0) ≫ (λ_ T0).hom ≫ (ρ_ T0).inv ≫
              (𝟙 T0 ⊗ₘ (eqToIso hZ).inv)) ⊗ₘ 𝟙 X) ≫
            (α_ T0 Z X).hom) ≫
            (((eqToIso hT).hom ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (λ_ (Z ⊗ X)).hom) =
          (((eqToIso hZ).hom ⊗ₘ 𝟙 (T0 ⊗ X)) ≫ (λ_ (T0 ⊗ X)).hom) ≫
            (((eqToIso hT).hom ⊗ₘ 𝟙 X) ≫ (λ_ X).hom) ≫
            ((λ_ X).inv ≫ ((eqToIso hZ).inv ⊗ₘ 𝟙 X)) := by
        intro Z T0 X hZ hT; subst hZ hT
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id,
          Category.id_comp, Category.comp_id]
        monoidal
      exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
        (Spider.strandObj_top (K := K) (q := q) (n := n))
    have h0n' : sw ≫ (elimTopIso K q n (padZero (a + 1) t)).hom ≫
        (elimZeroIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom =
        (elimZeroIso K q n (finCons n (padZero a t))).hom ≫
        (elimTopIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom := by
      have h1 : sw ≫ (elimTopIso K q n (padZero (a + 1) t)).hom ≫
          (elimZeroIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom =
          (sw ≫ (elimTopIso K q n (finCons 0 (padZero a t))).hom) ≫
          (elimZeroIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom :=
        (Category.assoc _ _ _).symm
      have h2 := h1.trans (congrArg (fun f ↦ f ≫ (elimZeroIso K q n (padZero a t)).hom ≫
        (padZeroIso K q n a t).hom) h0n)
      have h3 : ((elimZeroIso K q n (finCons n (padZero a t))).hom ≫
          (elimTopIso K q n (padZero a t)).hom ≫ (elimZeroIso K q n (padZero a t)).inv) ≫
          (elimZeroIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom =
          (elimZeroIso K q n (finCons n (padZero a t))).hom ≫
          (elimTopIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h2.trans h3
    have hnat_elim := elimZeroIso_natural (K := K) (q := q) (n := n)
      (slideTopLeftPastZerosIso K q n a t).hom
    have hL : (slideTopLeftPastZerosIso K q n (a + 1) t).hom ≫
        (elimTopIso K q n (padZero (a + 1) t)).hom ≫ (padZeroIso K q n (a + 1) t).hom =
        (Spider.strandObj K q n 0 .up ◁ (slideTopLeftPastZerosIso K q n a t).hom) ≫
        sw ≫ (elimTopIso K q n (padZero (a + 1) t)).hom ≫
        (elimZeroIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom :=
      (congrArg (· ≫ _) hstep_iso).trans (Category.assoc _ _ _)
    have hR : (Spider.strandObj K q n 0 .up ◁ (slideTopLeftPastZerosIso K q n a t).hom) ≫
        (elimZeroIso K q n (finCons n (padZero a t))).hom ≫
        (elimTopIso K q n (padZero a t)).hom ≫ (padZeroIso K q n a t).hom =
        (padZeroIso K q n (a + 1) (finCons n t)).hom ≫ (elimTopIso K q n t).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hnat_elim)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ih).trans (Category.assoc _ _ _).symm))
    exact hL.trans ((congrArg (_ ≫ ·) h0n').trans hR)

/-- `spiderUpTensor` identifies `finPrepend (padZero a k) t` with `padZero a (finPrepend k t)`. -/
theorem spiderUpTensor_padZero_finPrepend {n : ℕ} :
    ∀ (a : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend (padZero a k) t) =
        spiderUpTensor K q n (padZero a (finPrepend k t))
  | 0, _, _, _, _ => rfl
  | a + 1, _, _, k, t =>
    congrArg (Spider.strandObj K q n 0 .up ⊗ ·) (spiderUpTensor_padZero_finPrepend a k t)

/-- `spiderUpTensor` identifies `finPrepend (padTop n b k) t` with `padTop n b (finPrepend k t)`. -/
theorem spiderUpTensor_padTop_finPrepend {n : ℕ} :
    ∀ (b : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend (padTop n b k) t) =
        spiderUpTensor K q n (padTop n b (finPrepend k t))
  | 0, _, _, _, _ => rfl
  | b + 1, _, _, k, t =>
    congrArg (Spider.strandObj K q n n .up ⊗ ·) (spiderUpTensor_padTop_finPrepend b k t)

/-- Naturality of `padZeroIso` with `spiderUpTensorPrependIso`. -/
theorem padZeroIso_finPrepend {n : ℕ} :
    ∀ (a : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (padZeroIso K q n a (finPrepend k t)).hom ≫ (spiderUpTensorPrependIso K q n k t).hom =
      (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padZero a k) t).hom ≫
        ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t)
  | 0, _, _, k, t => by
    simp only [padZeroIso, padZero, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).symm
  | a + 1, _, _, k, t => by
    have ih := padZeroIso_finPrepend (n := n) a k t
    have hEq : (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n)
        (a + 1) k t).symm).hom =
        Spider.strandObj K q n 0 .up ◁
          (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom :=
      (whiskerLeft_eqToIso_hom _ _).symm
    have hsp := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n)
      (padZero (a + 1) k) t
    have helim : (Spider.strandObj K q n 0 .up ◁
          ((eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom ≫
          (spiderUpTensorPrependIso K q n (padZero a k) t).hom)) ≫
        (α_ (Spider.strandObj K q n 0 .up) (spiderUpTensor K q n (padZero a k))
          (spiderUpTensor K q n t)).inv ≫
        ((elimZeroIso K q n (padZero a k)).hom ▷ spiderUpTensor K q n t) =
        (elimZeroIso K q n (padZero a (finPrepend k t))).hom ≫
        (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padZero a k) t).hom := by
      have hgen : ∀ {Z A B C : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (f : A ⟶ B ⊗ C),
          (Z ◁ f) ≫ (α_ Z B C).inv ≫ ((((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) ▷ C) =
          (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ f := by
        intro Z A B C hZ f; subst hZ
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
        rw [← leftUnitor_naturality]
        have : (α_ (𝟙_ (Spider K q n)) B C).inv ≫ ((λ_ B).hom ▷ C) = (λ_ (B ⊗ C)).hom := by
          monoidal
        rw [this]
      exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n)) _
    have hwh : ((padZeroIso K q n (a + 1) k).hom ▷ spiderUpTensor K q n t) =
        ((elimZeroIso K q n (padZero a k)).hom ▷ spiderUpTensor K q n t) ≫
        ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t) :=
      MonoidalCategory.comp_whiskerRight _ _ _
    have hL : (padZeroIso K q n (a + 1) (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        ((elimZeroIso K q n (padZero a (finPrepend k t))).hom ≫
        (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padZero a k) t).hom) ≫
        ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t) :=
      ((Category.assoc _ _ _).trans (congrArg
        ((elimZeroIso K q n (padZero a (finPrepend k t))).hom ≫ ·) ih)).trans
        (comp_assoc_3_1 _ _ _ _)
    have hR : (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n)
          (a + 1) k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padZero (a + 1) k) t).hom ≫
        ((padZeroIso K q n (a + 1) k).hom ▷ spiderUpTensor K q n t) =
        ((Spider.strandObj K q n 0 .up ◁
          ((eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom ≫
            (spiderUpTensorPrependIso K q n (padZero a k) t).hom)) ≫
          (α_ (Spider.strandObj K q n 0 .up) (spiderUpTensor K q n (padZero a k))
            (spiderUpTensor K q n t)).inv ≫
          ((elimZeroIso K q n (padZero a k)).hom ▷ spiderUpTensor K q n t)) ≫
        ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t) := by
      have ha := congrArg (fun f ↦ f ≫ (spiderUpTensorPrependIso K q n (padZero (a + 1) k) t).hom ≫
        ((padZeroIso K q n (a + 1) k).hom ▷ spiderUpTensor K q n t)) hEq
      have hb := congrArg (fun g ↦ (Spider.strandObj K q n 0 .up ◁
        (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom) ≫
        g ≫ ((padZeroIso K q n (a + 1) k).hom ▷ spiderUpTensor K q n t)) hsp
      have hc := congrArg (fun w ↦ (Spider.strandObj K q n 0 .up ◁
        (eqToIso (spiderUpTensor_padZero_finPrepend (K := K) (q := q) (n := n) a k t).symm).hom) ≫
        ((Spider.strandObj K q n 0 .up ◁
          (spiderUpTensorPrependIso K q n (padZero a k) t).hom) ≫
          (α_ (Spider.strandObj K q n 0 .up) (spiderUpTensor K q n (padZero a k))
            (spiderUpTensor K q n t)).inv) ≫ w) hwh
      exact ha.trans (hb.trans (hc.trans ((comp_assoc_pad _ _ _ _ _).trans
        (congrArg (fun x ↦ (x ≫ (α_ (Spider.strandObj K q n 0 .up)
            (spiderUpTensor K q n (padZero a k)) (spiderUpTensor K q n t)).inv ≫
          ((elimZeroIso K q n (padZero a k)).hom ▷ spiderUpTensor K q n t)) ≫
          ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t))
          (MonoidalCategory.whiskerLeft_comp _ _ _).symm))))
    exact hL.trans ((congrArg (fun f ↦ f ≫ ((padZeroIso K q n a k).hom ▷ spiderUpTensor K q n t))
      helim.symm).trans hR.symm)

/-- Naturality of `padTopIso` with `spiderUpTensorPrependIso`. -/
theorem padTopIso_finPrepend {n : ℕ} :
    ∀ (b : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (padTopIso K q n b (finPrepend k t)).hom ≫ (spiderUpTensorPrependIso K q n k t).hom =
      (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padTop n b k) t).hom ≫
        ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t)
  | 0, _, _, k, t => by
    simp only [padTopIso, padTop, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).symm
  | b + 1, _, _, k, t => by
    have ih := padTopIso_finPrepend (n := n) b k t
    have hEq : (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n)
        (b + 1) k t).symm).hom =
        Spider.strandObj K q n n .up ◁
          (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom :=
      (whiskerLeft_eqToIso_hom _ _).symm
    have hsp := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n)
      (padTop n (b + 1) k) t
    have helim : (Spider.strandObj K q n n .up ◁
          ((eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom ≫
          (spiderUpTensorPrependIso K q n (padTop n b k) t).hom)) ≫
        (α_ (Spider.strandObj K q n n .up) (spiderUpTensor K q n (padTop n b k))
          (spiderUpTensor K q n t)).inv ≫
        ((elimTopIso K q n (padTop n b k)).hom ▷ spiderUpTensor K q n t) =
        (elimTopIso K q n (padTop n b (finPrepend k t))).hom ≫
        (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padTop n b k) t).hom := by
      have hgen : ∀ {Z A B C : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (f : A ⟶ B ⊗ C),
          (Z ◁ f) ≫ (α_ Z B C).inv ≫ ((((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) ▷ C) =
          (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ f := by
        intro Z A B C hZ f; subst hZ
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
        rw [← leftUnitor_naturality]
        have : (α_ (𝟙_ (Spider K q n)) B C).inv ≫ ((λ_ B).hom ▷ C) = (λ_ (B ⊗ C)).hom := by
          monoidal
        rw [this]
      exact hgen (Spider.strandObj_top (K := K) (q := q) (n := n)) _
    have hwh : ((padTopIso K q n (b + 1) k).hom ▷ spiderUpTensor K q n t) =
        ((elimTopIso K q n (padTop n b k)).hom ▷ spiderUpTensor K q n t) ≫
        ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) :=
      MonoidalCategory.comp_whiskerRight _ _ _
    have hL : (padTopIso K q n (b + 1) (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        ((elimTopIso K q n (padTop n b (finPrepend k t))).hom ≫
        (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padTop n b k) t).hom) ≫
        ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) :=
      ((Category.assoc _ _ _).trans (congrArg
        ((elimTopIso K q n (padTop n b (finPrepend k t))).hom ≫ ·) ih)).trans
        (comp_assoc_3_1 _ _ _ _)
    have hR : (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n)
          (b + 1) k t).symm).hom ≫
        (spiderUpTensorPrependIso K q n (padTop n (b + 1) k) t).hom ≫
        ((padTopIso K q n (b + 1) k).hom ▷ spiderUpTensor K q n t) =
        ((Spider.strandObj K q n n .up ◁
          ((eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom ≫
            (spiderUpTensorPrependIso K q n (padTop n b k) t).hom)) ≫
          (α_ (Spider.strandObj K q n n .up) (spiderUpTensor K q n (padTop n b k))
            (spiderUpTensor K q n t)).inv ≫
          ((elimTopIso K q n (padTop n b k)).hom ▷ spiderUpTensor K q n t)) ≫
        ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) := by
      have ha := congrArg (fun f ↦ f ≫ (spiderUpTensorPrependIso K q n (padTop n (b + 1) k) t).hom ≫
        ((padTopIso K q n (b + 1) k).hom ▷ spiderUpTensor K q n t)) hEq
      have hb := congrArg (fun g ↦ (Spider.strandObj K q n n .up ◁
        (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom) ≫
        g ≫ ((padTopIso K q n (b + 1) k).hom ▷ spiderUpTensor K q n t)) hsp
      have hc := congrArg (fun w ↦ (Spider.strandObj K q n n .up ◁
        (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom) ≫
        ((Spider.strandObj K q n n .up ◁
          (spiderUpTensorPrependIso K q n (padTop n b k) t).hom) ≫
          (α_ (Spider.strandObj K q n n .up) (spiderUpTensor K q n (padTop n b k))
            (spiderUpTensor K q n t)).inv) ≫ w) hwh
      exact ha.trans (hb.trans (hc.trans ((comp_assoc_pad _ _ _ _ _).trans
        (congrArg (fun x ↦ (x ≫ (α_ (Spider.strandObj K q n n .up)
            (spiderUpTensor K q n (padTop n b k)) (spiderUpTensor K q n t)).inv ≫
          ((elimTopIso K q n (padTop n b k)).hom ▷ spiderUpTensor K q n t)) ≫
          ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t))
          (MonoidalCategory.whiskerLeft_comp _ _ _).symm))))
    exact hL.trans ((congrArg (fun f ↦ f ≫ ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t))
      helim.symm).trans hR.symm)

/-! #### Block-level sliding for tensor product of two padded weights -/

/-- Slide `c` zero-strands left past `k`:
`finPrepend k (padZero c t) ≅ padZero c (finPrepend k t)`. -/
@[expose]
def slideZerosLeftIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (c : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend k (padZero c t)) ≅
        spiderUpTensor K q n (padZero c (finPrepend k t))
  | 0, _, _, _, _ => Iso.refl _
  | c + 1, _, _, k, t =>
    (slideZeroRightIso K q n k (padZero c t)).symm ≪≫
    (Iso.refl (Spider.strandObj K q n 0 .up) ⊗ᵢ slideZerosLeftIso K q n c k t)

theorem isLadderIso_slideZerosLeft {n : ℕ} :
    ∀ (c : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (_hk : ∀ i, k i ≤ n)
      (t : Fin m₂ → ℕ) (_ht : ∀ j, t j ≤ n),
      IsLadderIso K q n (finPrepend k (padZero c t)) (padZero c (finPrepend k t))
        (slideZerosLeftIso K q n c k t)
  | 0, _, _, _, hk, _, ht => IsLadderIso.refl (finPrepend_le hk ht)
  | c + 1, _, _, k, hk, t, ht =>
    (isLadderIso_slideZeroRight k hk (padZero c t) (padZero_le c ht)).symm.trans
      ((isLadderIso_slideZerosLeft c k hk t ht).cons 0 (Nat.zero_le n))

theorem slideZerosLeftIso_elim {n : ℕ} :
    ∀ (c : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (slideZerosLeftIso K q n c k t).hom ≫
        (padZeroIso K q n c (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
      (spiderUpTensorPrependIso K q n k (padZero c t)).hom ≫
        (spiderUpTensor K q n k ◁ (padZeroIso K q n c t).hom)
  | 0, _, _, k, t => by simp [slideZerosLeftIso, padZeroIso, padZero]
  | c + 1, _, _, k, t => by
    have ih := slideZerosLeftIso_elim (n := n) c k t
    have hstep : (slideZerosLeftIso K q n (c + 1) k t).hom =
        (slideZeroRightIso K q n k (padZero c t)).inv ≫
        (Spider.strandObj K q n 0 .up ◁ (slideZerosLeftIso K q n c k t).hom) :=
      congrArg (_ ≫ ·) (MonoidalCategory.id_tensorHom _ _)
    have hnat := elimZeroIso_natural (K := K) (q := q) (n := n)
      (slideZerosLeftIso K q n c k t).hom
    have h1 := slideZeroRightIso_elim (K := K) (q := q) (n := n) k (padZero c t)
    have h1' : (slideZeroRightIso K q n k (padZero c t)).inv ≫
        (elimZeroIso K q n (finPrepend k (padZero c t))).hom ≫
        (spiderUpTensorPrependIso K q n k (padZero c t)).hom =
        (spiderUpTensorPrependIso K q n k (finCons 0 (padZero c t))).hom ≫
        (spiderUpTensor K q n k ◁ (elimZeroIso K q n (padZero c t)).hom) := by
      have h := congrArg ((slideZeroRightIso K q n k (padZero c t)).inv ≫ ·) h1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.symm
    have hA : (slideZerosLeftIso K q n (c + 1) k t).hom ≫
        (padZeroIso K q n (c + 1) (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        (slideZeroRightIso K q n k (padZero c t)).inv ≫
        ((Spider.strandObj K q n 0 .up ◁ (slideZerosLeftIso K q n c k t).hom) ≫
          (elimZeroIso K q n (padZero c (finPrepend k t))).hom) ≫
        (padZeroIso K q n c (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom :=
      ((congrArg (· ≫ _) hstep).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm))
    have hB : (slideZeroRightIso K q n k (padZero c t)).inv ≫
        ((elimZeroIso K q n (finPrepend k (padZero c t))).hom ≫
          (slideZerosLeftIso K q n c k t).hom) ≫
        (padZeroIso K q n c (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        ((slideZeroRightIso K q n k (padZero c t)).inv ≫
          (elimZeroIso K q n (finPrepend k (padZero c t))).hom ≫
          (spiderUpTensorPrependIso K q n k (padZero c t)).hom) ≫
        (spiderUpTensor K q n k ◁ (padZeroIso K q n c t).hom) := by
      have h2 := congrArg (fun f ↦ (slideZeroRightIso K q n k (padZero c t)).inv ≫
        (elimZeroIso K q n (finPrepend k (padZero c t))).hom ≫ f) ih
      have h2' := (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h2
      exact h2'.trans (comp_assoc_3_1 _ _ _ _)
    have hC : ((spiderUpTensorPrependIso K q n k (finCons 0 (padZero c t))).hom ≫
        (spiderUpTensor K q n k ◁ (elimZeroIso K q n (padZero c t)).hom)) ≫
        (spiderUpTensor K q n k ◁ (padZeroIso K q n c t).hom) =
        (spiderUpTensorPrependIso K q n k (padZero (c + 1) t)).hom ≫
        (spiderUpTensor K q n k ◁ (padZeroIso K q n (c + 1) t).hom) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
    exact hA.trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _) hnat)).trans
      (hB.trans ((congrArg (· ≫ _) h1').trans hC)))

/-- Slide `d` top (`n`)-strands left past `k`:
`finPrepend k (padTop n d t) ≅ padTop n d (finPrepend k t)`. -/
@[expose]
def slideTopsLeftIso (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ (d : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      spiderUpTensor K q n (finPrepend k (padTop n d t)) ≅
        spiderUpTensor K q n (padTop n d (finPrepend k t))
  | 0, _, _, _, _ => Iso.refl _
  | d + 1, _, _, k, t =>
    slideTopLeftIso K q n k (padTop n d t) ≪≫
    (Iso.refl (Spider.strandObj K q n n .up) ⊗ᵢ slideTopsLeftIso K q n d k t)

theorem isLadderIso_slideTopsLeft (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ (d : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (_hk : ∀ i, k i ≤ n)
      (t : Fin m₂ → ℕ) (_ht : ∀ j, t j ≤ n),
      IsLadderIso K q n (finPrepend k (padTop n d t)) (padTop n d (finPrepend k t))
        (slideTopsLeftIso K q n d k t)
  | 0, _, _, _, hk, _, ht => IsLadderIso.refl (finPrepend_le hk ht)
  | d + 1, _, _, k, hk, t, ht =>
    (isLadderIso_slideTopLeft hq k hk (padTop n d t) (padTop_le d ht)).trans
      ((isLadderIso_slideTopsLeft hq d k hk t ht).cons n le_rfl)

theorem slideTopsLeftIso_elim {n : ℕ} :
    ∀ (d : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ),
      (slideTopsLeftIso K q n d k t).hom ≫
        (padTopIso K q n d (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
      (spiderUpTensorPrependIso K q n k (padTop n d t)).hom ≫
        (spiderUpTensor K q n k ◁ (padTopIso K q n d t).hom)
  | 0, _, _, k, t => by simp [slideTopsLeftIso, padTopIso, padTop]
  | d + 1, _, _, k, t => by
    have ih := slideTopsLeftIso_elim (n := n) d k t
    have hstep : (slideTopsLeftIso K q n (d + 1) k t).hom =
        (slideTopLeftIso K q n k (padTop n d t)).hom ≫
        (Spider.strandObj K q n n .up ◁ (slideTopsLeftIso K q n d k t).hom) :=
      congrArg (_ ≫ ·) (MonoidalCategory.id_tensorHom _ _)
    have hnat := elimTopIso_natural (K := K) (q := q) (n := n)
      (slideTopsLeftIso K q n d k t).hom
    have h1 := slideTopLeftIso_elim (K := K) (q := q) (n := n) k (padTop n d t)
    have hA : (slideTopsLeftIso K q n (d + 1) k t).hom ≫
        (padTopIso K q n (d + 1) (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        (slideTopLeftIso K q n k (padTop n d t)).hom ≫
        ((Spider.strandObj K q n n .up ◁ (slideTopsLeftIso K q n d k t).hom) ≫
          (elimTopIso K q n (padTop n d (finPrepend k t))).hom) ≫
        (padTopIso K q n d (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom :=
      ((congrArg (· ≫ _) hstep).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm))
    have hB : (slideTopLeftIso K q n k (padTop n d t)).hom ≫
        ((elimTopIso K q n (finPrepend k (padTop n d t))).hom ≫
          (slideTopsLeftIso K q n d k t).hom) ≫
        (padTopIso K q n d (finPrepend k t)).hom ≫
        (spiderUpTensorPrependIso K q n k t).hom =
        ((slideTopLeftIso K q n k (padTop n d t)).hom ≫
          (elimTopIso K q n (finPrepend k (padTop n d t))).hom ≫
          (spiderUpTensorPrependIso K q n k (padTop n d t)).hom) ≫
        (spiderUpTensor K q n k ◁ (padTopIso K q n d t).hom) := by
      have h2 := congrArg (fun f ↦ (slideTopLeftIso K q n k (padTop n d t)).hom ≫
        (elimTopIso K q n (finPrepend k (padTop n d t))).hom ≫ f) ih
      have h2' := (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h2
      exact h2'.trans (comp_assoc_3_1 _ _ _ _)
    have hC : ((spiderUpTensorPrependIso K q n k (finCons n (padTop n d t))).hom ≫
        (spiderUpTensor K q n k ◁ (elimTopIso K q n (padTop n d t)).hom)) ≫
        (spiderUpTensor K q n k ◁ (padTopIso K q n d t).hom) =
        (spiderUpTensorPrependIso K q n k (padTop n (d + 1) t)).hom ≫
        (spiderUpTensor K q n k ◁ (padTopIso K q n (d + 1) t).hom) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
    exact hA.trans ((congrArg (_ ≫ ·) (congrArg (· ≫ _) hnat)).trans
      (hB.trans ((congrArg (· ≫ _) h1).trans hC)))

end PaddingAndSwaps

end Papers.arxiv_1210_6437

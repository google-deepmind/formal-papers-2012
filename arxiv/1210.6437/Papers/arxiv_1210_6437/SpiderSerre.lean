/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLemmas

/-!
# The Quantum Serre Relation in $\mathcal{S}p(\mathrm{SL}_n)$

Proves **Lemma 2.1, Eq. (2.13)** (`lem:consequences`, `eq:serre`) in $\mathcal{S}p(\mathrm{SL}_n)$
(`arXiv:1210.6437v4`, §2.2), in both divided-power (`Spider.serre_web_divided`) and elementary
(`Spider.serre_web`) forms.

The divided-power proof is factored through `UpwardLadderData` in an arbitrary $K$-linear monoidal
category so that opposite and monoidal-opposite duality yield all four Serre variants
($E_0 E_1 E_0$, $E_1 E_0 E_1$, $F_0 F_1 F_0$, $F_1 F_0 F_1$) without duplicating diagram chases.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-- Axiomatized upward-strand merge/split/ladder data in a $K$-linear monoidal category `C`
sufficient to derive the divided-power quantum Serre relation. -/
structure UpwardLadderData (K : Type u) [Field K] (q : K) (n : ℕ)
    (C : Type*) [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] where
  /-- Object assigned to each upward label $k \in \mathbb{N}$. -/
  obj : ℕ → C
  obj_zero : obj 0 = 𝟙_ C
  /-- Merge morphism $k^+ \otimes l^+ \to (k + l)^+$. -/
  merge (k l : ℕ) (hkl : k + l ≤ n) : obj k ⊗ obj l ⟶ obj (k + l)
  /-- Split morphism $(k + l)^+ \to k^+ \otimes l^+$. -/
  split (k l : ℕ) (hkl : k + l ≤ n) : obj (k + l) ⟶ obj k ⊗ obj l
  /-- Ladder rung $E^{(s)} : k^+ \otimes l^+ \to (k - s)^+ \otimes (l + s)^+$. -/
  ladderE (k l s : ℕ) : obj k ⊗ obj l ⟶ obj (k - s) ⊗ obj (l + s)
  /-- Ladder rung $F^{(r)} : k^+ \otimes l^+ \to (k + r)^+ \otimes (l - r)^+$. -/
  ladderF (k l r : ℕ) : obj k ⊗ obj l ⟶ obj (k + r) ⊗ obj (l - r)
  coassoc_split (k l m : ℕ) (hklm : k + l + m ≤ n) :
    split (k + l) m hklm ≫ (split k l (by omega) ▷ obj m) =
      (eqToIso (by rw [Nat.add_assoc])).hom ≫
        split k (l + m) (by omega) ≫ (obj k ◁ split l m (by omega)) ≫
        (α_ (obj k) (obj l) (obj m)).inv
  ladderE_def_valid {k l s : ℕ} (h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n) :
    ladderE k l s =
      (((eqToIso (by rw [Nat.sub_add_cancel h.2.2.1])).hom ≫
          split (k - s) s (by omega)) ▷ obj l) ≫
      (α_ _ _ _).hom ≫
      (obj (k - s) ◁ (merge s l (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom))
  ladderF_def_valid {k l r : ℕ} (h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n) :
    ladderF k l r =
      (obj k ◁ ((eqToIso (by rw [Nat.add_sub_of_le h.2.2.1])).hom ≫
          split r (l - r) (by omega))) ≫
      (α_ _ _ _).inv ≫
      (merge k r (by omega) ▷ obj (l - r))
  ladderE_eq_zero {k l s : ℕ} (h : ¬ (k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n)) :
    ladderE k l s = 0
  ladderE_zero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ladderE k l 0 = ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom)
  ladderF_full {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    ladderF k l l =
      merge k l hkl ≫ (ρ_ (obj (k + l))).inv ≫
        (obj (k + l) ◁ (eqToIso (by rw [Nat.sub_self]; exact obj_zero.symm)).hom)
  ladderE_right_zero {k s : ℕ} (hk : k ≤ n) (hs : s ≤ k) :
    ladderE k 0 s =
      (obj k ◁ (eqToIso obj_zero).hom) ≫ (ρ_ (obj k)).hom ≫
        (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        split (k - s) s (by omega) ≫ (obj (k - s) ◁ (eqToIso (by simp)).hom)
  square_switch_FE (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
      (hs : s ≤ k) (hls : l + s ≤ n) (hr : r ≤ l + s) (hkr : k - s + r ≤ n) :
    ladderE k l s ≫ ladderF (k - s) (l + s) r =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
          qBinom q ((k : ℤ) - l + r - s) t •
            (ladderF k l (r - t) ≫
              ladderE (k + (r - t)) (l - (r - t)) (s - t) ≫
              ((eqToIso (by congr 1; omega)).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom))
        else 0

section SerreAbstract

variable {K : Type u} [Field K] {q : K} {n : ℕ}
variable {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Three-strand left ladder operator $E_0^{(s)}$ for `UpwardLadderData`. -/
@[expose]
def UpwardLadderData.ladderE0 (D : UpwardLadderData K q n C) (a b c s : ℕ) :
    (D.obj a ⊗ D.obj b) ⊗ D.obj c ⟶ (D.obj (a - s) ⊗ D.obj (b + s)) ⊗ D.obj c :=
  D.ladderE a b s ▷ D.obj c

/-- Three-strand right ladder operator $E_1^{(s)}$ for `UpwardLadderData`. -/
@[expose]
def UpwardLadderData.ladderE1 (D : UpwardLadderData K q n C) (a b c s : ℕ) :
    (D.obj a ⊗ D.obj b) ⊗ D.obj c ⟶ (D.obj a ⊗ D.obj (b - s)) ⊗ D.obj (c + s) :=
  (α_ _ _ _).hom ≫ (D.obj a ◁ D.ladderE b c s) ≫ (α_ _ _ _).inv

private def serreLeftSplit (D : UpwardLadderData K q n C) (a b c : ℕ)
    (ha : a ≤ n) (ha2 : 2 ≤ a) :
    (D.obj a ⊗ D.obj b) ⊗
        D.obj c ⟶
      D.obj (a - 2) ⊗
        ((D.obj 2 ⊗ D.obj b) ⊗
          D.obj c) :=
  ((((eqToIso (by rw [Nat.sub_add_cancel ha2])).hom ≫
      D.split (a - 2) 2 (by omega)) ▷
      D.obj b) ▷ D.obj c) ≫
    ((α_ _ _ _).hom ▷ D.obj c) ≫ (α_ _ _ _).hom

private def serreRightMerge (D : UpwardLadderData K q n C) (a b c : ℕ)
    (hc1 : c + 1 ≤ n) :
    D.obj (a - 2) ⊗
        ((D.obj (1 + b) ⊗ D.obj (b + 1 - b)) ⊗
          D.obj c) ⟶
      (D.obj (a - 2) ⊗ D.obj (b + 1)) ⊗
        D.obj (c + 1) :=
  (D.obj (a - 2) ◁
    (((eqToIso (by congr 1; omega :
        D.obj (1 + b) = D.obj (b + 1))).hom ⊗ₘ
      (eqToIso (by congr 1; omega :
        D.obj (b + 1 - b) = D.obj 1)).hom) ▷
      D.obj c)) ≫
  (D.obj (a - 2) ◁ (α_ _ _ _).hom) ≫
  (D.obj (a - 2) ◁
    (D.obj (b + 1) ◁
      (D.merge 1 c (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom))) ≫
  (α_ _ _ _).inv

private theorem serre_lhs_factor (D : UpwardLadderData K q n C) (a b c : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (ha2 : 2 ≤ a) (hb1 : b + 1 ≤ n) (hc1 : c + 1 ≤ n) :
    (D.ladderE0 a b c 1 ≫
        D.ladderE1 (a - 1) (b + 1) c 1 ≫
        D.ladderE0 (a - 1) b (c + 1) 1 :
        _ ⟶ (D.obj (a - 2) ⊗ D.obj (b + 1)) ⊗
          D.obj (c + 1)) =
      serreLeftSplit D a b c ha ha2 ≫
        (D.obj (a - 2) ◁
          ((D.ladderE 2 b 1 ≫ D.ladderF 1 (b + 1) b) ▷
            D.obj c)) ≫
        serreRightMerge D a b c hc1 := by
  simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, serreLeftSplit, serreRightMerge]
  rw [D.ladderE_def_valid (k := a) (l := b) (s := 1) ⟨ha, hb, by omega, hb1⟩,
    D.ladderE_def_valid (k := b + 1) (l := c) (s := 1) ⟨hb1, hc, by omega, hc1⟩,
    D.ladderE_def_valid (k := a - 1) (l := b) (s := 1) ⟨by omega, hb, by omega, hb1⟩,
    D.ladderE_def_valid (k := 2) (l := b) (s := 1) ⟨by omega, hb, by omega, hb1⟩,
    D.ladderF_def_valid (k := 1) (l := b + 1) (r := b) ⟨by omega, hb1, by omega, by omega⟩]
  have hco := D.coassoc_split (a - 2) 1 1 (by omega)
  have hsp_a :
      ((eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)])).hom ≫
        D.split (a - 1) 1 (by omega)) ≫
      (((eqToIso (by congr 1; omega :
        D.obj (a - 1) = D.obj (a - 2 + 1))).hom ≫
        D.split (a - 2) 1 (by omega)) ▷ D.obj 1) =
      ((eqToIso (by rw [Nat.sub_add_cancel ha2])).hom ≫
        D.split (a - 2) 2 (by omega)) ≫
      (D.obj (a - 2) ◁ D.split 1 1 (by omega)) ≫
      (α_ _ _ _).inv := by
    have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : x + 1 ≤ n) (hy : y + 1 ≤ n),
        (eqToIso (by rw [hxy])).hom ≫ D.split y 1 hy =
          D.split x 1 hx ≫
            ((eqToIso (by rw [hxy])).hom ▷ D.obj 1) := by
      intro x y hxy hx hy; subst hxy; simp
    have h2 := hgen (a - 1) (a - 2 + 1) (by omega) (by omega) (by omega)
    have hco' := congrArg ((eqToIso (by congr 1; omega :
      D.obj a =
      D.obj (a - 2 + 1 + 1))).hom ≫ ·) hco
    simp only [← Category.assoc] at hco'
    have h3 : (eqToIso (by congr 1; omega :
          D.obj a =
          D.obj (a - 2 + 1 + 1))).hom ≫
        D.split (a - 2 + 1) 1 (by omega) =
        (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)])).hom ≫
        D.split (a - 1) 1 (by omega) ≫
        ((eqToIso (by congr 1; omega)).hom ▷ D.obj 1) := by
      rw [← h2]; simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    rw [h3] at hco'
    simp only [Category.assoc] at hco'
    rw [← MonoidalCategory.comp_whiskerRight] at hco'
    have h4 : (eqToIso (by congr 1; omega :
          D.obj a =
          D.obj (a - 2 + 1 + 1))).hom ≫
        (eqToIso (by rw [Nat.add_assoc])).hom =
        (eqToIso (by rw [Nat.sub_add_cancel ha2])).hom := by
      simp only [eqToIso.hom, eqToHom_trans]
    rw [← Category.assoc (eqToIso _).hom (eqToIso _).hom, h4] at hco'
    simpa only [Category.assoc] using hco'
  have hsp_b : (eqToIso (by rw [Nat.add_sub_of_le (by omega : b ≤ b + 1)])).hom ≫
      D.split b (b + 1 - b) (by omega) =
      D.split b 1 (by omega) ≫
        (D.obj b ◁
          (eqToIso (by congr 1; omega :
            D.obj 1 = D.obj (b + 1 - b))).hom) := by
    have hgen : ∀ (y : ℕ) (hy : y = 1) (hle : b + y ≤ n),
        (eqToIso (by rw [hy])).hom ≫ D.split b y hle =
          D.split b 1 (by omega) ≫
            (D.obj b ◁ (eqToIso (by rw [hy])).hom) := by
      intro y hy hle; subst hy; simp
    exact hgen (b + 1 - b) (by omega) (by omega)
  rw [hsp_b]
  let spA1 := (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)])).hom ≫
    D.split (a - 1) 1 (by omega)
  let spA2 := (eqToIso (by congr 1; omega :
      D.obj (a - 1) = D.obj (a - 2 + 1))).hom ≫
    D.split (a - 2) 1 (by omega)
  let spA_2 := (eqToIso (by rw [Nat.sub_add_cancel ha2])).hom ≫
    D.split (a - 2) 2 (by omega)
  let sp11 := D.split 1 1 (by omega)
  let m1b := D.merge 1 b (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
  let spb1 := D.split b 1 (by omega)
  let m1c := D.merge 1 c (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
  have hsp_a' : spA1 ≫ (spA2 ▷ D.obj 1) =
      spA_2 ≫ (D.obj (a - 2) ◁ sp11) ≫ (α_ _ _ _).inv := hsp_a
  have hsq_clean :
      ((((eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2)])).hom ≫ sp11) ▷
          D.obj b) ≫
        (α_ _ _ _).hom ≫ (D.obj 1 ◁ m1b)) ≫
      ((D.obj 1 ◁
          (spb1 ≫ (D.obj b ◁
            (eqToIso (by congr 1; omega :
              D.obj 1 = D.obj (b + 1 - b))).hom))) ≫
        (α_ _ _ _).inv ≫
        (D.merge 1 b (by omega) ▷ D.obj (b + 1 - b))) ≫
      ((eqToIso (by congr 1; omega :
          D.obj (1 + b) = D.obj (b + 1))).hom ⊗ₘ
        (eqToIso (by congr 1; omega :
          D.obj (b + 1 - b) = D.obj 1)).hom) =
      (sp11 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
        (D.obj 1 ◁ (m1b ≫ spb1)) ≫ (α_ _ _ _).inv ≫
        (m1b ▷ D.obj 1) := by
    have hgen : ∀ (y : ℕ) (hy : y = 1),
        ((((eqToIso rfl).hom ≫ sp11) ▷ D.obj b) ≫
          (α_ _ _ _).hom ≫ (D.obj 1 ◁ m1b)) ≫
        ((D.obj 1 ◁
            (spb1 ≫ (D.obj b ◁ (eqToIso (by rw [hy])).hom))) ≫
          (α_ _ _ _).inv ≫
          (D.merge 1 b (by omega) ▷ D.obj y)) ≫
        ((eqToIso (by rw [Nat.add_comm] :
            D.obj (1 + b) = D.obj (b + 1))).hom ⊗ₘ
          (eqToIso (by rw [hy])).hom) =
        (sp11 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
          (D.obj 1 ◁ (m1b ≫ spb1)) ≫ (α_ _ _ _).inv ≫
          (m1b ▷ D.obj 1) := by
      intro y hy; subst hy
      simp only [m1b, eqToIso_refl, Iso.refl_hom, tensorHom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
        MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact hgen (b + 1 - b) (by omega)
  have hRHS_simp :
      (((spA_2 ▷ D.obj b) ▷ D.obj c) ≫
        ((α_ _ _ _).hom ▷ D.obj c) ≫ (α_ _ _ _).hom) ≫
      (D.obj (a - 2) ◁
        ((((((eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2)])).hom ≫ sp11) ▷
            D.obj b) ≫
          (α_ _ _ _).hom ≫ (D.obj 1 ◁ m1b)) ≫
        ((D.obj 1 ◁
            (spb1 ≫ (D.obj b ◁
              (eqToIso (by congr 1; omega :
                D.obj 1 =
                D.obj (b + 1 - b))).hom))) ≫
          (α_ _ _ _).inv ≫
          (D.merge 1 b (by omega) ▷ D.obj (b + 1 - b)))) ▷
          D.obj c)) ≫
      (D.obj (a - 2) ◁
        (((eqToIso (by congr 1; omega :
            D.obj (1 + b) = D.obj (b + 1))).hom ⊗ₘ
          (eqToIso (by congr 1; omega :
            D.obj (b + 1 - b) = D.obj 1)).hom) ▷
          D.obj c)) ≫
      (D.obj (a - 2) ◁ (α_ _ _ _).hom) ≫
      (D.obj (a - 2) ◁ (D.obj (b + 1) ◁ m1c)) ≫
      (α_ _ _ _).inv =
      ((spA_2 ▷ D.obj b) ▷ D.obj c) ≫
      ((α_ _ _ _).hom ▷ D.obj c) ≫ (α_ _ _ _).hom ≫
      (D.obj (a - 2) ◁
        (((sp11 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
          (D.obj 1 ◁ (m1b ≫ spb1)) ≫ (α_ _ _ _).inv ≫
          (m1b ▷ D.obj 1)) ▷ D.obj c)) ≫
      (D.obj (a - 2) ◁ (α_ _ _ _).hom) ≫
      (D.obj (a - 2) ◁ (D.obj (b + 1) ◁ m1c)) ≫
      (α_ _ _ _).inv := by
    have hmid :
        (D.obj (a - 2) ◁
          ((((((eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2)])).hom ≫ sp11) ▷
              D.obj b) ≫
            (α_ _ _ _).hom ≫ (D.obj 1 ◁ m1b)) ≫
          ((D.obj 1 ◁
              (spb1 ≫ (D.obj b ◁
                (eqToIso (by congr 1; omega :
                  D.obj 1 =
                  D.obj (b + 1 - b))).hom))) ≫
            (α_ _ _ _).inv ≫
            (D.merge 1 b (by omega) ▷ D.obj (b + 1 - b)))) ▷
            D.obj c)) ≫
        (D.obj (a - 2) ◁
          (((eqToIso (by congr 1; omega :
              D.obj (1 + b) = D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) = D.obj 1)).hom) ▷
            D.obj c)) =
        D.obj (a - 2) ◁
          (((sp11 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
            (D.obj 1 ◁ (m1b ≫ spb1)) ≫ (α_ _ _ _).inv ≫
            (m1b ▷ D.obj 1)) ▷ D.obj c) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight]
      congr 2
      simpa only [Category.assoc] using hsq_clean
    simp only [Category.assoc] at hmid ⊢
    congr 3
    rw [← Category.assoc (D.obj (a - 2) ◁ _), hmid]
  simp only [Category.assoc] at hRHS_simp ⊢
  change (((spA1 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
        (D.obj (a - 1) ◁ m1b)) ▷ D.obj c) ≫
      (α_ _ _ _).hom ≫
      (D.obj (a - 1) ◁
        ((((eqToIso rfl).hom ≫ spb1) ▷ D.obj c) ≫ (α_ _ _ _).hom ≫
          (D.obj b ◁ m1c))) ≫
      (α_ _ _ _).inv ≫
      (((spA2 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
        (D.obj (a - 2) ◁ m1b)) ▷ D.obj (c + 1)) = _
  rw [hRHS_simp]
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hstep1 :
      ((D.obj (a - 1) ◁ m1b) ▷ D.obj c) ≫
      (α_ _ _ _).hom ≫
      (D.obj (a - 1) ◁ (spb1 ▷ D.obj c)) ≫
      (D.obj (a - 1) ◁ (α_ _ _ _).hom) ≫
      (D.obj (a - 1) ◁ (D.obj b ◁ m1c)) ≫
      (α_ _ _ _).inv ≫
      ((spA2 ▷ D.obj b) ▷ D.obj (c + 1)) =
      ((spA2 ▷ (D.obj 1 ⊗ D.obj b)) ▷
        D.obj c) ≫
      (((D.obj (a - 2) ⊗ D.obj 1) ◁ m1b) ▷
        D.obj c) ≫
      (α_ _ _ _).hom ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (spb1 ▷ D.obj c)) ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (α_ _ _ _).hom) ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (D.obj b ◁ m1c)) ≫
      (α_ _ _ _).inv := by
    let M := (m1b ▷ D.obj c) ≫ (spb1 ▷ D.obj c) ≫
      (α_ _ _ _).hom ≫ (D.obj b ◁ m1c)
    have hwx : (D.obj (a - 1) ◁ M) ≫
        (spA2 ▷ (D.obj b ⊗ D.obj (c + 1))) =
        (spA2 ▷ ((D.obj 1 ⊗ D.obj b) ⊗
          D.obj c)) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁ M) :=
      whisker_exchange spA2 M
    have h1 : (D.obj (a - 1) ◁ M) ≫ (α_ _ _ _).inv ≫
        ((spA2 ▷ D.obj b) ▷ D.obj (c + 1)) =
        (spA2 ▷ ((D.obj 1 ⊗ D.obj b) ⊗
          D.obj c)) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁ M) ≫
        (α_ _ _ _).inv := by
      rw [← associator_inv_naturality_left, ← Category.assoc, hwx, Category.assoc]
    have h1' : (α_ _ _ _).hom ≫ (D.obj (a - 1) ◁ M) ≫ (α_ _ _ _).inv ≫
        ((spA2 ▷ D.obj b) ▷ D.obj (c + 1)) =
        (α_ _ _ _).hom ≫
        (spA2 ▷ ((D.obj 1 ⊗ D.obj b) ⊗
          D.obj c)) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁ M) ≫
        (α_ _ _ _).inv := by
      simpa only [Category.assoc] using congrArg ((α_ _ _ _).hom ≫ ·) h1
    rw [associator_naturality_middle_assoc]
    have h1'' : (α_ _ _ _).hom ≫
        (D.obj (a - 1) ◁ (m1b ▷ D.obj c)) ≫
        (D.obj (a - 1) ◁ (spb1 ▷ D.obj c)) ≫
        (D.obj (a - 1) ◁ (α_ _ _ _).hom) ≫
        (D.obj (a - 1) ◁ (D.obj b ◁ m1c)) ≫
        (α_ _ _ _).inv ≫
        ((spA2 ▷ D.obj b) ▷ D.obj (c + 1)) =
        ((spA2 ▷ (D.obj 1 ⊗ D.obj b)) ▷
          D.obj c) ≫
        (α_ _ _ _).hom ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁
          (m1b ▷ D.obj c)) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁
          (spb1 ▷ D.obj c)) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁ (α_ _ _ _).hom) ≫
        ((D.obj (a - 2) ⊗ D.obj 1) ◁
          (D.obj b ◁ m1c)) ≫
        (α_ _ _ _).inv := by
      rw [associator_naturality_left_assoc]
      simpa only [M, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h1'
    rw [h1'', associator_naturality_middle_assoc]
  have hstep1_ext := congrArg (· ≫
    (((α_ _ _ _).hom ▷ D.obj (c + 1)) ≫
      ((D.obj (a - 2) ◁ m1b) ▷ D.obj (c + 1)))) hstep1
  simp only [Category.assoc] at hstep1_ext
  rw [hstep1_ext]
  have hfront : ((spA1 ▷ D.obj b) ▷ D.obj c) ≫
      ((α_ _ _ _).hom ▷ D.obj c) ≫
      ((spA2 ▷ (D.obj 1 ⊗ D.obj b)) ▷
        D.obj c) =
      ((spA_2 ▷ D.obj b) ▷ D.obj c) ≫
      (𝟙 _ ⊗≫
        (D.obj (a - 2) ◁
          ((sp11 ▷ D.obj b) ▷ D.obj c)) ⊗≫
        𝟙 (((D.obj (a - 2) ⊗ D.obj 1) ⊗
          (D.obj 1 ⊗ D.obj b)) ⊗
          D.obj c)) := by
    have hmid : (spA1 ▷ D.obj b) ≫ (α_ _ _ _).hom ≫
        (spA2 ▷ (D.obj 1 ⊗ D.obj b)) =
        ((spA1 ≫ (spA2 ▷ D.obj 1)) ▷ D.obj b) ≫
        (α_ _ _ _).hom := by
      symm
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, associator_naturality_left]
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hmid, hsp_a']
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal
  have hfront_ext := congrArg (· ≫
    ((((D.obj (a - 2) ⊗ D.obj 1) ◁ m1b) ▷
        D.obj c) ≫
      (α_ _ _ _).hom ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (spb1 ▷ D.obj c)) ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁ (α_ _ _ _).hom) ≫
      ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (D.obj b ◁ m1c)) ≫
      (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ▷ D.obj (c + 1)) ≫
      ((D.obj (a - 2) ◁ m1b) ▷ D.obj (c + 1)))) hfront
  simp only [Category.assoc] at hfront_ext
  rw [hfront_ext]
  have hswap : ((D.obj (a - 2) ⊗ D.obj 1) ◁
        (D.obj b ◁ m1c)) ≫
      (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ▷ D.obj (c + 1)) ≫
      ((D.obj (a - 2) ◁ m1b) ▷ D.obj (c + 1)) =
      (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ▷ (D.obj 1 ⊗ D.obj c)) ≫
      ((D.obj (a - 2) ◁ m1b) ▷
        (D.obj 1 ⊗ D.obj c)) ≫
      ((D.obj (a - 2) ⊗ D.obj (b + 1)) ◁ m1c) := by
    have hwx := whisker_exchange
      ((α_ _ _ _).hom ≫ (D.obj (a - 2) ◁ m1b)) m1c
    rw [associator_inv_naturality_right_assoc]
    congr 1
    simpa only [MonoidalCategory.comp_whiskerRight, Category.assoc] using hwx
  rw [hswap]
  monoidal

private theorem serre_term0 (D : UpwardLadderData K q n C) (a b c : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (ha2 : 2 ≤ a) (hc1 : c + 1 ≤ n) :
    serreLeftSplit D a b c ha ha2 ≫
        (D.obj (a - 2) ◁
          ((if _h0 : b + 2 ≤ n then
              D.ladderF 2 b b ≫ D.ladderE (2 + b) (b - b) 1 ≫
                ((eqToIso (by congr 1; omega :
                  D.obj (2 + b - 1) =
                  D.obj (1 + b))).hom ⊗ₘ
                 (eqToIso (by congr 1; omega :
                  D.obj (b - b + 1) =
                  D.obj (b + 1 - b))).hom)
            else 0) ▷ D.obj c)) ≫
        serreRightMerge D a b c hc1 =
      (D.ladderE0 a b c 2 ≫ D.ladderE1 (a - 2) (b + 2) c 1 :
        _ ⟶ (D.obj (a - 2) ⊗ D.obj (b + 1)) ⊗
          D.obj (c + 1)) := by
  by_cases hb2 : b + 2 ≤ n
  · simp only [hb2, ↓reduceDIte]
    rw [D.ladderF_full (by omega) hb (by omega)]
    have hE_z : D.ladderE (2 + b) (b - b) 1 =
        (D.obj (2 + b) ◁
          (eqToIso (by rw [Nat.sub_self]; exact D.obj_zero)).hom) ≫
        (ρ_ (D.obj (2 + b))).hom ≫
        (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 + b)])).hom ≫
        D.split (2 + b - 1) 1 (by omega) ≫
        (D.obj (2 + b - 1) ◁
          (eqToIso (by congr 1; omega :
            D.obj 1 = D.obj (b - b + 1))).hom) := by
      have hgen : ∀ (z : ℕ) (hz : z = 0),
          D.ladderE (2 + b) z 1 =
            (D.obj (2 + b) ◁
              (eqToIso (by subst hz; exact D.obj_zero)).hom) ≫
            (ρ_ (D.obj (2 + b))).hom ≫
            (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 + b)])).hom ≫
            D.split (2 + b - 1) 1 (by omega) ≫
            (D.obj (2 + b - 1) ◁
              (eqToIso (by subst hz; simp)).hom) := by
        intro z hz; subst hz
        exact D.ladderE_right_zero (by omega) (by omega)
      exact hgen (b - b) (Nat.sub_self b)
    rw [hE_z]
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, serreLeftSplit,
      serreRightMerge]
    rw [D.ladderE_def_valid (k := a) (l := b) (s := 2) ⟨ha, hb, ha2, hb2⟩,
      D.ladderE_def_valid (k := b + 2) (l := c) (s := 1) ⟨hb2, hc, by omega, hc1⟩]
    have hinner :
        D.merge 2 b (by omega) ≫
          (ρ_ (D.obj (2 + b))).inv ≫
          (D.obj (2 + b) ◁
            (eqToIso (by rw [Nat.sub_self]; exact (D.obj_zero).symm :
              𝟙_ C = D.obj (b - b))).hom) ≫
          (D.obj (2 + b) ◁
            (eqToIso (by rw [Nat.sub_self]; exact D.obj_zero :
              D.obj (b - b) = 𝟙_ C)).hom) ≫
          (ρ_ (D.obj (2 + b))).hom ≫
          (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 + b)])).hom ≫
          D.split (2 + b - 1) 1 (by omega) ≫
          (D.obj (2 + b - 1) ◁
            (eqToIso (by congr 1; omega :
              D.obj 1 = D.obj (b - b + 1))).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (2 + b - 1) =
              D.obj (1 + b))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b - b + 1) =
              D.obj (b + 1 - b))).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (1 + b) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) =
              D.obj 1)).hom) =
        D.merge 2 b (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom ≫
          D.split (b + 1) 1 (by omega) := by
      have h0_cancel :
          (D.obj (2 + b) ◁
            (eqToIso (by rw [Nat.sub_self]; exact (D.obj_zero).symm :
              𝟙_ C = D.obj (b - b))).hom) ≫
          (D.obj (2 + b) ◁
            (eqToIso (by rw [Nat.sub_self]; exact D.obj_zero :
              D.obj (b - b) = 𝟙_ C)).hom) = 𝟙 _ := by
        rw [← MonoidalCategory.whiskerLeft_comp]
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, MonoidalCategory.whiskerLeft_id]
      rw [← Category.assoc (D.obj (2 + b) ◁ _),
        h0_cancel, Category.id_comp, Iso.inv_hom_id_assoc]
      have hten : (D.obj (2 + b - 1) ◁
            (eqToIso (by congr 1; omega :
              D.obj 1 = D.obj (b - b + 1))).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (2 + b - 1) =
              D.obj (1 + b))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b - b + 1) =
              D.obj (b + 1 - b))).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (1 + b) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) =
              D.obj 1)).hom) =
          ((eqToIso (by congr 1; omega :
            D.obj (2 + b - 1) =
            D.obj (b + 1))).hom ▷ D.obj 1) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans,
          eqToHom_refl, Category.id_comp, tensorHom_id]
      rw [hten]
      have hgen : ∀ (x y : ℕ) (hxy : x = y) (hx : x + 1 ≤ n) (hy : y + 1 ≤ n),
          (eqToIso (by rw [hxy])).hom ≫ D.split y 1 hy =
            D.split x 1 hx ≫
              ((eqToIso (by rw [hxy])).hom ▷ D.obj 1) := by
        intro x y hxy hx hy; subst hxy; simp
      have hsp := hgen (2 + b - 1) (b + 1) (by omega) (by omega) (by omega)
      congr 1
      rw [← hsp]
      simp only [← Category.assoc, eqToIso.hom, eqToHom_trans]
    simp only [Category.assoc]
    have hmerge_inner :
        (D.obj (a - 2) ◁
          ((D.merge 2 b (by omega) ≫
            (ρ_ (D.obj (2 + b))).inv ≫
            (D.obj (2 + b) ◁
              (eqToIso (by rw [Nat.sub_self]; exact (D.obj_zero).symm :
                𝟙_ C = D.obj (b - b))).hom) ≫
            (D.obj (2 + b) ◁
              (eqToIso (by rw [Nat.sub_self]; exact D.obj_zero :
                D.obj (b - b) = 𝟙_ C)).hom) ≫
            (ρ_ (D.obj (2 + b))).hom ≫
            (eqToIso (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 + b)])).hom ≫
            D.split (2 + b - 1) 1 (by omega) ≫
            (D.obj (2 + b - 1) ◁
              (eqToIso (by congr 1; omega :
                D.obj 1 =
                D.obj (b - b + 1))).hom) ≫
            ((eqToIso (by congr 1; omega :
                D.obj (2 + b - 1) =
                D.obj (1 + b))).hom ⊗ₘ
              (eqToIso (by congr 1; omega :
                D.obj (b - b + 1) =
                D.obj (b + 1 - b))).hom)) ▷
            D.obj c)) ≫
        (D.obj (a - 2) ◁
          (((eqToIso (by congr 1; omega :
              D.obj (1 + b) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) =
              D.obj 1)).hom) ▷
            D.obj c)) =
        D.obj (a - 2) ◁
          ((D.merge 2 b (by omega) ≫
            (eqToIso (by rw [Nat.add_comm])).hom ≫
            D.split (b + 1) 1 (by omega)) ▷ D.obj c) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight]
      congr 2
      simpa only [Category.assoc] using hinner
    rw [← Category.assoc (D.obj (a - 2) ◁ _), hmerge_inner]
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  · have hz : D.ladderE a b 2 = 0 :=
      D.ladderE_eq_zero (fun h ↦ hb2 h.2.2.2)
    simp [hb2, UpwardLadderData.ladderE0, hz]

private theorem serre_term1 (D : UpwardLadderData K q n C) (a b c : ℕ)
    (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (ha2 : 2 ≤ a) (hb1 : b + 1 ≤ n) (hc1 : c + 1 ≤ n) :
    serreLeftSplit D a b c ha ha2 ≫
        (D.obj (a - 2) ◁
          ((if h1 : 1 ≤ b then
              D.ladderF 2 b (b - 1) ≫
                D.ladderE (2 + (b - 1)) (b - (b - 1)) 0 ≫
                ((eqToIso (by congr 1; omega :
                  D.obj (2 + (b - 1) - 0) =
                  D.obj (1 + b))).hom ⊗ₘ
                 (eqToIso (by congr 1; omega :
                  D.obj (b - (b - 1) + 0) =
                  D.obj (b + 1 - b))).hom)
            else 0) ▷ D.obj c)) ≫
        serreRightMerge D a b c hc1 =
      (if hb0 : 1 ≤ b then
        D.ladderE1 a b c 1 ≫
          D.ladderE0 a (b - 1) (c + 1) 2 ≫
          ((D.obj (a - 2) ◁
            (eqToIso (by congr 1; omega :
              D.obj (b - 1 + 2) = D.obj (b + 1))).hom) ▷
            D.obj (c + 1))
      else 0) := by
  by_cases hb_pos : 1 ≤ b
  · simp only [hb_pos, ↓reduceDIte]
    have hEz : D.ladderE (2 + (b - 1)) (b - (b - 1)) 0 =
        ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) :=
      D.ladderE_zero (by omega) (by omega)
    rw [hEz, D.ladderF_def_valid (k := 2) (l := b) (r := b - 1)
      ⟨by omega, hb, by omega, by omega⟩]
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, serreLeftSplit,
      serreRightMerge]
    rw [D.ladderE_def_valid (k := b) (l := c) (s := 1) ⟨hb, hc, hb_pos, hc1⟩,
      D.ladderE_def_valid (k := a) (l := b - 1) (s := 2) ⟨ha, by omega, ha2, by omega⟩]
    have hinner :
        (D.obj 2 ◁
          ((eqToIso (by rw [Nat.add_sub_of_le (by omega : b - 1 ≤ b)])).hom ≫
            D.split (b - 1) (b - (b - 1)) (by omega))) ≫
        (α_ _ _ _).inv ≫
        (D.merge 2 (b - 1) (by omega) ▷
          D.obj (b - (b - 1))) ≫
        ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) ≫
        ((eqToIso (by congr 1; omega :
            D.obj (2 + (b - 1) - 0) =
            D.obj (1 + b))).hom ⊗ₘ
          (eqToIso (by congr 1; omega :
            D.obj (b - (b - 1) + 0) =
            D.obj (b + 1 - b))).hom) ≫
        ((eqToIso (by congr 1; omega :
            D.obj (1 + b) =
            D.obj (b + 1))).hom ⊗ₘ
          (eqToIso (by congr 1; omega :
            D.obj (b + 1 - b) =
            D.obj 1)).hom) =
        (D.obj 2 ◁
          ((eqToIso (by rw [Nat.sub_add_cancel hb_pos])).hom ≫
            D.split (b - 1) 1 (by omega))) ≫
        (α_ _ _ _).inv ≫
        ((D.merge 2 (b - 1) (by omega) ≫
          (eqToIso (by rw [Nat.add_comm])).hom ≫
          (eqToIso (by congr 1; omega :
            D.obj (b - 1 + 2) =
            D.obj (b + 1))).hom) ▷ D.obj 1) := by
      have hten : ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (2 + (b - 1) - 0) =
              D.obj (1 + b))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b - (b - 1) + 0) =
              D.obj (b + 1 - b))).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (1 + b) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) =
              D.obj 1)).hom) =
          ((eqToIso (by congr 1; omega :
              D.obj (2 + (b - 1)) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b - (b - 1)) =
              D.obj 1)).hom) := by
        simp only [tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans]
      rw [hten]
      have hgen : ∀ (y : ℕ) (hy : y = 1) (hle : b - 1 + y ≤ n),
          (D.obj 2 ◁
            ((eqToIso (by congr 1; omega :
                D.obj b = D.obj (b - 1 + y))).hom ≫
              D.split (b - 1) y hle)) ≫
          (α_ _ _ _).inv ≫
          (D.merge 2 (b - 1) (by omega) ▷ D.obj y) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (2 + (b - 1)) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by rw [hy])).hom) =
          (D.obj 2 ◁
            ((eqToIso (by rw [Nat.sub_add_cancel hb_pos])).hom ≫
              D.split (b - 1) 1 (by omega))) ≫
          (α_ _ _ _).inv ≫
          (((D.merge 2 (b - 1) (by omega) ≫
            (eqToIso (by rw [Nat.add_comm])).hom) ≫
            (eqToIso (by congr 1; omega :
              D.obj (b - 1 + 2) =
              D.obj (b + 1))).hom) ▷ D.obj 1) := by
        intro y hy hle; subst hy
        simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id,
          MonoidalCategory.comp_whiskerRight, eqToIso.hom, eqToHom_trans, Category.assoc]
      simpa only [Category.assoc] using hgen (b - (b - 1)) (by omega) (by omega)
    simp only [Category.assoc]
    have hmerge_inner :
        (D.obj (a - 2) ◁
          (((D.obj 2 ◁
            ((eqToIso (by rw [Nat.add_sub_of_le (by omega : b - 1 ≤ b)])).hom ≫
              D.split (b - 1) (b - (b - 1)) (by omega))) ≫
          (α_ _ _ _).inv ≫
          (D.merge 2 (b - 1) (by omega) ▷
            D.obj (b - (b - 1))) ≫
          ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) ≫
          ((eqToIso (by congr 1; omega :
              D.obj (2 + (b - 1) - 0) =
              D.obj (1 + b))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b - (b - 1) + 0) =
              D.obj (b + 1 - b))).hom)) ▷
            D.obj c)) ≫
        (D.obj (a - 2) ◁
          (((eqToIso (by congr 1; omega :
              D.obj (1 + b) =
              D.obj (b + 1))).hom ⊗ₘ
            (eqToIso (by congr 1; omega :
              D.obj (b + 1 - b) =
              D.obj 1)).hom) ▷
            D.obj c)) =
        D.obj (a - 2) ◁
          (((D.obj 2 ◁
            ((eqToIso (by rw [Nat.sub_add_cancel hb_pos])).hom ≫
              D.split (b - 1) 1 (by omega))) ≫
          (α_ _ _ _).inv ≫
          (((D.merge 2 (b - 1) (by omega) ≫
            (eqToIso (by rw [Nat.add_comm])).hom) ≫
            (eqToIso (by congr 1; omega :
              D.obj (b - 1 + 2) =
              D.obj (b + 1))).hom) ▷ D.obj 1)) ▷
            D.obj c) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight]
      congr 2
      simpa only [Category.assoc] using hinner
    rw [← Category.assoc (D.obj (a - 2) ◁ _), hmerge_inner]
    let spA := (eqToIso (by rw [Nat.sub_add_cancel ha2])).hom ≫
      D.split (a - 2) 2 (by omega)
    let spB := (eqToIso (by rw [Nat.sub_add_cancel hb_pos])).hom ≫
      D.split (b - 1) 1 (by omega)
    let m2b := D.merge 2 (b - 1) (by omega) ≫
      (eqToIso (by rw [Nat.add_comm])).hom
    let e := (eqToIso (by congr 1; omega :
      D.obj (b - 1 + 2) = D.obj (b + 1))).hom
    let m1c := D.merge 1 c (by omega) ≫ (eqToIso (by rw [Nat.add_comm])).hom
    change ((spA ▷ _) ▷ _) ≫ ((α_ _ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ ((((_ ◁ spB) ≫ (α_ _ _ _).inv ≫ ((m2b ≫ e) ▷ _)) ▷ _))) ≫
      (_ ◁ (α_ _ _ _).hom) ≫ (_ ◁ (_ ◁ m1c)) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ (_ ◁ ((spB ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ m1c))) ≫ (α_ _ _ _).inv ≫
      (((spA ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ m2b)) ▷ _) ≫ ((_ ◁ e) ▷ _)
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    have hsw1 : ((m2b ▷ D.obj 1) ▷ D.obj c) ≫
        ((e ▷ D.obj 1) ▷ D.obj c) ≫
        (α_ _ _ _).hom ≫ (D.obj (b + 1) ◁ m1c) =
        (α_ _ _ _).hom ≫
        ((D.obj 2 ⊗ D.obj (b - 1)) ◁ m1c) ≫
        (m2b ▷ D.obj (c + 1)) ≫
        (e ▷ D.obj (c + 1)) := by
      rw [← MonoidalCategory.comp_whiskerRight_assoc,
        ← MonoidalCategory.comp_whiskerRight, associator_naturality_left_assoc]
      congr 1
      have hwx := (whisker_exchange (m2b ≫ e) m1c).symm
      simpa only [MonoidalCategory.comp_whiskerRight] using hwx
    have hsw1' := congrArg (D.obj (a - 2) ◁ ·) hsw1
    simp only [MonoidalCategory.whiskerLeft_comp] at hsw1'
    have hsw1_ext := congrArg (· ≫ (α_ _ _ _).inv) hsw1'
    simp only [Category.assoc] at hsw1_ext
    rw [hsw1_ext]
    have hsw3 : (D.obj (a - 2) ◁
          ((D.obj 2 ⊗ D.obj (b - 1)) ◁ m1c)) ≫
        (D.obj (a - 2) ◁
          (m2b ▷ D.obj (c + 1))) ≫
        (D.obj (a - 2) ◁
          (e ▷ D.obj (c + 1))) ≫
        (α_ _ _ _).inv =
        (D.obj (a - 2) ◁
          ((D.obj 2 ⊗ D.obj (b - 1)) ◁ m1c)) ≫
        (α_ _ _ _).inv ≫
        ((D.obj (a - 2) ◁ m2b) ▷ D.obj (c + 1)) ≫
        ((D.obj (a - 2) ◁ e) ▷ D.obj (c + 1)) := by
      rw [associator_inv_naturality_middle, associator_inv_naturality_middle_assoc]
    rw [hsw3]
    have hsw2 : ((spA ▷ D.obj b) ▷ D.obj c) ≫
        ((α_ _ _ _).hom ▷ D.obj c) ≫ (α_ _ _ _).hom ≫
        (D.obj (a - 2) ◁
          ((D.obj 2 ◁ spB) ▷ D.obj c)) =
        (α_ _ _ _).hom ≫
        (D.obj a ◁ (spB ▷ D.obj c)) ≫
        (α_ _ _ _).inv ≫
        ((spA ▷ (D.obj (b - 1) ⊗ D.obj 1)) ▷
          D.obj c) ≫
        ((α_ _ _ _).hom ▷ D.obj c) ≫ (α_ _ _ _).hom := by
      have hwx := whisker_exchange spA (spB ▷ D.obj c)
      have h1 : (α_ _ _ _).hom ≫
          (D.obj a ◁ (spB ▷ D.obj c)) ≫
          (α_ _ _ _).inv ≫
          ((spA ▷ (D.obj (b - 1) ⊗ D.obj 1)) ▷
            D.obj c) =
          (α_ _ _ _).hom ≫
          (spA ▷ (D.obj b ⊗ D.obj c)) ≫
          ((D.obj (a - 2) ⊗ D.obj 2) ◁
            (spB ▷ D.obj c)) ≫
          (α_ _ _ _).inv := by
        congr 1
        rw [← associator_inv_naturality_left, ← Category.assoc, hwx, Category.assoc]
      have h1' := congrArg (· ≫ (((α_ _ _ _).hom ▷ D.obj c) ≫
        (α_ _ _ _).hom)) h1
      simp only [Category.assoc] at h1'
      rw [h1']
      monoidal
    have hsw2_ext := congrArg (· ≫
      ((D.obj (a - 2) ◁ ((α_ _ _ _).inv ▷ D.obj c)) ≫
        (D.obj (a - 2) ◁ (α_ _ _ _).hom) ≫
        (D.obj (a - 2) ◁
          ((D.obj 2 ⊗ D.obj (b - 1)) ◁ m1c)) ≫
        (α_ _ _ _).inv ≫
        ((D.obj (a - 2) ◁ m2b) ▷ D.obj (c + 1)) ≫
        ((D.obj (a - 2) ◁ e) ▷ D.obj (c + 1)))) hsw2
    simp only [Category.assoc] at hsw2_ext
    rw [hsw2_ext]
    have hsw4 : (D.obj a ◁ (D.obj (b - 1) ◁ m1c)) ≫
        (α_ _ _ _).inv ≫
        ((spA ▷ D.obj (b - 1)) ▷ D.obj (c + 1)) =
        (α_ _ _ _).inv ≫
        ((spA ▷ D.obj (b - 1)) ▷
          (D.obj 1 ⊗ D.obj c)) ≫
        (((D.obj (a - 2) ⊗ D.obj 2) ⊗
          D.obj (b - 1)) ◁ m1c) := by
      rw [associator_inv_naturality_right_assoc]
      congr 1
      exact whisker_exchange (spA ▷ D.obj (b - 1)) m1c
    have hsw4_ext := congrArg (· ≫
      (((α_ _ _ _).hom ▷ D.obj (c + 1)) ≫
        ((D.obj (a - 2) ◁ m2b) ▷ D.obj (c + 1)) ≫
        ((D.obj (a - 2) ◁ e) ▷ D.obj (c + 1)))) hsw4
    simp only [Category.assoc] at hsw4_ext
    rw [hsw4_ext]
    monoidal
  · simp [hb_pos]

/-- Divided-power Serre relation on three upward strands in `Spider K q n`:
$E_0 E_1 E_0 = E_0^{(2)} E_1 + E_1 E_0^{(2)}$ (`webs.tex`, lines 479–558).
Out-of-range terms (when $b = 0$) vanish by the spider zero-label convention (`webs.tex`,
line 250). -/
theorem UpwardLadderData.serre_divided (D : UpwardLadderData K q n C)
    (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (D.ladderE0 a b c 1 ≫
        D.ladderE1 (a - 1) (b + 1) c 1 ≫
        D.ladderE0 (a - 1) b (c + 1) 1 :
        (D.obj a ⊗ D.obj b) ⊗
          D.obj c ⟶
        (D.obj (a - 2) ⊗ D.obj (b + 1)) ⊗
          D.obj (c + 1)) =
      (D.ladderE0 a b c 2 ≫
        D.ladderE1 (a - 2) (b + 2) c 1 :
        _ ⟶ (D.obj (a - 2) ⊗ D.obj (b + 1)) ⊗
          D.obj (c + 1)) +
      (if hb0 : 1 ≤ b then
        D.ladderE1 a b c 1 ≫
          D.ladderE0 a (b - 1) (c + 1) 2 ≫
          ((D.obj (a - 2) ◁
            (eqToIso (by congr 1; omega :
              D.obj (b - 1 + 2) = D.obj (b + 1))).hom) ▷
            D.obj (c + 1))
      else 0) := by
  by_cases hvalid : 2 ≤ a ∧ b + 1 ≤ n ∧ c + 1 ≤ n
  · rcases hvalid with ⟨ha2, hb1, hc1⟩
    have hsw := D.square_switch_FE
      2 b b 1 (by omega) hb (by omega) hb1 (by omega) (by omega)
    have hcoeff0 : qBinom q (((2 : ℕ) : ℤ) - (b : ℕ) + (b : ℕ) - (1 : ℕ)) 0 = 1 :=
      qBinom_zero_right q _
    have hcoeff1 : qBinom q (((2 : ℕ) : ℤ) - (b : ℕ) + (b : ℕ) - (1 : ℕ)) 1 = 1 := by
      have hm : ((2 : ℕ) : ℤ) - (b : ℕ) + (b : ℕ) - (1 : ℕ) = 1 := by omega
      rw [hm, qBinom_one_right hq.sub_inv_ne_zero]
      exact quantumInteger_one hq.sub_inv_ne_zero
    have hsum_split :
        (∑ t ∈ Finset.range (min b 1 + 1),
          if ht : t ≤ min b 1 ∧ b - t ≤ b ∧ 2 + (b - t) ≤ n then
            qBinom q (((2 : ℕ) : ℤ) - (b : ℕ) + (b : ℕ) - (1 : ℕ)) t •
              (D.ladderF 2 b (b - t) ≫
                D.ladderE (2 + (b - t)) (b - (b - t)) (1 - t) ≫
                ((eqToIso (by congr 1; omega :
                  D.obj (2 + (b - t) - (1 - t)) =
                  D.obj (1 + b))).hom ⊗ₘ
                 (eqToIso (by congr 1; omega :
                  D.obj (b - (b - t) + (1 - t)) =
                  D.obj (b + 1 - b))).hom))
          else 0) =
        (if h0 : b + 2 ≤ n then
            D.ladderF 2 b b ≫ D.ladderE (2 + b) (b - b) 1 ≫
              ((eqToIso (by congr 1; omega :
                D.obj (2 + b - 1) =
                D.obj (1 + b))).hom ⊗ₘ
               (eqToIso (by congr 1; omega :
                D.obj (b - b + 1) =
                D.obj (b + 1 - b))).hom)
          else 0) +
        (if h1 : 1 ≤ b then
            D.ladderF 2 b (b - 1) ≫
              D.ladderE (2 + (b - 1)) (b - (b - 1)) 0 ≫
              ((eqToIso (by congr 1; omega :
                D.obj (2 + (b - 1) - 0) =
                D.obj (1 + b))).hom ⊗ₘ
               (eqToIso (by congr 1; omega :
                D.obj (b - (b - 1) + 0) =
                D.obj (b + 1 - b))).hom)
          else 0) := by
      by_cases hb0 : b = 0
      · subst hb0
        have hmin : min 0 1 = 0 := Nat.min_eq_left (Nat.zero_le 1)
        rw [Finset.sum_congr (show Finset.range (min 0 1 + 1) = Finset.range 1 by rw [hmin])
          (fun _ _ ↦ rfl), Finset.sum_range_one]
        have hnot : ¬ (1 ≤ 0) := by omega
        simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_le, le_refl, true_and, hcoeff0, one_smul,
          hnot, ↓reduceDIte, add_zero]
      · have hb_pos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        have hmin : min b 1 = 1 := Nat.min_eq_right hb_pos
        rw [Finset.sum_congr (show Finset.range (min b 1 + 1) = Finset.range 2 by rw [hmin])
          (fun _ _ ↦ rfl), Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.zero_le, Nat.sub_zero, le_refl, true_and, hcoeff0, hcoeff1, one_smul,
          hb_pos, ↓reduceDIte]
        congr 1
        · split_ifs <;> first | rfl | omega
        · split_ifs with hok
          · rfl
          · exfalso; apply hok; omega
    rw [serre_lhs_factor D a b c ha hb hc ha2 hb1 hc1, hsw, hsum_split,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add,
      serre_term0 D a b c ha hb hc ha2 hc1, serre_term1 D a b c ha hb hc ha2 hb1 hc1]
  · have hcases : ¬ 2 ≤ a ∨ ¬ b + 1 ≤ n ∨ ¬ c + 1 ≤ n := by omega
    rcases hcases with h | h | h
    · have h1 : D.ladderE (a - 1) b 1 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h (by omega))
      have h2 : D.ladderE a b 2 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.1)
      have h3 : D.ladderE a (b - 1) 2 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.1)
      simp [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, h1, h2, h3]
    · have h1 : D.ladderE a b 1 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.2)
      have h2 : D.ladderE a b 2 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h (by omega))
      have h3 : ∀ (hb0 : 1 ≤ b), D.ladderE a (b - 1) 2 = 0 := fun hb0 ↦
        D.ladderE_eq_zero (fun hv ↦ h (by omega))
      by_cases hb0 : 1 ≤ b
      · simp [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, h1, h2, h3 hb0, hb0]
      · simp [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, h1, h2, hb0]
    · have h1 : D.ladderE (b + 1) c 1 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.2)
      have h2 : D.ladderE (b + 2) c 1 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.2)
      have h3 : D.ladderE b c 1 = 0 :=
        D.ladderE_eq_zero (fun hv ↦ h hv.2.2.2)
      simp [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, h1, h2, h3]


end SerreAbstract

section SerreWeb

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-- Canonical `UpwardLadderData` for `Spider K q n`. -/
@[expose]
def spiderUpwardData (K : Type u) [Field K] (q : K) (n : ℕ) :
    UpwardLadderData K q n (Spider K q n) where
  obj k := Spider.strandObj K q n k .up
  obj_zero := Spider.strandObj_zero
  merge k l hkl := Spider.merge0n K q n k l hkl
  split k l hkl := Spider.split0n K q n k l hkl
  ladderE k l s := Spider.ladderE K q n k l s
  ladderF k l r := Spider.ladderF K q n k l r
  coassoc_split := Spider.coassoc_split
  ladderE_def_valid := Spider.ladderE_def_valid
  ladderF_def_valid := Spider.ladderF_def_valid
  ladderE_eq_zero := Spider.ladderE_eq_zero
  ladderE_zero := Spider.ladderE_zero
  ladderF_full := Spider.ladderF_full
  ladderE_right_zero := Spider.ladderE_right_zero
  square_switch_FE := Spider.square_switch_FE

/-- Divided-power Serre relation on three upward strands in `Spider K q n`:
$E_0 E_1 E_0 = E_0^{(2)} E_1 + E_1 E_0^{(2)}$ (`webs.tex`, lines 479–558). -/
theorem Spider.serre_web_divided (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (Spider.ladderE0 K q n a b c 1 ≫
        Spider.ladderE1 K q n (a - 1) (b + 1) c 1 ≫
        Spider.ladderE0 K q n (a - 1) b (c + 1) 1 :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c + 1) .up) =
      (Spider.ladderE0 K q n a b c 2 ≫
        Spider.ladderE1 K q n (a - 2) (b + 2) c 1 :
        _ ⟶ (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c + 1) .up) +
      (if hb0 : 1 ≤ b then
        Spider.ladderE1 K q n a b c 1 ≫
          Spider.ladderE0 K q n a (b - 1) (c + 1) 2 ≫
          ((Spider.strandObj K q n (a - 2) .up ◁
            (eqToIso (by congr 1; omega :
              Spider.strandObj K q n (b - 1 + 2) .up = Spider.strandObj K q n (b + 1) .up)).hom) ▷
            Spider.strandObj K q n (c + 1) .up)
      else 0) :=
  (spiderUpwardData K q n).serre_divided hq a b c ha hb hc

/-- **Lemma 2.1, Eq. (2.13)** (`lem:consequences`, `eq:serre`): the quantum Serre relation on
three upward strands in $\mathcal{S}p(\mathrm{SL}_n)$:
$E_0 E_0 E_1 - [2]_q E_0 E_1 E_0 + E_1 E_0 E_0 = 0$. -/
theorem Spider.serre_web (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (Spider.ladderE0 K q n a b c 1 ≫
        Spider.ladderE0 K q n (a - 1) (b + 1) c 1 ≫
        Spider.ladderE1 K q n (a - 2) (b + 2) c 1 :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c + 1) .up) -
      quantumInteger q 2 •
        (Spider.ladderE0 K q n a b c 1 ≫
          Spider.ladderE1 K q n (a - 1) (b + 1) c 1 ≫
          Spider.ladderE0 K q n (a - 1) b (c + 1) 1 :
          _ ⟶ (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
            Spider.strandObj K q n (c + 1) .up) +
      (if hb0 : 1 ≤ b then
        Spider.ladderE1 K q n a b c 1 ≫
          Spider.ladderE0 K q n a (b - 1) (c + 1) 1 ≫
          Spider.ladderE0 K q n (a - 1) (b - 1 + 1) (c + 1) 1 ≫
          ((Spider.strandObj K q n (a - 2) .up ◁
            (eqToIso (by congr 1; omega :
              Spider.strandObj K q n (b - 1 + 1 + 1) .up =
                Spider.strandObj K q n (b + 1) .up)).hom) ▷
            Spider.strandObj K q n (c + 1) .up)
      else 0) = 0 := by
  have hdiv := Spider.serre_web_divided (K := K) (q := q) (n := n) hq a b c ha hb hc
  have hq2 : qBinom q ((1 + 1 : ℕ) : ℤ) 1 = quantumInteger q 2 := by
    simpa using qBinom_one_right hq.sub_inv_ne_zero (2 : ℤ)
  have hterm1 : (Spider.ladderE0 K q n a b c 1 ≫
        Spider.ladderE0 K q n (a - 1) (b + 1) c 1 ≫
        Spider.ladderE1 K q n (a - 2) (b + 2) c 1 :
        _ ⟶ (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c + 1) .up) =
      quantumInteger q 2 • (Spider.ladderE0 K q n a b c 2 ≫
        Spider.ladderE1 K q n (a - 2) (b + 2) c 1 :
        _ ⟶ (Spider.strandObj K q n (a - 2) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c + 1) .up) := by
    by_cases hvalid : 2 ≤ a ∧ b + 2 ≤ n
    · have hsq := Spider.square_removal_E (K := K) (q := q) (n := n) a b 1 1 ha hb hvalid.1 hvalid.2
      rw [hq2] at hsq
      simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight,
        Category.comp_id] at hsq
      have hsq' : Spider.ladderE0 K q n a b c 1 ≫ Spider.ladderE0 K q n (a - 1) (b + 1) c 1 =
          quantumInteger q 2 • Spider.ladderE0 K q n a b c 2 := by
        simp only [Spider.ladderE0, ← MonoidalCategory.comp_whiskerRight, hsq,
          MonoidalLinear.smul_whiskerRight]
      rw [← Category.assoc, hsq', Linear.smul_comp]
    · have hcases : ¬ 2 ≤ a ∨ ¬ b + 2 ≤ n := by omega
      rcases hcases with h | h
      · have hz1 : Spider.ladderE K q n (a - 1) (b + 1) 1 = 0 :=
          Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
        have hz2 : Spider.ladderE K q n a b 2 = 0 :=
          Spider.ladderE_eq_zero (fun hv ↦ h hv.2.2.1)
        simp [Spider.ladderE0, hz1, hz2]
      · have hz1 : Spider.ladderE K q n (a - 1) (b + 1) 1 = 0 :=
          Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
        have hz2 : Spider.ladderE K q n a b 2 = 0 :=
          Spider.ladderE_eq_zero (fun hv ↦ h hv.2.2.2)
        simp [Spider.ladderE0, hz1, hz2]
  have hterm3 : (if hb0 : 1 ≤ b then
        Spider.ladderE1 K q n a b c 1 ≫
          Spider.ladderE0 K q n a (b - 1) (c + 1) 1 ≫
          Spider.ladderE0 K q n (a - 1) (b - 1 + 1) (c + 1) 1 ≫
          ((Spider.strandObj K q n (a - 2) .up ◁
            (eqToIso (by congr 1; omega :
              Spider.strandObj K q n (b - 1 + 1 + 1) .up =
                Spider.strandObj K q n (b + 1) .up)).hom) ▷
            Spider.strandObj K q n (c + 1) .up)
      else 0) =
      quantumInteger q 2 • (if hb0 : 1 ≤ b then
        Spider.ladderE1 K q n a b c 1 ≫
          Spider.ladderE0 K q n a (b - 1) (c + 1) 2 ≫
          ((Spider.strandObj K q n (a - 2) .up ◁
            (eqToIso (by congr 1; omega :
              Spider.strandObj K q n (b - 1 + 2) .up = Spider.strandObj K q n (b + 1) .up)).hom) ▷
            Spider.strandObj K q n (c + 1) .up)
      else 0) := by
    by_cases hb0 : 1 ≤ b
    · simp only [hb0, ↓reduceDIte]
      by_cases hvalid : 2 ≤ a ∧ b + 1 ≤ n
      · have hsq := Spider.square_removal_E (K := K) (q := q) (n := n) a (b - 1) 1 1
          ha (by omega) hvalid.1 (by omega)
        rw [hq2] at hsq
        simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight,
          Category.comp_id] at hsq
        have hsq' : Spider.ladderE0 K q n a (b - 1) (c + 1) 1 ≫
            Spider.ladderE0 K q n (a - 1) (b - 1 + 1) (c + 1) 1 ≫
            ((Spider.strandObj K q n (a - 2) .up ◁
              (eqToIso (by congr 1; omega :
                Spider.strandObj K q n (b - 1 + 1 + 1) .up =
                  Spider.strandObj K q n (b + 1) .up)).hom) ▷
              Spider.strandObj K q n (c + 1) .up) =
            quantumInteger q 2 • (Spider.ladderE0 K q n a (b - 1) (c + 1) 2 ≫
              ((Spider.strandObj K q n (a - 2) .up ◁
                (eqToIso (by congr 1; omega :
                  Spider.strandObj K q n (b - 1 + 2) .up =
                    Spider.strandObj K q n (b + 1) .up)).hom) ▷
                Spider.strandObj K q n (c + 1) .up)) := by
          simp only [Spider.ladderE0, ← MonoidalCategory.comp_whiskerRight,
            ← MonoidalLinear.smul_whiskerRight]
          congr 1
          rw [← Category.assoc, hsq, Linear.smul_comp]
        rw [hsq', Linear.comp_smul]
      · have hcases : ¬ 2 ≤ a ∨ ¬ b + 1 ≤ n := by omega
        rcases hcases with h | h
        · have hz1 : Spider.ladderE K q n (a - 1) (b - 1 + 1) 1 = 0 :=
            Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
          have hz2 : Spider.ladderE K q n a (b - 1) 2 = 0 :=
            Spider.ladderE_eq_zero (fun hv ↦ h hv.2.2.1)
          simp [Spider.ladderE0, hz1, hz2]
        · have hz1 : Spider.ladderE K q n (a - 1) (b - 1 + 1) 1 = 0 :=
            Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
          have hz2 : Spider.ladderE K q n a (b - 1) 2 = 0 :=
            Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
          simp [Spider.ladderE0, hz1, hz2]
    · simp [hb0]
  rw [hterm1, hterm3, hdiv, smul_add]
  abel

end SerreWeb

end Papers.arxiv_1210_6437

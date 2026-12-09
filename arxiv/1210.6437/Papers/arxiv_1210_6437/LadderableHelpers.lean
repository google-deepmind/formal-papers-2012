/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableTensor

/-!
# Helper Lemmas for Generator Ladderability

Proves `spiderUpIso_append`, `isLadderable_of_cast`, and `isLadderable_webGen` (showing that all
six elementary web generators `merge`, `split`, `tagUpL`, `tagDownL`, `ev`, `coev` conjugated by
`spiderUpIso` are `IsLadderable`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LadderableHelpers

variable {K : Type u} [Field K] {q : K}

private theorem eqToIso_hom_comp {C : Type*} [Category* C] {A B D : C}
    (h1 : A = B) (h2 : B = D) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

private theorem eqToIso_hom_comp_assoc {C : Type*} [Category* C] {A B D E : C}
    (h1 : A = B) (h2 : B = D) (f : D ⟶ E) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom ≫ f = (eqToIso (h1.trans h2)).hom ≫ f := by
  subst h1 h2; simp

private theorem eqToIso_inv_eq {C : Type*} [Category* C] {A B : C} (h : A = B) :
    (eqToIso h).inv = (eqToIso h.symm).hom := by
  subst h; simp

private theorem functor_map_eqToHom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = (eqToIso (congrArg F.obj h)).hom := by
  subst h; simp

private theorem whiskerLeft_eqToIso_hom {C : Type*} [Category* C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ (eqToIso h).hom = (eqToIso (congrArg (X ⊗ ·) h)).hom := by
  subst h; simp

/-! ### 3. `spiderUpIso_append` and ladderability of the 6 `WebGen` generators -/

theorem spiderUpTensor_upWeight_append {n : ℕ} :
    ∀ (xs ys : List (Strand n)),
      spiderUpTensor K q n (upWeight (xs ++ ys)) =
        spiderUpTensor K q n (finPrepend (upWeight xs) (upWeight ys))
  | [], _ => rfl
  | s :: xs, ys =>
    congrArg (Spider.strandObj K q n (strandUpWeight s) .up ⊗ ·)
      (spiderUpTensor_upWeight_append xs ys)

private theorem spider_leftUnitor_inv_ofList {n : ℕ} (ys : List (Strand n)) :
    (λ_ ((toSpider K q n).obj (FreeSpider.ofList K n ys))).inv =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n ys)) := by
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 ⟨ys⟩)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_associator_inv_cons {n : ℕ} (s : Strand n) (xs ys : List (Strand n)) :
    (α_ ((toSpider K q n).obj (FreeSpider.ofList K n [s]))
        ((toSpider K q n).obj (FreeSpider.ofList K n xs))
        ((toSpider K q n).obj (FreeSpider.ofList K n ys))).inv =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n (s :: (xs ++ ys)))) := by
  change (toSpider K q n).map ((toFreeSpider K n).map
    (eqToIso (congrArg StrictSpider.mk (List.append_assoc [s] xs ys))).inv) = _
  have h : (eqToIso (congrArg StrictSpider.mk (List.append_assoc [s] xs ys))).inv =
      𝟙 (⟨s :: (xs ++ ys)⟩ : StrictSpider K n) := rfl
  exact (congrArg (toSpider K q n).map ((congrArg (toFreeSpider K n).map h).trans
    ((toFreeSpider K n).map_id _))).trans ((toSpider K q n).map_id _)

/-- Compatibility of `spiderUpIso` with list concatenation (`++`) and `spiderUpTensorPrependIso`. -/
theorem spiderUpIso_append {n : ℕ} (hq : IsGenericQuantumParameter q) :
    ∀ (xs ys : List (Strand n)),
      (spiderUpIso (K := K) (n := n) hq (xs ++ ys)).hom ≫
        (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs ys)).hom ≫
        (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom =
      (spiderUpIso hq xs).hom ⊗ₘ (spiderUpIso hq ys).hom
  | [], ys => by
    have h12 : (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) [] ys)).hom ≫
        (spiderUpTensorPrependIso K q n (upWeight ([] : List (Strand n))) (upWeight ys)).hom =
        (λ_ (spiderUpTensor K q n (upWeight ys))).inv := Category.id_comp _
    have h3 : (spiderUpIso hq ([] : List (Strand n))).hom = 𝟙 (𝟙_ (Spider K q n)) := by
      rw [spiderUpIso_nil]; rfl
    have hgen : ∀ (p : spiderUpTensor K q n (upWeight ys) ⟶
          𝟙_ (Spider K q n) ⊗ spiderUpTensor K q n (upWeight ys))
        (u : 𝟙_ (Spider K q n) ⟶ 𝟙_ (Spider K q n)),
        p = (λ_ (spiderUpTensor K q n (upWeight ys))).inv →
        u = 𝟙 (𝟙_ (Spider K q n)) →
        (spiderUpIso hq ys).hom ≫ p = u ⊗ₘ (spiderUpIso hq ys).hom := fun p u hp hu ↦ by
      rw [hp, hu, leftUnitor_inv_naturality, spider_leftUnitor_inv_ofList,
        Category.id_comp, MonoidalCategory.id_tensorHom]
    exact hgen _ _ h12 h3
  | s :: xs, ys => by
    have ih := spiderUpIso_append hq xs ys
    have hc1 : spiderUpIso hq ((s :: xs) ++ ys) =
        strandToUpIso hq s ⊗ᵢ spiderUpIso hq (xs ++ ys) :=
      spiderUpIso_cons hq s (xs ++ ys)
    have hc2 : spiderUpIso hq (s :: xs) = strandToUpIso hq s ⊗ᵢ spiderUpIso hq xs :=
      spiderUpIso_cons hq s xs
    have hEq : (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) (s :: xs) ys)).hom =
        Spider.strandObj K q n (strandUpWeight s) .up ◁
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs ys)).hom :=
      (whiskerLeft_eqToIso_hom _ _).symm
    have hsp := spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n)
      (upWeight (s :: xs)) (upWeight ys)
    have hstep1 : (spiderUpIso hq ((s :: xs) ++ ys)).hom ≫
        (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) (s :: xs) ys)).hom ≫
        (spiderUpTensorPrependIso K q n (upWeight (s :: xs)) (upWeight ys)).hom =
        ((strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq (xs ++ ys)).hom) ≫
        (Spider.strandObj K q n (strandUpWeight s) .up ◁
          ((eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs ys)).hom ≫
            (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom)) ≫
        (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
          (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv := by
      have h1 : (spiderUpIso hq ((s :: xs) ++ ys)).hom =
          (strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq (xs ++ ys)).hom := by
        rw [hc1, MonoidalCategory.tensorIso_hom]
      have h2 : (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) (s :: xs) ys)).hom ≫
          (spiderUpTensorPrependIso K q n (upWeight (s :: xs)) (upWeight ys)).hom =
          (Spider.strandObj K q n (strandUpWeight s) .up ◁
            ((eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs ys)).hom ≫
              (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom)) ≫
          (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
            (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv := by
        have hsp' : (spiderUpTensorPrependIso K q n (upWeight (s :: xs)) (upWeight ys)).hom =
            Spider.strandObj K q n (strandUpWeight s) .up ◁
              (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom ≫
            (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
              (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv :=
          hsp
        have hgen : ∀ {A B C D E : Spider K q n} (f : A ⟶ B) (g : B ⟶ C) (h : E ⊗ C ⟶ D),
            (E ◁ f) ≫ (E ◁ g) ≫ h = (E ◁ (f ≫ g)) ≫ h := by
          intro A B C D E f g h
          exact (MonoidalCategory.whiskerLeft_comp_assoc E f g h).symm
        exact (congrArg (· ≫ _) hEq).trans ((congrArg (_ ≫ ·) hsp').trans (hgen _ _ _))
      exact (congrArg (· ≫ _) h1).trans (congrArg (_ ≫ ·) h2)
    have hstep2 : ((strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq (xs ++ ys)).hom) ≫
        (Spider.strandObj K q n (strandUpWeight s) .up ◁
          ((eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs ys)).hom ≫
            (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom)) ≫
        (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
          (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv =
        ((strandToUpIso hq s).hom ⊗ₘ ((spiderUpIso hq xs).hom ⊗ₘ (spiderUpIso hq ys).hom)) ≫
        (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
          (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv := by
      rw [← Category.assoc, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, ih]
      rfl
    have hstep3 : ((strandToUpIso hq s).hom ⊗ₘ
          ((spiderUpIso hq xs).hom ⊗ₘ (spiderUpIso hq ys).hom)) ≫
        (α_ (Spider.strandObj K q n (strandUpWeight s) .up)
          (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv =
        (spiderUpIso hq (s :: xs)).hom ⊗ₘ (spiderUpIso hq ys).hom := by
      have ha := associator_inv_naturality (strandToUpIso hq s).hom
        (spiderUpIso hq xs).hom (spiderUpIso hq ys).hom
      have hb : (α_ ((toSpider K q n).obj (FreeSpider.ofList K n [s]))
            ((toSpider K q n).obj (FreeSpider.ofList K n xs))
            ((toSpider K q n).obj (FreeSpider.ofList K n ys))).inv ≫
          (((strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq xs).hom) ⊗ₘ (spiderUpIso hq ys).hom) =
          (((strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq xs).hom) ⊗ₘ (spiderUpIso hq ys).hom) := by
        have hgen : ∀ {X Y : Spider K q n} (a : X ⟶ X) (f : X ⟶ Y),
            a = 𝟙 X → a ≫ f = f := fun a f h ↦ by rw [h, Category.id_comp]
        exact hgen (X := (toSpider K q n).obj (FreeSpider.ofList K n (s :: (xs ++ ys))))
          _ _ (spider_associator_inv_cons s xs ys)
      have hc : (((strandToUpIso hq s).hom ⊗ₘ (spiderUpIso hq xs).hom) ⊗ₘ
            (spiderUpIso hq ys).hom) =
          (spiderUpIso hq (s :: xs)).hom ⊗ₘ (spiderUpIso hq ys).hom := by
        rw [hc2, MonoidalCategory.tensorIso_hom]; rfl
      exact ha.trans (hb.trans hc)
    exact hstep1.trans (hstep2.trans hstep3)

/-- Helper: `f` conjugated by a `Fin` length/value equality `spiderUpTensorCast` preserves
`IsLadderable`. -/
theorem isLadderable_of_cast {n m₁ m₁' m₂ m₂' : ℕ}
    {k : Fin m₁ → ℕ} {k' : Fin m₁' → ℕ} {l : Fin m₂ → ℕ} {l' : Fin m₂' → ℕ}
    (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂')
    (hk_eq : ∀ i : Fin m₁, k i = k' ⟨i.1, hm₁ ▸ i.2⟩)
    (hl_eq : ∀ i : Fin m₂, l i = l' ⟨i.1, hm₂ ▸ i.2⟩)
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n k' l'
      ((eqToIso (spiderUpTensorCast hm₁ k k' hk_eq)).inv ≫ f ≫
        (eqToIso (spiderUpTensorCast hm₂ l l' hl_eq)).hom) := by
  subst hm₁ hm₂
  have hk'' : k = k' := funext hk_eq
  have hl'' : l = l' := funext hl_eq
  subst hk'' hl''
  simpa using hf

/-- Single-rung helper: `Spider.merge0n k l` (into `Fin 2 → ℕ` to `Fin 1 → ℕ` when `k + l < n`,
or `Fin 2 → ℕ` to `Fin 0 → ℕ` when `k + l = n`) is ladderable! -/
theorem isLadderable_merge_two {n : ℕ} (k l : ℕ) (hkl : k + l ≤ n) :
    let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
    let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
    IsLadderable K q n u v
      ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l hkl ▷ 𝟙_ (Spider K q n))) := by
  intro u v
  let w : Fin 2 → ℕ := finCons (k + l) (finCons 0 Fin.elim0)
  have hu : IsNBounded n (natToGlWeight u) := isNBounded_natToGlWeight fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => dsimp only [u, finCons]; omega
    | succ i' => cases i' with | zero => dsimp only [u, finCons]; omega | succ _ => omega
  have hw : IsNBounded n (natToGlWeight w) := isNBounded_natToGlWeight fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => dsimp only [w, finCons]; omega
    | succ i' =>
      cases i' with
      | zero => dsimp only [w, finCons]; exact Nat.zero_le n
      | succ _ => omega
  have hF : natToGlWeight u + l • simpleRoot (⟨0, by omega⟩ : Fin (2 - 1)) =
      natToGlWeight w := by
    ext ⟨j, hj⟩; rw [add_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [u, w, natToGlWeight]
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [u, w, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ _ => omega
  have hklF : natWeightAddR u ⟨0, by omega⟩ l = w := by
    ext ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ j' => cases j' with
      | zero => change l - l = 0; omega
      | succ _ => omega
  let E_rung : LadderCat.ofWeight (natToGlWeight u) hu ⟶
      (LadderCat.ofWeight (natToGlWeight w) hw : LadderCat K 2 n) :=
    LadderCat.rungF ⟨0, by omega⟩ l (natToGlWeight u) hu (isNBounded_of_eq hF hw) ≫
      eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hw) hw)
  have hSW := (isLadderIso_swapZero_head (K := K) (q := q) (n := n)
    (k + l) hkl Fin.elim0 (fun i ↦ Fin.elim0 i)).symm
  rcases hSW with ⟨hmS, hwS, hvS, ES, _, hES, _⟩
  refine Or.inr ⟨0, 0, 1, 0, rfl, ?_, fun _ ↦ ⟨rfl, rfl⟩, hu, hvS, E_rung ≫ ES, ?_⟩
  · simp [u, v, finCons]
  · have hmap1 : (ladderToSpider K q 2 n).map E_rung =
        spiderTensorLadderF K q n u ⟨0, by omega⟩ l ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom := by
      have h1 := (ladderToSpider K q 2 n).map_comp
        (LadderCat.rungF ⟨0, by omega⟩ l (natToGlWeight u) hu (isNBounded_of_eq hF hw))
        (eqToHom (ladder_ofWeight_eq hF (isNBounded_of_eq hF hw) hw))
      have h2 := h1.trans (congrArg (fun f ↦ f ≫ _) (ladderToSpider_map_rungF _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q 2 n) _))
      exact h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
    have hmap2 : (ladderToSpider K q 2 n).map ES =
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).inv :=
      (Category.comp_id _).symm.trans hES
    have hpad0 : (padIso K q n 0 0 u).inv = 𝟙 _ := Category.id_comp _
    have hpad1 : (padIso K q n 1 0 v).hom = (elimZeroIso K q n v).hom :=
      (Category.comp_id _).trans (Category.comp_id _)
    have hcast0 : (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) rfl
        (fun i : Fin 2 ↦ pad0n n 1 0 v i) (pad0n n 1 0 v) (fun _ ↦ rfl))).hom = 𝟙 _ := rfl
    have hcomp_map : (ladderToSpider K q 2 n).map (E_rung ≫ ES) =
        (ladderToSpider K q 2 n).map E_rung ≫ (ladderToSpider K q 2 n).map ES :=
      (ladderToSpider K q 2 n).map_comp E_rung ES
    have hcalc : (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l hkl ▷ 𝟙_ (Spider K q n)) =
        (spiderTensorLadderF K q n u ⟨0, by omega⟩ l ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom) ≫
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).inv ≫
        (elimZeroIso K q n v).hom := by
      have hstep : spiderTensorLadderF K q n u ⟨0, by omega⟩ l =
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.ladderF K q n k l l ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n (l - l) .up)
          (𝟙_ (Spider K q n))).hom := rfl
      have hcast_w : ((Spider.strandObj K q n (k + l) .up ◁
            (eqToIso (by rw [Nat.sub_self]; exact (Spider.strandObj_zero (K := K) (q := q)
              (n := n)).symm : 𝟙_ (Spider K q n) = Spider.strandObj K q n (l - l) .up)).hom) ▷
            𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n (l - l) .up)
            (𝟙_ (Spider K q n))).hom ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom =
          ((Spider.strandObj K q n (k + l) .up ◁
            (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom) ▷
            𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).hom := by
        have hgen : ∀ (a : ℕ) (ha : a = 0)
            (hf : spiderUpTensor K q n (finCons (k + l) (finCons a Fin.elim0)) =
              spiderUpTensor K q n (finCons (k + l) (finCons 0 Fin.elim0))),
            ((Spider.strandObj K q n (k + l) .up ◁
                (eqToIso (by rw [ha]; exact (Spider.strandObj_zero (K := K) (q := q)
                  (n := n)).symm : 𝟙_ (Spider K q n) = Spider.strandObj K q n a .up)).hom) ▷
                𝟙_ (Spider K q n)) ≫
              (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n a .up)
                (𝟙_ (Spider K q n))).hom ≫ (eqToIso hf).hom =
            ((Spider.strandObj K q n (k + l) .up ◁
                (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom) ▷
                𝟙_ (Spider K q n)) ≫
              (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
                (𝟙_ (Spider K q n))).hom := by
          intro a ha hf; subst ha
          simp only [eqToIso_refl, Iso.refl_hom]
          exact congrArg (_ ≫ ·) (Category.comp_id _)
        exact hgen (l - l) (Nat.sub_self l) (congrArg (spiderUpTensor K q n) hklF)
      have htail :
          ((ρ_ (Spider.strandObj K q n (k + l) .up)).inv ▷ 𝟙_ (Spider K q n)) ≫
          ((Spider.strandObj K q n (k + l) .up ◁
            (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom) ▷
            𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).hom ≫
          ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).symm ≪≫
            (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
            α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).inv ≫
          (elimZeroIso K q n v).hom =
          𝟙 (Spider.strandObj K q n (k + l) .up ⊗ 𝟙_ (Spider K q n)) := by
        have hgen : ∀ {C : Type} [Category.{u} C] [MonoidalCategory C] {Z X : C} (hZ : Z = 𝟙_ C),
            ((ρ_ X).inv ▷ 𝟙_ C) ≫
            ((X ◁ (eqToIso hZ.symm).hom) ▷ 𝟙_ C) ≫
            (α_ X Z (𝟙_ C)).hom ≫
            ((α_ X Z (𝟙_ C)).inv ≫
              (((𝟙 X ⊗ₘ (eqToIso hZ).hom) ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫
                ((eqToIso hZ).inv ⊗ₘ 𝟙 X)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
              (α_ Z X (𝟙_ C)).hom) ≫
            (((eqToIso hZ).hom ⊗ₘ 𝟙 (X ⊗ 𝟙_ C)) ≫ (λ_ (X ⊗ 𝟙_ C)).hom) =
            𝟙 (X ⊗ 𝟙_ C) := by
          intro C _ _ Z X hZ; subst hZ
          simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
            Category.id_comp, Category.comp_id]
          monoidal
        have h1 := hgen (X := Spider.strandObj K q n (k + l) .up)
          (Spider.strandObj_zero (K := K) (q := q) (n := n))
        have h2 : ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).symm ≪≫
            (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
            α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).inv =
            (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).inv ≫
            (((𝟙 (Spider.strandObj K q n (k + l) .up) ⊗ₘ
                (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ≫
              (ρ_ (Spider.strandObj K q n (k + l) .up)).hom ≫
              (λ_ (Spider.strandObj K q n (k + l) .up)).inv ≫
              ((eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).inv ⊗ₘ
                𝟙 (Spider.strandObj K q n (k + l) .up))) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
            (α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).hom := by
          simp only [Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv, Iso.refl_inv,
            swapZeroRightIso, Category.assoc]
        have h3 : (elimZeroIso K q n v).hom =
            ((eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom ⊗ₘ
              𝟙 (Spider.strandObj K q n (k + l) .up ⊗ 𝟙_ (Spider K q n))) ≫
            (λ_ (Spider.strandObj K q n (k + l) .up ⊗ 𝟙_ (Spider K q n))).hom := rfl
        rw [h2, h3]
        exact h1
      rw [hstep, Spider.ladderF_eq_merge0n k l hkl]
      simp only [MonoidalCategory.comp_whiskerRight]
      have hgen_assoc : ∀ {A B C D E F G H I : Spider K q n}
          (g1 : A ⟶ B) (g2 : B ⟶ C) (f1 : C ⟶ D) (f2 : D ⟶ E) (f3 : E ⟶ F)
          (f4 : F ⟶ G) (f2' : D ⟶ H) (f3' : H ⟶ G) (f5 : G ⟶ I) (f6 : I ⟶ C),
          f2 ≫ f3 ≫ f4 = f2' ≫ f3' → f1 ≫ f2' ≫ f3' ≫ f5 ≫ f6 = 𝟙 C →
          g1 ≫ g2 = ((g1 ≫ (g2 ≫ f1 ≫ f2) ≫ f3) ≫ f4) ≫ f5 ≫ f6 := by
        intro _ _ _ _ _ _ _ _ _ g1 g2 f1 f2 f3 f4 f2' f3' f5 f6 hcw ht
        have h1 : ((g1 ≫ (g2 ≫ f1 ≫ f2) ≫ f3) ≫ f4) ≫ f5 ≫ f6 =
            g1 ≫ g2 ≫ f1 ≫ (f2 ≫ f3 ≫ f4) ≫ f5 ≫ f6 := by
          simp only [Category.assoc]
        rw [h1, hcw]
        have h2 : g1 ≫ g2 ≫ f1 ≫ (f2' ≫ f3') ≫ f5 ≫ f6 =
            (g1 ≫ g2) ≫ (f1 ≫ f2' ≫ f3' ≫ f5 ≫ f6) := by
          simp only [Category.assoc]
        rw [h2, ht, Category.comp_id]
      exact hgen_assoc
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv
        (Spider.merge0n K q n k l hkl ▷ 𝟙_ (Spider K q n))
        ((ρ_ (Spider.strandObj K q n (k + l) .up)).inv ▷ 𝟙_ (Spider K q n))
        ((Spider.strandObj K q n (k + l) .up ◁ (eqToIso (by
          rw [Nat.sub_self]
          exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom) ▷
          𝟙_ (Spider K q n))
        (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n (l - l) .up)
          (𝟙_ (Spider K q n))).hom
        (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom
        ((Spider.strandObj K q n (k + l) .up ◁
          (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm).hom) ▷
          𝟙_ (Spider K q n))
        (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
          (𝟙_ (Spider K q n))).hom
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).inv
        (elimZeroIso K q n v).hom
        hcast_w htail
    have hgen_m : ∀ {A B C D : Spider K q n}
        (p0 : A ⟶ A) (M1 : A ⟶ B) (M2 : B ⟶ C) (c0 : C ⟶ C) (p1 : C ⟶ D) (lhs : A ⟶ D),
        p0 = 𝟙 A → c0 = 𝟙 C → lhs = M1 ≫ M2 ≫ p1 →
        lhs = p0 ≫ (M1 ≫ M2) ≫ c0 ≫ p1 := fun p0 M1 M2 c0 p1 lhs hp hc hl ↦ by
      rw [hp, hc, hl, Category.id_comp, Category.id_comp, Category.assoc]
    have hlhs : (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l hkl ▷ 𝟙_ (Spider K q n)) =
        (ladderToSpider K q 2 n).map E_rung ≫
        (ladderToSpider K q 2 n).map ES ≫ (padIso K q n 1 0 v).hom := by
      have h1 : (ladderToSpider K q 2 n).map E_rung ≫
          (ladderToSpider K q 2 n).map ES ≫ (padIso K q n 1 0 v).hom =
          (spiderTensorLadderF K q n u ⟨0, by omega⟩ l ≫
            (eqToIso (congrArg (spiderUpTensor K q n) hklF)).hom) ≫
          ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).symm ≪≫
            (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
            α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).inv ≫
          (elimZeroIso K q n v).hom :=
        (congrArg (· ≫ _) hmap1).trans
          (congrArg (_ ≫ ·) ((congrArg (· ≫ _) hmap2).trans (congrArg (_ ≫ ·) hpad1)))
      exact hcalc.trans h1.symm
    exact (hgen_m (A := spiderUpTensor K q n u) (B := spiderUpTensor K q n w)
      (C := spiderUpTensor K q n (pad0n n 1 0 v)) (D := spiderUpTensor K q n v)
      _ _ _ _ _ _ hpad0 hcast0 hlhs).trans (congrArg (fun x ↦
      (padIso K q n 0 0 u).inv ≫ x ≫
      (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) rfl
        (fun i : Fin 2 ↦ pad0n n 1 0 v i) (pad0n n 1 0 v) (fun _ ↦ rfl))).hom ≫
      (padIso K q n 1 0 v).hom) hcomp_map.symm)

/-- Single-rung helper: `Spider.split0n k l` (from `Fin 1 → ℕ` to `Fin 2 → ℕ`) is ladderable! -/
theorem isLadderable_split_two {n : ℕ} (k l : ℕ) (hkl : k + l ≤ n) :
    let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
    let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
    IsLadderable K q n v u
      ((Spider.split0n K q n k l hkl ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom) := by
  intro v u
  let w : Fin 2 → ℕ := finCons (k + l) (finCons 0 Fin.elim0)
  have hu : IsNBounded n (natToGlWeight u) := isNBounded_natToGlWeight fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => dsimp only [u, finCons]; omega
    | succ i' => cases i' with | zero => dsimp only [u, finCons]; omega | succ _ => omega
  have hw : IsNBounded n (natToGlWeight w) := isNBounded_natToGlWeight fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => dsimp only [w, finCons]; omega
    | succ i' =>
      cases i' with
      | zero => dsimp only [w, finCons]; exact Nat.zero_le n
      | succ _ => omega
  have hE : natToGlWeight w - l • simpleRoot (⟨0, by omega⟩ : Fin (2 - 1)) =
      natToGlWeight u := by
    ext ⟨j, hj⟩; rw [sub_nsmul_simpleRoot_apply]
    cases j with
    | zero => simp [u, w, natToGlWeight]
    | succ j' => cases j' with
      | zero =>
        simp only [Fin.mk.injEq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        dsimp only [u, w, natToGlWeight, finCons]; simp only [Int.ofNat_eq_natCast]; omega
      | succ _ => omega
  have hklE : natWeightSubR w ⟨0, by omega⟩ l = u := by
    ext ⟨j, hj⟩
    cases j with
    | zero => change (k + l) - l = k; omega
    | succ j' => cases j' with
      | zero => change 0 + l = l; omega
      | succ _ => omega
  let E_rung : LadderCat.ofWeight (natToGlWeight w) hw ⟶
      (LadderCat.ofWeight (natToGlWeight u) hu : LadderCat K 2 n) :=
    LadderCat.rungE ⟨0, by omega⟩ l (natToGlWeight w) hw (isNBounded_of_eq hE hu) ≫
      eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hu) hu)
  have hSW := isLadderIso_swapZero_head (K := K) (q := q) (n := n)
    (k + l) hkl Fin.elim0 (fun i ↦ Fin.elim0 i)
  rcases hSW with ⟨hmS, hvS, hwS, ES, _, hES, _⟩
  refine Or.inr ⟨1, 0, 0, 0, rfl, ?_, fun _ ↦ ⟨rfl, rfl⟩, hvS, hu, ES ≫ E_rung, ?_⟩
  · simp [u, v, finCons]
  · have hmap2 : (ladderToSpider K q 2 n).map E_rung =
        spiderTensorLadderE K q n w ⟨0, by omega⟩ l ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom := by
      have h1 := (ladderToSpider K q 2 n).map_comp
        (LadderCat.rungE ⟨0, by omega⟩ l (natToGlWeight w) hw (isNBounded_of_eq hE hu))
        (eqToHom (ladder_ofWeight_eq hE (isNBounded_of_eq hE hu) hu))
      have h2 := h1.trans (congrArg (fun f ↦ f ≫ _) (ladderToSpider_map_rungE _ _ _ _ _))
      have h3 := h2.trans (congrArg (_ ≫ ·) (functor_map_eqToHom (ladderToSpider K q 2 n) _))
      exact h3.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToIso_hom_comp _ _)))
    have hmap1 : (ladderToSpider K q 2 n).map ES =
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).hom :=
      (Category.comp_id _).symm.trans hES
    have hpad1 : (padIso K q n 1 0 v).inv = (elimZeroIso K q n v).inv :=
      (Category.id_comp _).trans (Category.id_comp _)
    have hpad0 : (padIso K q n 0 0 u).hom = 𝟙 _ := Category.id_comp _
    have hcast0 : (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) rfl
        (fun i : Fin 2 ↦ pad0n n 0 0 u i) (pad0n n 0 0 u) (fun _ ↦ rfl))).hom = 𝟙 _ := rfl
    have hcomp_map : (ladderToSpider K q 2 n).map (ES ≫ E_rung) =
        (ladderToSpider K q 2 n).map ES ≫ (ladderToSpider K q 2 n).map E_rung :=
      (ladderToSpider K q 2 n).map_comp ES E_rung
    have hcalc : (Spider.split0n K q n k l hkl ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom =
        (elimZeroIso K q n v).inv ≫
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).hom ≫
        spiderTensorLadderE K q n w ⟨0, by omega⟩ l ≫
        (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom := by
      have hstep : spiderTensorLadderE K q n w ⟨0, by omega⟩ l =
        (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.ladderE K q n (k + l) 0 l ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n ((k + l) - l) .up) (Spider.strandObj K q n (0 + l) .up)
          (𝟙_ (Spider K q n))).hom := rfl
      have hhead :
          (elimZeroIso K q n v).inv ≫
          ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).symm ≪≫
            (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
            α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).hom ≫
          (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).inv ≫
          ((Spider.strandObj K q n (k + l) .up ◁
            (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ▷
            𝟙_ (Spider K q n)) ≫
          ((ρ_ (Spider.strandObj K q n (k + l) .up)).hom ▷ 𝟙_ (Spider K q n)) =
          𝟙 (Spider.strandObj K q n (k + l) .up ⊗ 𝟙_ (Spider K q n)) := by
        have hgen : ∀ {C : Type} [Category.{u} C] [MonoidalCategory C] {Z X : C} (hZ : Z = 𝟙_ C),
            ((λ_ (X ⊗ 𝟙_ C)).inv ≫ ((eqToIso hZ).inv ⊗ₘ 𝟙 (X ⊗ 𝟙_ C))) ≫
            ((α_ Z X (𝟙_ C)).inv ≫
              ((((eqToIso hZ).hom ⊗ₘ 𝟙 X) ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫
                (𝟙 X ⊗ₘ (eqToIso hZ).inv)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
              (α_ X Z (𝟙_ C)).hom) ≫
            (α_ X Z (𝟙_ C)).inv ≫
            ((X ◁ (eqToIso hZ).hom) ▷ 𝟙_ C) ≫
            ((ρ_ X).hom ▷ 𝟙_ C) =
            𝟙 (X ⊗ 𝟙_ C) := by
          intro C _ _ Z X hZ; subst hZ
          simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
            Category.id_comp, Category.comp_id]
          monoidal
        exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
      have htail :
          (((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
            (eqToIso (by rw [Nat.zero_add])).hom) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n ((k + l) - l) .up) (Spider.strandObj K q n (0 + l) .up)
            (𝟙_ (Spider K q n))).hom ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom =
          (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
            (𝟙_ (Spider K q n))).hom := by
        have hgen : ∀ {a b : ℕ} (ha : a = k) (hb : b = l)
            (hf : spiderUpTensor K q n (finCons a (finCons b Fin.elim0)) =
              spiderUpTensor K q n (finCons k (finCons l Fin.elim0))),
            (((eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) ha.symm)).hom ⊗ₘ
              (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hb.symm)).hom) ▷
              𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n a .up) (Spider.strandObj K q n b .up)
              (𝟙_ (Spider K q n))).hom ≫ (eqToIso hf).hom =
            (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
              (𝟙_ (Spider K q n))).hom := by
          intro a b ha hb hf; subst ha hb
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
          exact Category.comp_id _
        exact hgen (Nat.add_sub_cancel k l) (Nat.zero_add l) (congrArg (spiderUpTensor K q n) hklE)
      rw [hstep, Spider.ladderE_eq_split0n k l hkl]
      simp only [MonoidalCategory.comp_whiskerRight]
      have hgen_assoc : ∀ {A B C D E F G H I : Spider K q n}
          (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : C ⟶ D) (f4 : D ⟶ E) (f5 : E ⟶ A)
          (g : A ⟶ F) (h1 : F ⟶ G) (h2 : G ⟶ H) (h3 : H ⟶ I) (r : F ⟶ I),
          f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = 𝟙 A → h1 ≫ h2 ≫ h3 = r →
          g ≫ r = f1 ≫ f2 ≫ (f3 ≫ (f4 ≫ f5 ≫ g ≫ h1) ≫ h2) ≫ h3 := by
        intro _ _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 g h1 h2 h3 r hf hr
        have h : f1 ≫ f2 ≫ (f3 ≫ (f4 ≫ f5 ≫ g ≫ h1) ≫ h2) ≫ h3 =
            (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5) ≫ g ≫ (h1 ≫ h2 ≫ h3) := by
          simp only [Category.assoc]
        rw [h, hf, hr, Category.id_comp]
      exact hgen_assoc (elimZeroIso K q n v).inv
        ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
            (𝟙_ (Spider K q n))).symm ≪≫
          (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
          α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
            (𝟙_ (Spider K q n))).hom
        (α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
          (𝟙_ (Spider K q n))).inv
        ((Spider.strandObj K q n (k + l) .up ◁
          (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ▷
          𝟙_ (Spider K q n))
        ((ρ_ (Spider.strandObj K q n (k + l) .up)).hom ▷ 𝟙_ (Spider K q n))
        (Spider.split0n K q n k l hkl ▷ 𝟙_ (Spider K q n))
        (((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
          (eqToIso (by rw [Nat.zero_add])).hom) ▷ 𝟙_ (Spider K q n))
        (α_ (Spider.strandObj K q n ((k + l) - l) .up) (Spider.strandObj K q n (0 + l) .up)
          (𝟙_ (Spider K q n))).hom
        (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom
        hhead htail
    have hgen_s : ∀ {A B C D : Spider K q n}
        (p1 : A ⟶ B) (M1 : B ⟶ C) (M2 : C ⟶ D) (c0 : D ⟶ D) (p0 : D ⟶ D) (lhs : A ⟶ D),
        lhs = p1 ≫ M1 ≫ M2 → c0 = 𝟙 D → p0 = 𝟙 D →
        lhs = p1 ≫ (M1 ≫ M2) ≫ c0 ≫ p0 := fun p1 M1 M2 c0 p0 lhs hl hc hp ↦ by
      rw [hl, hc, hp, Category.id_comp, Category.comp_id]
    have hlhs : (Spider.split0n K q n k l hkl ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom =
        (padIso K q n 1 0 v).inv ≫
        (ladderToSpider K q 2 n).map ES ≫ (ladderToSpider K q 2 n).map E_rung := by
      have h1 : (padIso K q n 1 0 v).inv ≫ (ladderToSpider K q 2 n).map ES ≫
          (ladderToSpider K q 2 n).map E_rung =
          (elimZeroIso K q n v).inv ≫
          ((α_ (Spider.strandObj K q n 0 .up) (Spider.strandObj K q n (k + l) .up)
              (𝟙_ (Spider K q n))).symm ≪≫
            (swapZeroRightIso (K := K) (q := q) (n := n) (k + l) ⊗ᵢ Iso.refl _) ≪≫
            α_ (Spider.strandObj K q n (k + l) .up) (Spider.strandObj K q n 0 .up)
              (𝟙_ (Spider K q n))).hom ≫
          spiderTensorLadderE K q n w ⟨0, by omega⟩ l ≫
          (eqToIso (congrArg (spiderUpTensor K q n) hklE)).hom :=
        (congrArg (· ≫ _) hpad1).trans
          (congrArg (_ ≫ ·) ((congrArg (· ≫ _) hmap1).trans (congrArg (_ ≫ ·) hmap2)))
      exact hcalc.trans h1.symm
    exact (hgen_s (A := spiderUpTensor K q n v) (B := spiderUpTensor K q n (pad0n n 1 0 v))
      (C := spiderUpTensor K q n w) (D := spiderUpTensor K q n u)
      _ _ _ _ _ _ hlhs hcast0 hpad0).trans (congrArg (fun x ↦
      (padIso K q n 1 0 v).inv ≫ x ≫
      (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) rfl
        (fun i : Fin 2 ↦ pad0n n 0 0 u i) (pad0n n 0 0 u) (fun _ ↦ rfl))).hom ≫
      (padIso K q n 0 0 u).hom) hcomp_map.symm)

theorem toSpider_map_eqToIso {n : ℕ} {A A' : FreeSpider K n} (hA : A = A') :
    (toSpider K q n).map (eqToIso hA).hom =
      (eqToIso (congrArg (toSpider K q n).obj hA)).hom := by
  subst hA; simp

theorem toSpider_map_tensor_eqToIso {n : ℕ} {A A' B B' : FreeSpider K n}
    (hA : A = A') (hB : B = B') :
    (toSpider K q n).map ((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) =
      (eqToIso (congrArg (toSpider K q n).obj hA)).hom ⊗ₘ
        (eqToIso (congrArg (toSpider K q n).obj hB)).hom := by
  subst hA hB
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem spider_whiskerRight_unit {n : ℕ} {xs ys : List (Strand n)}
    (hxs : xs ++ [] = xs := by rfl) (hys : ys ++ [] = ys := by rfl)
    (f : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)) :
    (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l)) hxs.symm)).hom ≫
      (f ▷ 𝟙_ (Spider K q n)) ≫
      (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l)) hys)).hom =
      f := by
  obtain ⟨f₁, rfl⟩ := (toSpider K q n).map_surjective f
  obtain ⟨f₂, rfl⟩ := (toFreeSpider K n).map_surjective f₁
  induction f₂ using Quotient.inductionOn with
  | h e =>
    have hc : (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l))
        hxs.symm)).hom ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.tensor e (.id [])))) ≫
        (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l)) hys)).hom =
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom ((WebExpr.tensor e (.id [])).cast hxs hys))) := by
      have hgen : ∀ {xs' ys' : List (Strand n)} (hx : xs' = xs) (hy : ys' = ys)
          (e' : WebExpr K n xs' ys'),
          (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l))
            hx.symm)).hom ≫
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e')) ≫
          (eqToIso (congrArg (fun l ↦ (toSpider K q n).obj (FreeSpider.ofList K n l)) hy)).hom =
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (e'.cast hx hy))) := by
        intro _ _ hx hy e'; subst hx hy
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
        exact Category.comp_id _
      exact hgen hxs hys (.tensor e (.id []))
    exact hc.trans (congrArg (fun x ↦ (toSpider K q n).map ((toFreeSpider K n).map x))
      (StrictSpider.mkHom_eq (RigidWebRel.tensor_unit_right e)))

theorem spider_whiskerRight_unit_11 {n : ℕ} {s t : Strand n}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n [s]) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n [t])) :
    f ▷ 𝟙_ (Spider K q n) = f := by
  have h := spider_whiskerRight_unit (K := K) (q := q) (xs := [s]) (ys := [t]) rfl rfl f
  exact (Category.comp_id _).symm.trans ((Category.id_comp _).symm.trans h)

theorem spider_whiskerRight_unit_20 {n : ℕ} {s₁ s₂ : Strand n}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n [s₁, s₂]) ⟶ 𝟙_ (Spider K q n)) :
    f ▷ 𝟙_ (Spider K q n) = f := by
  have h := spider_whiskerRight_unit (K := K) (q := q) (xs := [s₁, s₂]) (ys := []) rfl rfl f
  exact (Category.comp_id _).symm.trans ((Category.id_comp _).symm.trans h)

theorem spider_whiskerRight_unit_02 {n : ℕ} {t₁ t₂ : Strand n}
    (f : 𝟙_ (Spider K q n) ⟶ (toSpider K q n).obj (FreeSpider.ofList K n [t₁, t₂])) :
    f ▷ 𝟙_ (Spider K q n) = f := by
  have h := spider_whiskerRight_unit (K := K) (q := q) (xs := []) (ys := [t₁, t₂]) rfl rfl f
  exact (Category.comp_id _).symm.trans ((Category.id_comp _).symm.trans h)

theorem isLadderable_elimTop_zero {n m : ℕ} (hm : m = n) (hn : 0 < n) :
    IsLadderable K q n (finCons m Fin.elim0) Fin.elim0
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) hm)).hom ≫
        (elimTopIso K q n Fin.elim0).hom) := by
  subst hm
  have hv : ∀ i : Fin 1, finCons m Fin.elim0 i ≤ m := fun ⟨i, hi⟩ ↦ by
    cases i with | zero => exact le_rfl | succ _ => omega
  have h1 : ∀ i : Fin 1, pad0n m 0 1 Fin.elim0 i ≤ m := fun ⟨i, hi⟩ ↦ by
    cases i with | zero => exact le_rfl | succ _ => omega
  refine Or.inr ⟨0, 0, 0, 1, rfl, by simp [finCons], fun hn0 ↦ by omega,
    isNBounded_natToGlWeight hv, isNBounded_natToGlWeight h1, 𝟙 _, ?_⟩
  have hmap : (ladderToSpider K q 1 m).map
      (𝟙 (LadderCat.ofWeight (natToGlWeight (pad0n m 0 0 (finCons m Fin.elim0)))
        (isNBounded_natToGlWeight hv))) = 𝟙 (spiderUpTensor K q m (finCons m Fin.elim0)) :=
    (ladderToSpider K q 1 m).map_id _
  have hgen : ∀ (M : spiderUpTensor K q m (finCons m Fin.elim0) ⟶
      spiderUpTensor K q m (finCons m Fin.elim0)), M = 𝟙 _ →
      (eqToIso rfl).hom ≫ (elimTopIso K q m Fin.elim0).hom =
      (padIso K q m 0 0 (finCons m Fin.elim0)).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := m) rfl _ _ (fun _ ↦ rfl))).hom ≫
        (padIso K q m 0 1 Fin.elim0).hom := fun M hM ↦ by
    rw [hM]
    have hp1 : (padIso K q m 0 0 (finCons m Fin.elim0)).inv = 𝟙 _ := Category.id_comp _
    have hp2 : (padIso K q m 0 1 Fin.elim0).hom = (elimTopIso K q m Fin.elim0).hom :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [hp1, hp2]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))).symm.trans
      (Category.id_comp _)
  exact hgen _ hmap

theorem isLadderable_introTop_zero {n m : ℕ} (hm : m = n) (hn : 0 < n) :
    IsLadderable K q n Fin.elim0 (finCons m Fin.elim0)
      ((elimTopIso K q n Fin.elim0).inv ≫
        (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) hm.symm)).hom) := by
  subst hm
  have hv : ∀ i : Fin 1, finCons m Fin.elim0 i ≤ m := fun ⟨i, hi⟩ ↦ by
    cases i with | zero => exact le_rfl | succ _ => omega
  have h1 : ∀ i : Fin 1, pad0n m 0 1 Fin.elim0 i ≤ m := fun ⟨i, hi⟩ ↦ by
    cases i with | zero => exact le_rfl | succ _ => omega
  refine Or.inr ⟨0, 1, 0, 0, rfl, by simp [finCons], fun hn0 ↦ by omega,
    isNBounded_natToGlWeight h1, isNBounded_natToGlWeight hv, 𝟙 _, ?_⟩
  have hmap : (ladderToSpider K q 1 m).map
      (𝟙 (LadderCat.ofWeight (natToGlWeight (pad0n m 0 1 Fin.elim0))
        (isNBounded_natToGlWeight h1))) = 𝟙 (spiderUpTensor K q m (finCons m Fin.elim0)) :=
    (ladderToSpider K q 1 m).map_id _
  have hgen : ∀ (M : spiderUpTensor K q m (finCons m Fin.elim0) ⟶
      spiderUpTensor K q m (finCons m Fin.elim0)), M = 𝟙 _ →
      (elimTopIso K q m Fin.elim0).inv ≫ (eqToIso rfl).hom =
      (padIso K q m 0 1 Fin.elim0).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := m) rfl _ _ (fun _ ↦ rfl))).hom ≫
        (padIso K q m 0 0 (finCons m Fin.elim0)).hom := fun M hM ↦ by
    have hp1 : (padIso K q m 0 1 Fin.elim0).inv = (elimTopIso K q m Fin.elim0).inv :=
      (Category.comp_id _).trans (Category.id_comp _)
    have hp2 : (padIso K q m 0 0 (finCons m Fin.elim0)).hom =
        𝟙 (spiderUpTensor K q m (finCons m Fin.elim0)) := Category.id_comp _
    have hc0 : (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := m) rfl _ _
        (fun _ ↦ rfl))).hom = 𝟙 (spiderUpTensor K q m (finCons m Fin.elim0)) := rfl
    have hstep : ∀ {A B : Spider K q m} (f : A ⟶ B) (u1 u2 u3 u4 : B ⟶ B),
        u1 = 𝟙 B → u2 = 𝟙 B → u3 = 𝟙 B → u4 = 𝟙 B →
        f ≫ u1 = f ≫ u2 ≫ u3 ≫ u4 := fun f u1 u2 u3 u4 h1 h2 h3 h4 ↦ by
      rw [h1, h2, h3, h4, Category.id_comp, Category.id_comp, Category.comp_id]
    exact (hstep (elimTopIso K q m Fin.elim0).inv _ M _ _ rfl hM hc0 hp2).trans
      (congrArg (· ≫ _) hp1.symm)
  exact hgen _ hmap


end LadderableHelpers

end Papers.arxiv_1210_6437

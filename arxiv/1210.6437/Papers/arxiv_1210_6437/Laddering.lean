/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableGen

/-!
# The Laddering Theorem (Theorem 5.3.1)

Proves **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3):

- `isLadderable_webExpr`: structural induction on `WebExpr` combining `isLadderable_webGen` with
  the closure properties from `Ladderable` and `LadderableTensor`.
- `laddering_theorem`: every morphism in `Spider K q n`, conjugated by `spiderUpIso`, is
  ladderable.
- `laddering_theorem_psi`: functorial form showing every morphism `f : X ⟶ Y` in `Spider K q n`
  is either `0` or conjugated by isomorphisms to `(psiFunctor hq M n).map g` for some `M : ℕ` and
  some morphism `g` in `DotUqGlNBounded K q M n`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Laddering

variable {K : Type u} [Field K] {q : K}

private theorem conj_eq {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)}
    {f g : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)} (h : f = g) :
    (spiderUpIso hq xs).inv ≫ f ≫ (spiderUpIso hq ys).hom =
      (spiderUpIso hq xs).inv ≫ g ≫ (spiderUpIso hq ys).hom :=
  congrArg (fun u ↦ (spiderUpIso hq xs).inv ≫ u ≫ (spiderUpIso hq ys).hom) h

private theorem finPrepend_upWeight_apply {n : ℕ} :
    ∀ (as bs : List (Strand n)) (j : Fin (bs.length + as.length)),
      finPrepend (upWeight as) (upWeight bs) j =
        upWeight (as ++ bs) ⟨j.val, by rw [List.length_append]; omega⟩
  | [], _, _ => rfl
  | _ :: as, bs, ⟨j, hj⟩ => by
    cases j with
    | zero => rfl
    | succ j' =>
      exact finPrepend_upWeight_apply as bs ⟨j', by dsimp only [List.length_cons] at hj; omega⟩

private theorem isLadderable_webExpr_id {n : ℕ} (hq : IsGenericQuantumParameter q)
    (xs : List (Strand n)) :
    IsLadderable K q n (upWeight xs) (upWeight xs)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) ≫
        (spiderUpIso hq xs).hom) := by
  have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n xs)) := by
    -- Identify `StrictSpider.mkHom (.id xs)` definitionally with `𝟙 ⟨xs⟩`.
    change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨xs⟩ : StrictSpider K n))) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  have heq : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) ≫
      (spiderUpIso hq xs).hom = 𝟙 (spiderUpTensor K q n (upWeight xs)) :=
    (conj_eq hq h).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _))
  exact heq.symm ▸ IsLadderable.id (upWeight_le xs)

private theorem isLadderable_webExpr_comp {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys zs : List (Strand n)} (e₁ : WebExpr K n xs ys) (e₂ : WebExpr K n ys zs)
    (ih₁ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso hq ys).hom))
    (ih₂ : IsLadderable K q n (upWeight ys) (upWeight zs)
      ((spiderUpIso hq ys).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso hq zs).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight zs)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) ≫
        (spiderUpIso hq zs).hom) := by
  have hm : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    -- Identify `StrictSpider.mkHom (.comp e₁ e₂)` definitionally with `≫`.
    change (toSpider K q n).map ((toFreeSpider K n).map
      (StrictSpider.mkHom e₁ ≫ StrictSpider.mkHom e₂)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hcomp : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) ≫
      (spiderUpIso hq zs).hom =
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso hq ys).hom) ≫
      ((spiderUpIso hq ys).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso hq zs).hom) := by
    refine (conj_eq hq hm).trans ?_
    have hgen : ∀ {A B C : Spider K q n} (f : A ⟶ B) (g : B ⟶ C)
        {A' B' C' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (iC : C ≅ C'),
        iA.inv ≫ (f ≫ g) ≫ iC.hom = (iA.inv ≫ f ≫ iB.hom) ≫ (iB.inv ≫ g ≫ iC.hom) := by
      intros; simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hgen _ _ (spiderUpIso hq xs) (spiderUpIso hq ys) (spiderUpIso hq zs)
  exact hcomp.symm ▸ ih₁.comp (upWeight_le xs) (upWeight_le ys) (upWeight_le zs) ih₂

private theorem spiderUpIso_append_inv_eq {n : ℕ} (hq : IsGenericQuantumParameter q)
    (xs₁ xs₂ : List (Strand n)) :
    (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom ≫
      (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂)).hom ≫
      ((spiderUpIso hq xs₁).inv ⊗ₘ (spiderUpIso hq xs₂).inv) =
      (spiderUpIso hq (xs₁ ++ xs₂)).inv := by
  have hgen : ∀ {A B C D : Spider K q n} (i1 : A ≅ B) (i2 : B ≅ C) (i3 : C ≅ D)
      (i4 : A ≅ D), i1.hom ≫ i2.hom ≫ i3.hom = i4.hom →
      i2.hom ≫ i3.hom ≫ i4.inv = i1.inv := by
    intro _ _ _ _ i1 i2 i3 i4 h
    apply (cancel_epi i1.hom).mp
    rw [← Category.assoc, ← Category.assoc, Category.assoc i1.hom, h,
      Iso.hom_inv_id, Iso.hom_inv_id]
  exact hgen (spiderUpIso hq (xs₁ ++ xs₂))
    (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂))
    (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂))
    (spiderUpIso hq xs₁ ⊗ᵢ spiderUpIso hq xs₂)
    (spiderUpIso_append (K := K) (q := q) hq xs₁ xs₂)

private theorem spiderUpIso_append_hom_eq {n : ℕ} (hq : IsGenericQuantumParameter q)
    (ys₁ ys₂ : List (Strand n)) :
    ((spiderUpIso hq ys₁).hom ⊗ₘ (spiderUpIso hq ys₂).hom) ≫
      (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂)).inv ≫
      (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv =
      (spiderUpIso hq (ys₁ ++ ys₂)).hom := by
  have hgen : ∀ {A B C D : Spider K q n} (i1 : A ≅ B) (i2 : B ≅ C) (i3 : C ≅ D)
      (f : A ⟶ D), i1.hom ≫ i2.hom ≫ i3.hom = f →
      f ≫ i3.inv ≫ i2.inv = i1.hom := by
    intro _ _ _ _ i1 i2 i3 f h; rw [← h]; simp
  exact hgen (spiderUpIso hq (ys₁ ++ ys₂))
    (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂))
    (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂))
    ((spiderUpIso hq ys₁).hom ⊗ₘ (spiderUpIso hq ys₂).hom)
    (spiderUpIso_append (K := K) (q := q) hq ys₁ ys₂)

private theorem isLadderable_webExpr_tensor {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs₁ ys₁ xs₂ ys₂ : List (Strand n)}
    (e₁ : WebExpr K n xs₁ ys₁) (e₂ : WebExpr K n xs₂ ys₂)
    (ih₁ : IsLadderable K q n (upWeight xs₁) (upWeight ys₁)
      ((spiderUpIso hq xs₁).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso hq ys₁).hom))
    (ih₂ : IsLadderable K q n (upWeight xs₂) (upWeight ys₂)
      ((spiderUpIso hq xs₂).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso hq ys₂).hom)) :
    IsLadderable K q n (upWeight (xs₁ ++ xs₂)) (upWeight (ys₁ ++ ys₂))
      ((spiderUpIso hq (xs₁ ++ xs₂)).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.tensor e₁ e₂))) ≫
        (spiderUpIso hq (ys₁ ++ ys₂)).hom) := by
  have ht := ih₁.tensor hq (upWeight_le xs₁) (upWeight_le ys₁)
    (upWeight_le xs₂) (upWeight_le ys₂) ih₂
  have hmx : xs₂.length + xs₁.length = (xs₁ ++ xs₂).length := by
    simp [List.length_append, Nat.add_comm]
  have hmy : ys₂.length + ys₁.length = (ys₁ ++ ys₂).length := by
    simp [List.length_append, Nat.add_comm]
  have hfx := finPrepend_upWeight_apply xs₁ xs₂
  have hfy := finPrepend_upWeight_apply ys₁ ys₂
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) hmx hmy hfx hfy ht
  have hm : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.tensor e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ⊗ₘ
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    let a : (⟨xs₁⟩ : StrictSpider K n) ⟶ ⟨ys₁⟩ := StrictSpider.mkHom e₁
    let b : (⟨xs₂⟩ : StrictSpider K n) ⟶ ⟨ys₂⟩ := StrictSpider.mkHom e₂
    -- Identify `StrictSpider.mkHom (.tensor e₁ e₂)` definitionally with `a ⊗ₘ b`.
    change (toSpider K q n).map ((toFreeSpider K n).map (a ⊗ₘ b)) = _
    rw [MonoidalCategory.tensorHom_def, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, MonoidalCategory.tensorHom_def]
    rfl
  have hc1 : (eqToIso (spiderUpTensorCast hmx (finPrepend (upWeight xs₁) (upWeight xs₂))
      (upWeight (xs₁ ++ xs₂)) hfx)).inv =
      (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom :=
    (eqToIso.inv _).trans (eqToIso.hom _).symm
  have hc2 : (eqToIso (spiderUpTensorCast hmy (finPrepend (upWeight ys₁) (upWeight ys₂))
      (upWeight (ys₁ ++ ys₂)) hfy)).hom =
      (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv :=
    (eqToIso.hom _).trans (eqToIso.inv _).symm
  have hgen_ten : ∀ {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' P₁ P₂ Q₁ Q₂ : Spider K q n}
      (iA₁ : A₁ ≅ A₁') (iA₂ : A₂ ≅ A₂') (iB₁ : B₁ ≅ B₁') (iB₂ : B₂ ≅ B₂')
      (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
      (c₁ : Q₁ ⟶ P₁) (p₁ : P₁ ⟶ A₁' ⊗ A₂') (iX : A₁ ⊗ A₂ ≅ Q₁)
      (p₂ : B₁' ⊗ B₂' ⟶ P₂) (c₂ : P₂ ⟶ Q₂) (iY : B₁ ⊗ B₂ ≅ Q₂),
      c₁ ≫ p₁ ≫ (iA₁.inv ⊗ₘ iA₂.inv) = iX.inv →
      (iB₁.hom ⊗ₘ iB₂.hom) ≫ p₂ ≫ c₂ = iY.hom →
      c₁ ≫ (p₁ ≫ ((iA₁.inv ≫ f₁ ≫ iB₁.hom) ⊗ₘ (iA₂.inv ≫ f₂ ≫ iB₂.hom)) ≫ p₂) ≫ c₂ =
        iX.inv ≫ (f₁ ⊗ₘ f₂) ≫ iY.hom := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ iA₁ iA₂ iB₁ iB₂ f₁ f₂ c₁ p₁ iX p₂ c₂ iY hL hR
    rw [← hL, ← hR]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  have hcore := hgen_ten (spiderUpIso hq xs₁) (spiderUpIso hq xs₂)
    (spiderUpIso hq ys₁) (spiderUpIso hq ys₂)
    ((toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)))
    ((toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)))
    (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom
    (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂)).hom
    (spiderUpIso hq (xs₁ ++ xs₂))
    (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂)).inv
    (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv
    (spiderUpIso hq (ys₁ ++ ys₂))
    (spiderUpIso_append_inv_eq hq xs₁ xs₂) (spiderUpIso_append_hom_eq hq ys₁ ys₂)
  have hEq :
      (eqToIso (spiderUpTensorCast hmx (finPrepend (upWeight xs₁) (upWeight xs₂))
        (upWeight (xs₁ ++ xs₂)) hfx)).inv ≫
      ((spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂)).hom ≫
        (((spiderUpIso hq xs₁).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
          (spiderUpIso hq ys₁).hom) ⊗ₘ
        ((spiderUpIso hq xs₂).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
          (spiderUpIso hq ys₂).hom)) ≫
        (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂)).inv) ≫
      (eqToIso (spiderUpTensorCast hmy (finPrepend (upWeight ys₁) (upWeight ys₂))
        (upWeight (ys₁ ++ ys₂)) hfy)).hom =
      (spiderUpIso hq (xs₁ ++ xs₂)).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.tensor e₁ e₂))) ≫
        (spiderUpIso hq (ys₁ ++ ys₂)).hom := by
    rw [hc1, hc2]
    exact hcore.trans (conj_eq hq hm.symm)
  exact hEq ▸ hcast

private theorem isLadderable_webExpr_zero {n : ℕ} (hq : IsGenericQuantumParameter q)
    (xs ys : List (Strand n)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) ≫
        (spiderUpIso hq ys).hom) := by
  have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) =
      (0 : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
        (toSpider K q n).obj (FreeSpider.ofList K n ys)) := by
    -- Identify `StrictSpider.mkHom (.zero xs ys)` definitionally with `0`.
    change (toSpider K q n).map ((toFreeSpider K n).map
      (0 : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩)) = 0
    rw [Functor.map_zero, Functor.map_zero]
  have heq : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) ≫
      (spiderUpIso hq ys).hom = 0 :=
    (conj_eq hq h).trans (by simp)
  exact heq.symm ▸
    IsLadderable.zero (K := K) (q := q) (n := n) (k := upWeight xs) (l := upWeight ys)

private theorem isLadderable_webExpr_add {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)} (e₁ e₂ : WebExpr K n xs ys)
    (ih₁ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso hq ys).hom))
    (ih₂ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso hq ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) ≫
        (spiderUpIso hq ys).hom) := by
  have hadd : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) +
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₁
    let b : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₂
    -- Identify `StrictSpider.mkHom (.add e₁ e₂)` definitionally with `a + b`.
    change (toSpider K q n).map ((toFreeSpider K n).map (a + b)) = _
    rw [Functor.map_add, Functor.map_add]
  have heq : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) ≫
      (spiderUpIso hq ys).hom =
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso hq ys).hom) +
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso hq ys).hom) :=
    (conj_eq hq hadd).trans (by
      have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f g : A ⟶ B),
          iA.inv ≫ (f + g) ≫ iB.hom = (iA.inv ≫ f ≫ iB.hom) + (iA.inv ≫ g ≫ iB.hom) := by
        intros; rw [Preadditive.add_comp, Preadditive.comp_add]
      exact hgen (spiderUpIso hq xs) (spiderUpIso hq ys) _ _)
  exact heq.symm ▸ ih₁.add (upWeight_le xs) (upWeight_le ys) ih₂

private theorem isLadderable_webExpr_neg {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)} (e : WebExpr K n xs ys)
    (ih : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso hq ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) ≫
        (spiderUpIso hq ys).hom) := by
  have hneg : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) =
      -(toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
    -- Identify `StrictSpider.mkHom (.neg e)` definitionally with `-a`.
    change (toSpider K q n).map ((toFreeSpider K n).map (-a)) = _
    rw [Functor.map_neg, Functor.map_neg]
  have heq : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) ≫
      (spiderUpIso hq ys).hom =
      -((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso hq ys).hom) :=
    (conj_eq hq hneg).trans (by
      have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f : A ⟶ B),
          iA.inv ≫ (-f) ≫ iB.hom = -(iA.inv ≫ f ≫ iB.hom) := by
        intros; rw [Preadditive.neg_comp, Preadditive.comp_neg]
      exact hgen (spiderUpIso hq xs) (spiderUpIso hq ys) _)
  exact heq.symm ▸ ih.neg

private theorem isLadderable_webExpr_smul {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)} (c : K) (e : WebExpr K n xs ys)
    (ih : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso hq ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) ≫
        (spiderUpIso hq ys).hom) := by
  have hsmul : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) =
      c • (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
    -- Identify `StrictSpider.mkHom (.smul c e)` definitionally with `c • a`.
    change (toSpider K q n).map ((toFreeSpider K n).map (c • a)) = _
    rw [Functor.map_smul, Functor.map_smul]
  have heq : (spiderUpIso hq xs).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) ≫
      (spiderUpIso hq ys).hom =
      c • ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso hq ys).hom) :=
    (conj_eq hq hsmul).trans (by
      have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f : A ⟶ B),
          iA.inv ≫ (c • f) ≫ iB.hom = c • (iA.inv ≫ f ≫ iB.hom) := by
        intros; rw [Linear.smul_comp, Linear.comp_smul]
      exact hgen (spiderUpIso hq xs) (spiderUpIso hq ys) _)
  exact heq.symm ▸ ih.smul c

/-! ### 4. Structural induction on `WebExpr` and Theorem 5.3.1 (`thm:laddering`) -/

/-- Every formal web expression `e : WebExpr K n xs ys`, evaluated in `Spider K q n` and conjugated
by `spiderUpIso`, is ladderable. -/
theorem isLadderable_webExpr {n : ℕ} (hq : IsGenericQuantumParameter q) :
    ∀ {xs ys : List (Strand n)} (e : WebExpr K n xs ys),
      IsLadderable K q n (upWeight xs) (upWeight ys)
        ((spiderUpIso hq xs).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
          (spiderUpIso hq ys).hom)
  | _, _, .gen g => isLadderable_webGen hq g
  | xs, _, .id _ => isLadderable_webExpr_id hq xs
  | _, _, .comp e₁ e₂ =>
    isLadderable_webExpr_comp hq e₁ e₂ (isLadderable_webExpr hq e₁) (isLadderable_webExpr hq e₂)
  | _, _, .tensor e₁ e₂ =>
    isLadderable_webExpr_tensor hq e₁ e₂ (isLadderable_webExpr hq e₁) (isLadderable_webExpr hq e₂)
  | xs, ys, .zero _ _ => isLadderable_webExpr_zero hq xs ys
  | _, _, .add e₁ e₂ =>
    isLadderable_webExpr_add hq e₁ e₂ (isLadderable_webExpr hq e₁) (isLadderable_webExpr hq e₂)
  | _, _, .neg e => isLadderable_webExpr_neg hq e (isLadderable_webExpr hq e)
  | _, _, .smul c e => isLadderable_webExpr_smul hq c e (isLadderable_webExpr hq e)

/-- **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
every morphism in `Spider K q n`, after converting all boundary strands to upward strands via
`spiderUpIso`, is ladderable (i.e., either `0` or a linear combination of ladders after padding
with `0`- and `n`-strands). -/
theorem laddering_theorem {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫ f ≫ (spiderUpIso hq ys).hom) := by
  obtain ⟨f₁, rfl⟩ := (toSpider K q n).map_surjective f
  obtain ⟨f₂, rfl⟩ := (toFreeSpider K n).map_surjective f₁
  induction f₂ using Quotient.inductionOn with
  | h e => exact isLadderable_webExpr hq e

/-- **Theorem 5.3.1 (`thm:laddering`, functorial form)**: for any objects `X Y : Spider K q n`
and any morphism `f : X ⟶ Y`, either `f = 0` or there exist `M : ℕ`, objects
`A B : DotUqGlNBounded K q M n`, isomorphisms `eX : X ≅ (psiFunctor hq M n).obj A` and
`eY : Y ≅ (psiFunctor hq M n).obj B`, and a morphism `g : A ⟶ B` such that
`f = eX.hom ≫ (psiFunctor hq M n).map g ≫ eY.inv`. -/
theorem laddering_theorem_psi {n : ℕ} (hq : IsGenericQuantumParameter q)
    {X Y : Spider K q n} (f : X ⟶ Y) :
    f = 0 ∨
    ∃ (M : ℕ) (A B : DotUqGlNBounded K q M n)
      (eX : X ≅ (psiFunctor hq M n).obj A) (eY : Y ≅ (psiFunctor hq M n).obj B)
      (g : A ⟶ B),
      f = eX.hom ≫ (psiFunctor hq M n).map g ≫ eY.inv := by
  let xs := X.as.as.strands
  let ys := Y.as.as.strands
  have hX : X = (toSpider K q n).obj (FreeSpider.ofList K n xs) := rfl
  have hY : Y = (toSpider K q n).obj (FreeSpider.ofList K n ys) := rfl
  have hl := laddering_theorem (K := K) (q := q) (n := n) hq (xs := xs) (ys := ys) f
  rcases hl with h0 | ⟨a₁, b₁, a₂, b₂, hM, _, _, hk', hl', E, hf⟩
  · left
    have h1 := congrArg (fun u ↦ (spiderUpIso hq xs).hom ≫ u ≫ (spiderUpIso hq ys).inv) h0
    have hlhs : (spiderUpIso hq xs).hom ≫
        ((spiderUpIso hq xs).inv ≫ f ≫ (spiderUpIso hq ys).hom) ≫ (spiderUpIso hq ys).inv = f := by
      have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (u : A ⟶ B),
          iA.hom ≫ (iA.inv ≫ u ≫ iB.hom) ≫ iB.inv = u := by intros; simp
      exact hgen (spiderUpIso hq xs) (spiderUpIso hq ys) f
    have hrhs : (spiderUpIso hq xs).hom ≫
        (0 : spiderUpTensor K q n (upWeight xs) ⟶ spiderUpTensor K q n (upWeight ys)) ≫
        (spiderUpIso hq ys).inv = 0 := by simp
    exact hlhs.symm.trans (h1.trans hrhs)
  · right
    let M := (xs.length + b₁) + a₁
    let A := (ladderToDotNBounded K q M n).obj
      (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ (upWeight xs))) hk')
    let B := (ladderToDotNBounded K q M n).obj (LadderCat.ofWeight (natToGlWeight
      (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.val, hM ▸ i.isLt⟩)) hl')
    let eX : X ≅ (psiFunctor hq M n).obj A :=
      spiderUpIso hq xs ≪≫ (padIso K q n a₁ b₁ (upWeight xs)).symm ≪≫
        (psiFunctorObjIso hq A).symm
    let eY : Y ≅ (psiFunctor hq M n).obj B :=
      spiderUpIso hq ys ≪≫ (padIso K q n a₂ b₂ (upWeight ys)).symm ≪≫
        (eqToIso (spiderUpTensorCast hM
          (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.val, hM ▸ i.isLt⟩)
          (pad0n n a₂ b₂ (upWeight ys)) (fun _ ↦ rfl))).symm ≪≫
        (psiFunctorObjIso hq B).symm
    refine ⟨M, A, B, eX, eY, (ladderToDotNBounded K q M n).map E, ?_⟩
    have hpsi := psiFunctor_map_ladderToDot (K := K) (q := q) hq E
    have hlhs : (spiderUpIso hq xs).hom ≫
        ((spiderUpIso hq xs).inv ≫ f ≫ (spiderUpIso hq ys).hom) ≫ (spiderUpIso hq ys).inv = f := by
      have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (u : A ⟶ B),
          iA.hom ≫ (iA.inv ≫ u ≫ iB.hom) ≫ iB.inv = u := by intros; simp
      exact hgen (spiderUpIso hq xs) (spiderUpIso hq ys) f
    have hf' := hlhs.symm.trans
      (congrArg (fun u ↦ (spiderUpIso hq xs).hom ≫ u ≫ (spiderUpIso hq ys).inv) hf)
    have hgen : ∀ {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ Y₅ : Spider K q n}
        (i1 : X₁ ≅ X₂) (i2 : X₃ ≅ X₂) (i3 : X₄ ≅ X₃)
        (j1 : Y₁ ≅ Y₂) (j2 : Y₃ ≅ Y₂) (j3 : Y₄ ≅ Y₃) (j4 : Y₅ ≅ Y₄)
        (m : X₄ ⟶ Y₅) (M0 : X₃ ⟶ Y₄),
        M0 = i3.inv ≫ m ≫ j4.hom →
        i1.hom ≫ (i2.inv ≫ M0 ≫ j3.hom ≫ j2.hom) ≫ j1.inv =
          (i1 ≪≫ i2.symm ≪≫ i3.symm).hom ≫ m ≫
            (j1 ≪≫ j2.symm ≪≫ j3.symm ≪≫ j4.symm).inv := by
      intro _ _ _ _ _ _ _ _ _ i1 i2 i3 j1 j2 j3 j4 m M0 hM0
      rw [hM0]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    exact hf'.trans (hgen (spiderUpIso hq xs) (padIso K q n a₁ b₁ (upWeight xs))
      (psiFunctorObjIso hq A) (spiderUpIso hq ys) (padIso K q n a₂ b₂ (upWeight ys))
      (eqToIso (spiderUpTensorCast hM
        (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.val, hM ▸ i.isLt⟩)
        (pad0n n a₂ b₂ (upWeight ys)) (fun _ ↦ rfl)))
      (psiFunctorObjIso hq B) ((psiFunctor hq M n).map ((ladderToDotNBounded K q M n).map E))
      _ hpsi.symm)

end Laddering

end Papers.arxiv_1210_6437

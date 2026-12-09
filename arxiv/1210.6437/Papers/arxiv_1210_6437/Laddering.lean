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

private theorem eqToIso_inv_eq {C : Type*} [Category* C] {A B : C} (h : A = B) :
    (eqToIso h).inv = (eqToIso h.symm).hom := by
  subst h; simp

private theorem conj_eq {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)}
    {f g : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)} (h : f = g) :
    (spiderUpIso hq xs).inv ≫ f ≫ (spiderUpIso hq ys).hom =
      (spiderUpIso hq xs).inv ≫ g ≫ (spiderUpIso hq ys).hom :=
  congrArg (fun u ↦ (spiderUpIso hq xs).inv ≫ u ≫ (spiderUpIso hq ys).hom) h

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
  | xs, _, .id _ => by
    have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) =
        𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n xs)) := by
      change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨xs⟩ : StrictSpider K n))) = _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
    have heq : (spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) ≫
        (spiderUpIso hq xs).hom = 𝟙 (spiderUpTensor K q n (upWeight xs)) :=
      (conj_eq hq h).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _))
    exact heq.symm ▸ IsLadderable.id (upWeight_le xs)
  | xs, zs, .comp (ys := ys) e₁ e₂ => by
    have ih₁ := isLadderable_webExpr hq e₁
    have ih₂ := isLadderable_webExpr hq e₂
    have hm : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) =
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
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
  | _, _, .tensor (xs₁ := xs₁) (ys₁ := ys₁) (xs₂ := xs₂) (ys₂ := ys₂) e₁ e₂ => by
    have ih₁ := isLadderable_webExpr hq e₁
    have ih₂ := isLadderable_webExpr hq e₂
    have ht := ih₁.tensor hq (upWeight_le xs₁) (upWeight_le ys₁)
      (upWeight_le xs₂) (upWeight_le ys₂) ih₂
    have hmx : xs₂.length + xs₁.length = (xs₁ ++ xs₂).length := by
      simp [List.length_append, Nat.add_comm]
    have hmy : ys₂.length + ys₁.length = (ys₁ ++ ys₂).length := by
      simp [List.length_append, Nat.add_comm]
    have hfx : ∀ i : Fin (xs₂.length + xs₁.length),
        finPrepend (upWeight xs₁) (upWeight xs₂) i =
          upWeight (xs₁ ++ xs₂) ⟨i.1, hmx ▸ i.2⟩ := fun i ↦ by
      have h : ∀ (as bs : List (Strand n)) (j : Fin (bs.length + as.length)),
          finPrepend (upWeight as) (upWeight bs) j =
            upWeight (as ++ bs) ⟨j.1, by simp [List.length_append]; omega⟩ := by
        intro as
        induction as with
        | nil => intro bs j; rfl
        | cons a as iha =>
          intro bs ⟨j, hj⟩
          cases j with
          | zero => rfl
          | succ j' => exact iha bs ⟨j', by dsimp only [List.length_cons] at hj; omega⟩
      exact h xs₁ xs₂ i
    have hfy : ∀ i : Fin (ys₂.length + ys₁.length),
        finPrepend (upWeight ys₁) (upWeight ys₂) i =
          upWeight (ys₁ ++ ys₂) ⟨i.1, hmy ▸ i.2⟩ := fun i ↦ by
      have h : ∀ (as bs : List (Strand n)) (j : Fin (bs.length + as.length)),
          finPrepend (upWeight as) (upWeight bs) j =
            upWeight (as ++ bs) ⟨j.1, by simp [List.length_append]; omega⟩ := by
        intro as
        induction as with
        | nil => intro bs j; rfl
        | cons a as iha =>
          intro bs ⟨j, hj⟩
          cases j with
          | zero => rfl
          | succ j' => exact iha bs ⟨j', by dsimp only [List.length_cons] at hj; omega⟩
      exact h ys₁ ys₂ i
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) hmx hmy hfx hfy ht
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
      have hap1 := spiderUpIso_append (K := K) (q := q) hq xs₁ xs₂
      have hap2 := spiderUpIso_append (K := K) (q := q) hq ys₁ ys₂
      have h1 : (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom ≫
          (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂)).hom ≫
          ((spiderUpIso hq xs₁).inv ⊗ₘ (spiderUpIso hq xs₂).inv) =
          (spiderUpIso hq (xs₁ ++ xs₂)).inv := by
        have hgen1 : ∀ {A B C D : Spider K q n} (i1 : A ≅ B) (i2 : B ≅ C) (i3 : C ≅ D)
            (i4 : A ≅ D), i1.hom ≫ i2.hom ≫ i3.hom = i4.hom →
            i2.hom ≫ i3.hom ≫ i4.inv = i1.inv := by
          intro _ _ _ _ i1 i2 i3 i4 h
          apply (cancel_epi i1.hom).mp
          rw [← Category.assoc, ← Category.assoc, Category.assoc i1.hom, h,
            Iso.hom_inv_id, Iso.hom_inv_id]
        exact hgen1 (spiderUpIso hq (xs₁ ++ xs₂))
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂))
          (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂))
          (spiderUpIso hq xs₁ ⊗ᵢ spiderUpIso hq xs₂) hap1
      have h2 : ((spiderUpIso hq ys₁).hom ⊗ₘ (spiderUpIso hq ys₂).hom) ≫
          (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂)).inv ≫
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv =
          (spiderUpIso hq (ys₁ ++ ys₂)).hom := by
        have hgen2 : ∀ {A B C D : Spider K q n} (i1 : A ≅ B) (i2 : B ≅ C) (i3 : C ≅ D)
            (f : A ⟶ D), i1.hom ≫ i2.hom ≫ i3.hom = f →
            f ≫ i3.inv ≫ i2.inv = i1.hom := by
          intro _ _ _ _ i1 i2 i3 f h; rw [← h]; simp
        exact hgen2 (spiderUpIso hq (ys₁ ++ ys₂))
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂))
          (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂))
          ((spiderUpIso hq ys₁).hom ⊗ₘ (spiderUpIso hq ys₂).hom) hap2
      have hm : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.tensor e₁ e₂))) =
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ⊗ₘ
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
        let a : (⟨xs₁⟩ : StrictSpider K n) ⟶ ⟨ys₁⟩ := StrictSpider.mkHom e₁
        let b : (⟨xs₂⟩ : StrictSpider K n) ⟶ ⟨ys₂⟩ := StrictSpider.mkHom e₂
        change (toSpider K q n).map ((toFreeSpider K n).map (a ⊗ₘ b)) = _
        rw [MonoidalCategory.tensorHom_def, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, MonoidalCategory.tensorHom_def]
        rfl
      have hc1 : (eqToIso (spiderUpTensorCast hmx (finPrepend (upWeight xs₁) (upWeight xs₂))
          (upWeight (xs₁ ++ xs₂)) hfx)).inv =
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom :=
        eqToIso_inv_eq _
      have hc2 : (eqToIso (spiderUpTensorCast hmy (finPrepend (upWeight ys₁) (upWeight ys₂))
          (upWeight (ys₁ ++ ys₂)) hfy)).hom =
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv :=
        (eqToIso_inv_eq _).symm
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
        (spiderUpIso hq (ys₁ ++ ys₂)) h1 h2
      have hpre : (eqToIso (spiderUpTensorCast hmx (finPrepend (upWeight xs₁) (upWeight xs₂))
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
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) xs₁ xs₂)).hom ≫
          ((spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂)).hom ≫
            (((spiderUpIso hq xs₁).inv ≫
              (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
              (spiderUpIso hq ys₁).hom) ⊗ₘ
            ((spiderUpIso hq xs₂).inv ≫
              (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
              (spiderUpIso hq ys₂).hom)) ≫
            (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂)).inv) ≫
          (eqToIso (spiderUpTensor_upWeight_append (K := K) (q := q) ys₁ ys₂)).inv :=
        (congrArg (· ≫ _) hc1).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hc2))
      exact hpre.trans (hcore.trans (conj_eq hq hm.symm))
    exact hEq ▸ hcast
  | xs, ys, .zero _ _ => by
    have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) =
        (0 : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
          (toSpider K q n).obj (FreeSpider.ofList K n ys)) := by
      change (toSpider K q n).map ((toFreeSpider K n).map
        (0 : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩)) = 0
      rw [Functor.map_zero, Functor.map_zero]
    have heq : (spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) ≫
        (spiderUpIso hq ys).hom = 0 :=
      (conj_eq hq h).trans (by simp)
    exact heq.symm ▸
      IsLadderable.zero (K := K) (q := q) (n := n) (k := upWeight xs) (l := upWeight ys)
  | xs, ys, .add e₁ e₂ => by
    have ih₁ := isLadderable_webExpr hq e₁
    have ih₂ := isLadderable_webExpr hq e₂
    have hadd : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) =
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) +
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
      let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₁
      let b : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₂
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
  | xs, ys, .neg e => by
    have ih := isLadderable_webExpr hq e
    have hneg : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) =
        -(toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
      let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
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
  | xs, ys, .smul c e => by
    have ih := isLadderable_webExpr hq e
    have hsmul : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) =
        c • (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
      let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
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
      (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.1, hM ▸ i.2⟩)) hl')
    let eX : X ≅ (psiFunctor hq M n).obj A :=
      spiderUpIso hq xs ≪≫ (padIso K q n a₁ b₁ (upWeight xs)).symm ≪≫
        (psiFunctorObjIso hq A).symm
    let eY : Y ≅ (psiFunctor hq M n).obj B :=
      spiderUpIso hq ys ≪≫ (padIso K q n a₂ b₂ (upWeight ys)).symm ≪≫
        (eqToIso (spiderUpTensorCast hM
          (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.1, hM ▸ i.2⟩)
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
        (fun i : Fin M ↦ pad0n n a₂ b₂ (upWeight ys) ⟨i.1, hM ▸ i.2⟩)
        (pad0n n a₂ b₂ (upWeight ys)) (fun _ ↦ rfl)))
      (psiFunctorObjIso hq B) ((psiFunctor hq M n).map ((ladderToDotNBounded K q M n).map E))
      _ hpsi.symm)

end Laddering

end Papers.arxiv_1210_6437

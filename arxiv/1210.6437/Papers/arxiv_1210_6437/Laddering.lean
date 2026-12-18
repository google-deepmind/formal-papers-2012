/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableGen

/-!
# The Laddering Theorem

Proves **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison, *Webs and quantum skew
Howe duality* (`arXiv:1210.6437v4`, §5.3): every web is a ladder.

- `isLadderable_hom`: every morphism of `Spider K q n`, in upward normal form (`spiderUpIso`), is
  ladderable. The proof is by induction over formal web expressions, using that the generating
  webs are ladderable (`isLadderable_webGen`) and that ladderable webs are closed under
  composition, tensor products and linear combinations.
- `IsLadder`: the conclusion of the theorem, "after padding source and target with $0$- and
  $n$-strands, the web is the image of a morphism of the ladder category" (`IsLadderImage`).
- `laddering_theorem`: every morphism of `Spider K q n`, in upward normal form, is a ladder.
- `laddering_theorem_psi`: for every morphism `f` of `Spider K q n`, the conjugate of `f` by the
  canonical isomorphisms `spiderUpPadIso` (tags and padding) is `(psiFunctor K q M n).map g`,
  read through the identifications `psiFunctorObjIso`, for some `M : ℕ` and some morphism `g` of
  `DotUqGlNBounded K q M n` (`IsPsiImage`). The weaker form with unspecified isomorphisms is
  `exists_iso_psiFunctor_map_conj`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Generic

variable {C : Type*} [Category* C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- A morphism `u` whose conjugate by isomorphisms `i` of its source and `j` of its target is the
conjugate of `m` by `i'` and `j'` is the conjugate of `m` by the composite isomorphisms. -/
private theorem eq_conj_of_conj_eq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (i : X₁ ≅ X₂) (i' : X₃ ≅ X₂)
    (j : Y₁ ≅ Y₂) (j' : Y₃ ≅ Y₂) (u : X₁ ⟶ Y₁) (m : X₃ ⟶ Y₃)
    (h : i.inv ≫ u ≫ j.hom = i'.inv ≫ m ≫ j'.hom) :
    u = (i ≪≫ i'.symm).hom ≫ m ≫ (j ≪≫ j'.symm).inv := by
  have h' := congrArg (fun t ↦ i.hom ≫ t ≫ j.inv) h
  simpa using h'

private theorem append_cons_aux {X₀ X₁ X₂ S Uz Uc U₁ U₂ : C} (σ : X₀ ⟶ S) (Iz : X₁ ⊗ X₂ ⟶ Uz)
    (c : Uz ⟶ Uc) (P : Uc ⟶ U₁ ⊗ U₂) (Ix : X₁ ⟶ U₁) (Iy : X₂ ⟶ U₂)
    (ih : Iz ≫ c ≫ P = Ix ⊗ₘ Iy) :
    (σ ⊗ₘ Iz) ≫ S ◁ c ≫ S ◁ P ≫ (α_ S U₁ U₂).inv =
      (α_ X₀ X₁ X₂).inv ≫ ((σ ⊗ₘ Ix) ⊗ₘ Iy) := by
  rw [← associator_inv_naturality, ← ih]
  simp [tensorHom_def]

private theorem tensor_conj_aux {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' Q Q' R R' : C}
    (IX : A₁ ⊗ A₂ ≅ Q) (cx : Q ≅ Q') (PX : Q' ≅ A₁' ⊗ A₂') (i₁ : A₁ ≅ A₁') (i₂ : A₂ ≅ A₂')
    (IY : B₁ ⊗ B₂ ≅ R) (cy : R ≅ R') (PY : R' ≅ B₁' ⊗ B₂') (j₁ : B₁ ≅ B₁') (j₂ : B₂ ≅ B₂')
    (hX : IX.hom ≫ cx.hom ≫ PX.hom = i₁.hom ⊗ₘ i₂.hom)
    (hY : IY.hom ≫ cy.hom ≫ PY.hom = j₁.hom ⊗ₘ j₂.hom) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) :
    (cx.hom ≫ PX.hom ≫ ((i₁.inv ≫ f₁ ≫ j₁.hom) ⊗ₘ (i₂.inv ≫ f₂ ≫ j₂.hom)) ≫ PY.inv) ≫ cy.inv =
      IX.inv ≫ (f₁ ⊗ₘ f₂) ≫ IY.hom := by
  have hX' : cx.hom ≫ PX.hom = IX.inv ≫ (i₁.hom ⊗ₘ i₂.hom) := by
    rw [← hX, Iso.inv_hom_id_assoc]
  have hY' : (j₁.hom ⊗ₘ j₂.hom) ≫ PY.inv ≫ cy.inv = IY.hom := by
    rw [← hY]
    simp
  calc (cx.hom ≫ PX.hom ≫ ((i₁.inv ≫ f₁ ≫ j₁.hom) ⊗ₘ (i₂.inv ≫ f₂ ≫ j₂.hom)) ≫ PY.inv) ≫ cy.inv
      = (cx.hom ≫ PX.hom) ≫ (i₁.inv ⊗ₘ i₂.inv) ≫ (f₁ ⊗ₘ f₂) ≫
          ((j₁.hom ⊗ₘ j₂.hom) ≫ PY.inv ≫ cy.inv) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    _ = IX.inv ≫ (f₁ ⊗ₘ f₂) ≫ IY.hom := by
        rw [hX', hY']
        simp

end Generic

section Laddering

variable {K : Type u} [Field K] {q : K}

/-! ### 1. `spiderUpIso` and concatenation of lists -/

private theorem conj_eq {n : ℕ} {xs ys : List (Strand n)}
    {f g : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)} (h : f = g) :
    (spiderUpIso xs).inv ≫ f ≫ (spiderUpIso ys).hom =
      (spiderUpIso xs).inv ≫ g ≫ (spiderUpIso ys).hom :=
  congrArg (fun u ↦ (spiderUpIso xs).inv ≫ u ≫ (spiderUpIso ys).hom) h

/-- The upward weights of a concatenation are the concatenation of the upward weights. -/
theorem ofFn_upWeight_append {n : ℕ} :
    ∀ (xs ys : List (Strand n)),
      List.ofFn (upWeight (xs ++ ys)) = List.ofFn (finPrepend (upWeight xs) (upWeight ys))
  | [], _ => rfl
  | s :: xs, ys => by
    have h : List.ofFn (finPrepend (upWeight (s :: xs)) (upWeight ys)) =
        strandUpWeight s :: List.ofFn (finPrepend (upWeight xs) (upWeight ys)) :=
      List.ofFn_succ
    exact (List.ofFn_succ (f := upWeight (s :: (xs ++ ys)))).trans
      ((congrArg (strandUpWeight s :: ·) (ofFn_upWeight_append xs ys)).trans h.symm)

private theorem spiderUpTensor_upWeight_append {n : ℕ} :
    ∀ (xs ys : List (Strand n)),
      spiderUpTensor K q n (upWeight (xs ++ ys)) =
        spiderUpTensor K q n (finPrepend (upWeight xs) (upWeight ys))
  | [], _ => rfl
  | s :: xs, ys =>
    congrArg (Spider.strandObj K q n (strandUpWeight s) ⊗ ·)
      (spiderUpTensor_upWeight_append xs ys)

private theorem spider_leftUnitor_inv_ofList {n : ℕ} (ys : List (Strand n)) :
    (λ_ ((toSpider K q n).obj (FreeSpider.ofList K n ys))).inv =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n ys)) := by
  -- The left unitor of the strict category of strand lists is an identity.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 ⟨ys⟩)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_associator_inv_cons {n : ℕ} (s : Strand n) (xs ys : List (Strand n)) :
    (α_ ((toSpider K q n).obj (FreeSpider.ofList K n [s]))
        ((toSpider K q n).obj (FreeSpider.ofList K n xs))
        ((toSpider K q n).obj (FreeSpider.ofList K n ys))).inv =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n (s :: (xs ++ ys)))) := by
  -- The associator of the strict category of strand lists is an identity.
  change (toSpider K q n).map ((toFreeSpider K n).map
    (eqToIso (congrArg StrictSpider.mk (List.append_assoc [s] xs ys))).inv) = _
  have h : (eqToIso (congrArg StrictSpider.mk (List.append_assoc [s] xs ys))).inv =
      𝟙 (⟨s :: (xs ++ ys)⟩ : StrictSpider K n) := rfl
  exact (congrArg (toSpider K q n).map ((congrArg (toFreeSpider K n).map h).trans
    ((toFreeSpider K n).map_id _))).trans ((toSpider K q n).map_id _)

/-- The upward normal form is compatible with concatenation of strand lists: `spiderUpIso` of a
concatenation is the tensor product of the two `spiderUpIso`s, up to
`spiderUpTensorPrependIso` (`arXiv:1210.6437v4`, §5.3). -/
theorem spiderUpIso_append {n : ℕ} :
    ∀ (xs ys : List (Strand n)),
      (spiderUpIso (K := K) (n := n) (xs ++ ys)).hom ≫
        (spiderUpTensorCongr (ofFn_upWeight_append xs ys)).hom ≫
        (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom =
      (spiderUpIso xs).hom ⊗ₘ (spiderUpIso ys).hom
  | [], ys => by
    have hc : (spiderUpTensorCongr (K := K) (q := q) (n := n)
        (ofFn_upWeight_append [] ys)).hom = 𝟙 _ :=
      congrArg Iso.hom (spiderUpTensorCongr_refl _)
    have h3 : (spiderUpIso ([] : List (Strand n))).hom = 𝟙 (𝟙_ (Spider K q n)) :=
      congrArg Iso.hom spiderUpIso_nil
    have hgen : ∀ (c : spiderUpTensor K q n (upWeight ys) ⟶ spiderUpTensor K q n (upWeight ys))
        (u : 𝟙_ (Spider K q n) ⟶ 𝟙_ (Spider K q n)), c = 𝟙 _ → u = 𝟙 _ →
        (spiderUpIso ys).hom ≫ c ≫ (λ_ (spiderUpTensor K q n (upWeight ys))).inv =
          u ⊗ₘ (spiderUpIso ys).hom := fun c u hc hu ↦ by
      rw [hc, hu, Category.id_comp, leftUnitor_inv_naturality, spider_leftUnitor_inv_ofList,
        Category.id_comp, MonoidalCategory.id_tensorHom]
    exact hgen _ _ hc h3
  | s :: xs, ys => by
    have ih := spiderUpIso_append xs ys
    have hc : (spiderUpTensorCongr (K := K) (q := q) (n := n)
        (ofFn_upWeight_append (s :: xs) ys)).hom =
        Spider.strandObj K q n (strandUpWeight s) ◁
          (spiderUpTensorCongr (ofFn_upWeight_append xs ys)).hom :=
      (spiderUpTensorCongr_hom_eq _ (spiderUpTensor_upWeight_append (s :: xs) ys)).trans
        ((MonoidalCategory.whiskerLeft_eqToHom (Spider.strandObj K q n (strandUpWeight s))
          (spiderUpTensor_upWeight_append xs ys)).symm.trans
          (congrArg (Spider.strandObj K q n (strandUpWeight s) ◁ ·)
            (spiderUpTensorCongr_hom_eq _ _).symm))
    have h1 : (spiderUpIso (K := K) (q := q) ((s :: xs) ++ ys)).hom =
        (strandToUpIso s).hom ⊗ₘ (spiderUpIso (xs ++ ys)).hom :=
      congrArg Iso.hom (spiderUpIso_cons s (xs ++ ys))
    have h2 : (spiderUpIso (K := K) (q := q) (s :: xs)).hom =
        (strandToUpIso s).hom ⊗ₘ (spiderUpIso xs).hom :=
      congrArg Iso.hom (spiderUpIso_cons s xs)
    have hsp : (spiderUpTensorPrependIso K q n (upWeight (s :: xs)) (upWeight ys)).hom =
        Spider.strandObj K q n (strandUpWeight s) ◁
          (spiderUpTensorPrependIso K q n (upWeight xs) (upWeight ys)).hom ≫
        (α_ (Spider.strandObj K q n (strandUpWeight s))
          (spiderUpTensor K q n (upWeight xs)) (spiderUpTensor K q n (upWeight ys))).inv :=
      spiderUpTensorPrependIso_succ_hom (K := K) (q := q) (n := n)
        (upWeight (s :: xs)) (upWeight ys)
    exact ((congrArg₂ (· ≫ ·) h1 (congrArg₂ (· ≫ ·) hc hsp)).trans
      ((append_cons_aux _ _ _ _ _ _ ih).trans
        ((congrArg (· ≫ _) (spider_associator_inv_cons s xs ys)).trans
          (Category.id_comp _)))).trans (congrArg (· ⊗ₘ _) h2.symm)

/-! ### 2. Induction over formal web expressions -/

private theorem isLadderable_webExpr_id {n : ℕ} (xs : List (Strand n)) :
    IsLadderable K q n (upWeight xs) (upWeight xs)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) ≫
        (spiderUpIso xs).hom) := by
  have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.id xs))) =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n xs)) := by
    -- `StrictSpider.mkHom (.id xs)` is the identity of `⟨xs⟩` by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 (⟨xs⟩ : StrictSpider K n))) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  exact (IsLadderable.id (upWeight_le xs)).of_eq
    ((conj_eq h).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _))).symm

private theorem isLadderable_webExpr_comp {n : ℕ}
    {xs ys zs : List (Strand n)} (e₁ : WebExpr K n xs ys) (e₂ : WebExpr K n ys zs)
    (ih₁ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso ys).hom))
    (ih₂ : IsLadderable K q n (upWeight ys) (upWeight zs)
      ((spiderUpIso ys).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso zs).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight zs)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) ≫
        (spiderUpIso zs).hom) := by
  have hm : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.comp e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    -- `StrictSpider.mkHom (.comp e₁ e₂)` is the composite by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map
      (StrictSpider.mkHom e₁ ≫ StrictSpider.mkHom e₂)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have hgen : ∀ {A B C : Spider K q n} (f : A ⟶ B) (g : B ⟶ C)
      {A' B' C' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (iC : C ≅ C'),
      iA.inv ≫ (f ≫ g) ≫ iC.hom = (iA.inv ≫ f ≫ iB.hom) ≫ (iB.inv ≫ g ≫ iC.hom) := by
    intros; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (ih₁.comp ih₂).of_eq ((conj_eq hm).trans
    (hgen _ _ (spiderUpIso xs) (spiderUpIso ys) (spiderUpIso zs))).symm

private theorem isLadderable_webExpr_tensor {n : ℕ} {xs₁ ys₁ xs₂ ys₂ : List (Strand n)}
    (e₁ : WebExpr K n xs₁ ys₁) (e₂ : WebExpr K n xs₂ ys₂)
    (ih₁ : IsLadderable K q n (upWeight xs₁) (upWeight ys₁)
      ((spiderUpIso xs₁).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso ys₁).hom))
    (ih₂ : IsLadderable K q n (upWeight xs₂) (upWeight ys₂)
      ((spiderUpIso xs₂).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso ys₂).hom)) :
    IsLadderable K q n (upWeight (xs₁ ++ xs₂)) (upWeight (ys₁ ++ ys₂))
      ((spiderUpIso (xs₁ ++ xs₂)).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.tensor e₁ e₂))) ≫
        (spiderUpIso (ys₁ ++ ys₂)).hom) := by
  have ht := ih₁.tensor ih₂
  have hx := ofFn_upWeight_append xs₁ xs₂
  have hy := ofFn_upWeight_append ys₁ ys₂
  have h1 := isLadderable_congr_hom (K := K) (q := q) (n := n) hx (upWeight_le _)
  have h3 := (isLadderable_congr_hom (K := K) (q := q) (n := n) hy.symm ht.le_right).of_eq
    (congrArg Iso.hom (spiderUpTensorCongr_symm hy)).symm
  have hm : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.tensor e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ⊗ₘ
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    let a : (⟨xs₁⟩ : StrictSpider K n) ⟶ ⟨ys₁⟩ := StrictSpider.mkHom e₁
    let b : (⟨xs₂⟩ : StrictSpider K n) ⟶ ⟨ys₂⟩ := StrictSpider.mkHom e₂
    -- `StrictSpider.mkHom (.tensor e₁ e₂)` is the tensor product `a ⊗ₘ b` by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map (a ⊗ₘ b)) = _
    rw [MonoidalCategory.tensorHom_def, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, MonoidalCategory.tensorHom_def]
    rfl
  exact ((h1.comp ht).comp h3).of_eq
    ((tensor_conj_aux (spiderUpIso (xs₁ ++ xs₂)) (spiderUpTensorCongr hx)
      (spiderUpTensorPrependIso K q n (upWeight xs₁) (upWeight xs₂))
      (spiderUpIso xs₁) (spiderUpIso xs₂)
      (spiderUpIso (ys₁ ++ ys₂)) (spiderUpTensorCongr hy)
      (spiderUpTensorPrependIso K q n (upWeight ys₁) (upWeight ys₂))
      (spiderUpIso ys₁) (spiderUpIso ys₂)
      (spiderUpIso_append xs₁ xs₂) (spiderUpIso_append ys₁ ys₂) _ _).trans
      (conj_eq (xs := xs₁ ++ xs₂) (ys := ys₁ ++ ys₂) hm.symm))

private theorem isLadderable_webExpr_zero {n : ℕ} (xs ys : List (Strand n)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) ≫
        (spiderUpIso ys).hom) := by
  have h : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.zero xs ys))) =
      (0 : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
        (toSpider K q n).obj (FreeSpider.ofList K n ys)) := by
    -- `StrictSpider.mkHom (.zero xs ys)` is the zero morphism by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map
      (0 : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩)) = 0
    rw [Functor.map_zero, Functor.map_zero]
  exact (IsLadderable.zero (upWeight_le xs) (upWeight_le ys)).of_eq
    ((conj_eq h).trans (by simp)).symm

private theorem isLadderable_webExpr_add {n : ℕ}
    {xs ys : List (Strand n)} (e₁ e₂ : WebExpr K n xs ys)
    (ih₁ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) ≫
        (spiderUpIso ys).hom))
    (ih₂ : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) ≫
        (spiderUpIso ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) ≫
        (spiderUpIso ys).hom) := by
  have hadd : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.add e₁ e₂))) =
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₁)) +
      (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e₂)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₁
    let b : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e₂
    -- `StrictSpider.mkHom (.add e₁ e₂)` is the sum `a + b` by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map (a + b)) = _
    rw [Functor.map_add, Functor.map_add]
  have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f g : A ⟶ B),
      iA.inv ≫ (f + g) ≫ iB.hom = (iA.inv ≫ f ≫ iB.hom) + (iA.inv ≫ g ≫ iB.hom) := by
    intros; rw [Preadditive.add_comp, Preadditive.comp_add]
  exact (ih₁.add ih₂).of_eq ((conj_eq hadd).trans
    (hgen (spiderUpIso xs) (spiderUpIso ys) _ _)).symm

private theorem isLadderable_webExpr_neg {n : ℕ} {xs ys : List (Strand n)} (e : WebExpr K n xs ys)
    (ih : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) ≫
        (spiderUpIso ys).hom) := by
  have hneg : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.neg e))) =
      -(toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
    -- `StrictSpider.mkHom (.neg e)` is the negative `-a` by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map (-a)) = _
    rw [Functor.map_neg, Functor.map_neg]
  have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f : A ⟶ B),
      iA.inv ≫ (-f) ≫ iB.hom = -(iA.inv ≫ f ≫ iB.hom) := by
    intros; rw [Preadditive.neg_comp, Preadditive.comp_neg]
  exact ih.neg.of_eq ((conj_eq hneg).trans
    (hgen (spiderUpIso xs) (spiderUpIso ys) _)).symm

private theorem isLadderable_webExpr_smul {n : ℕ}
    {xs ys : List (Strand n)} (c : K) (e : WebExpr K n xs ys)
    (ih : IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
        (spiderUpIso ys).hom)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) ≫
        (spiderUpIso ys).hom) := by
  have hsmul : (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.smul c e))) =
      c • (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) := by
    let a : (⟨xs⟩ : StrictSpider K n) ⟶ ⟨ys⟩ := StrictSpider.mkHom e
    -- `StrictSpider.mkHom (.smul c e)` is the scalar multiple `c • a` by definition.
    change (toSpider K q n).map ((toFreeSpider K n).map (c • a)) = _
    rw [Functor.map_smul, Functor.map_smul]
  have hgen : ∀ {A B A' B' : Spider K q n} (iA : A ≅ A') (iB : B ≅ B') (f : A ⟶ B),
      iA.inv ≫ (c • f) ≫ iB.hom = c • (iA.inv ≫ f ≫ iB.hom) := by
    intros; rw [Linear.smul_comp, Linear.comp_smul]
  exact (ih.smul c).of_eq ((conj_eq hsmul).trans
    (hgen (spiderUpIso xs) (spiderUpIso ys) _)).symm

/-- Every formal web expression `e : WebExpr K n xs ys`, evaluated in `Spider K q n` and written
in upward normal form by `spiderUpIso`, is ladderable (`arXiv:1210.6437v4`, proof of
Theorem 5.3.1). -/
theorem isLadderable_webExpr {n : ℕ} :
    ∀ {xs ys : List (Strand n)} (e : WebExpr K n xs ys),
      IsLadderable K q n (upWeight xs) (upWeight ys)
        ((spiderUpIso xs).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom e)) ≫
          (spiderUpIso ys).hom)
  | _, _, .gen g => isLadderable_webGen g
  | xs, _, .id _ => isLadderable_webExpr_id xs
  | _, _, .comp e₁ e₂ =>
    isLadderable_webExpr_comp e₁ e₂ (isLadderable_webExpr e₁) (isLadderable_webExpr e₂)
  | _, _, .tensor e₁ e₂ =>
    isLadderable_webExpr_tensor e₁ e₂ (isLadderable_webExpr e₁) (isLadderable_webExpr e₂)
  | xs, ys, .zero _ _ => isLadderable_webExpr_zero xs ys
  | _, _, .add e₁ e₂ =>
    isLadderable_webExpr_add e₁ e₂ (isLadderable_webExpr e₁) (isLadderable_webExpr e₂)
  | _, _, .neg e => isLadderable_webExpr_neg e (isLadderable_webExpr e)
  | _, _, .smul c e => isLadderable_webExpr_smul c e (isLadderable_webExpr e)

/-- Every morphism of `Spider K q n`, after turning all boundary strands upwards with
`spiderUpIso`, is ladderable: after padding source and target with $0$- and $n$-strands it is a
linear combination of composites of rungs (`arXiv:1210.6437v4`, Theorem 5.3.1). -/
theorem isLadderable_hom {n : ℕ} {xs ys : List (Strand n)}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫ f ≫ (spiderUpIso ys).hom) := by
  obtain ⟨f₁, rfl⟩ := (toSpider K q n).map_surjective f
  obtain ⟨f₂, rfl⟩ := (toFreeSpider K n).map_surjective f₁
  induction f₂ using Quotient.inductionOn with
  | h e => exact isLadderable_webExpr e

/-! ### 3. The laddering theorem in the form of the paper -/

/-- **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
every morphism `f` of `Spider K q n` is a ladder, once its boundary strands have been turned
upwards using tags (`spiderUpIso`) and source and target have been padded with `0`-strands and
`n`-strands to a common length. -/
theorem laddering_theorem {n : ℕ} {xs ys : List (Strand n)}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)) :
    IsLadder K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso xs).inv ≫ f ≫ (spiderUpIso ys).hom) :=
  (isLadderable_hom f).isLadder

/-- A morphism `f : k₁⁺ ⊗ ⋯ ⊗ k_M⁺ ⟶ l₁⁺ ⊗ ⋯ ⊗ l_M⁺` of `Spider K q n` *comes from
$\dot{U}^n(\mathfrak{gl}_M)$* if it is $\Psi_M^n(g)$ for a morphism
$g : \underline{k} \to \underline{l}$ of `DotUqGlNBounded K q M n`, read through the canonical
identifications `psiFunctorObjIso` of $\Psi_M^n(\underline{k})$ with $k_1^+ \otimes \cdots \otimes
k_M^+$ (`arXiv:1210.6437v4`, diagram (5.6)). The predicate is defined for tuples indexed by
arbitrary lengths `M₁` and `M₂`, and holds only when they agree. -/
inductive IsPsiImage (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {M₁ M₂ : ℕ} (k : Fin M₁ → ℕ) (l : Fin M₂ → ℕ),
      (spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) → Prop
  | intro {M : ℕ} {k l : Fin M → ℕ} (hk : IsNBounded n (natToGlWeight k))
      (hl : IsNBounded n (natToGlWeight l))
      (g : (DotUqGlNBounded.ofWeight (natToGlWeight k) hk : DotUqGlNBounded K q M n) ⟶
        DotUqGlNBounded.ofWeight (natToGlWeight l) hl) :
      IsPsiImage K q n k l
        ((psiFunctorObjIso (DotUqGlNBounded.ofWeight (natToGlWeight k) hk)).inv ≫
          (psiFunctor K q M n).map g ≫
          (psiFunctorObjIso (DotUqGlNBounded.ofWeight (natToGlWeight l) hl)).hom)

/-- A morphism equal to one that comes from $\dot{U}^n(\mathfrak{gl}_M)$ comes from
$\dot{U}^n(\mathfrak{gl}_M)$. -/
theorem IsPsiImage.of_eq {n M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsPsiImage K q n k l f)
    (e : f = g) : IsPsiImage K q n k l g := by
  subst e
  exact h

/-- For tuples of the same length $M$, a morphism comes from $\dot{U}^n(\mathfrak{gl}_M)$ exactly
when it is $\Psi_M^n(g)$, conjugated by the identifications `psiFunctorObjIso`, for some
morphism $g$ between the corresponding weights. -/
theorem isPsiImage_iff {n M : ℕ} {k l : Fin M → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} :
    IsPsiImage K q n k l f ↔
      ∃ (hk : IsNBounded n (natToGlWeight k)) (hl : IsNBounded n (natToGlWeight l))
        (g : (DotUqGlNBounded.ofWeight (natToGlWeight k) hk : DotUqGlNBounded K q M n) ⟶
          DotUqGlNBounded.ofWeight (natToGlWeight l) hl),
        f = (psiFunctorObjIso (DotUqGlNBounded.ofWeight (natToGlWeight k) hk)).inv ≫
          (psiFunctor K q M n).map g ≫
          (psiFunctorObjIso (DotUqGlNBounded.ofWeight (natToGlWeight l) hl)).hom := by
  constructor
  · rintro ⟨hk, hl, g⟩
    exact ⟨hk, hl, g, rfl⟩
  · rintro ⟨hk, hl, g, rfl⟩
    exact .intro hk hl g

/-- A morphism that comes from $\dot{U}^n(\mathfrak{gl}_M)$ is conjugate to the image under
$\Psi_M^n$ of a morphism of $\dot{U}^n(\mathfrak{gl}_M)$. -/
theorem IsPsiImage.exists_iso {n M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsPsiImage K q n k l f) :
    ∃ (A B : DotUqGlNBounded K q M₁ n)
      (eA : (psiFunctor K q M₁ n).obj A ≅ spiderUpTensor K q n k)
      (eB : (psiFunctor K q M₁ n).obj B ≅ spiderUpTensor K q n l) (g : A ⟶ B),
      f = eA.inv ≫ (psiFunctor K q M₁ n).map g ≫ eB.hom := by
  obtain ⟨hk, hl, g⟩ := h
  exact ⟨_, _, psiFunctorObjIso _, psiFunctorObjIso _, g, rfl⟩

/-- A morphism that comes from the ladder category $\mathrm{Lad}_M^n$ comes from
$\dot{U}^n(\mathfrak{gl}_M)$ (the left square of diagram (5.6) of `arXiv:1210.6437v4`). -/
theorem IsLadderImage.isPsiImage {n M₁ M₂ : ℕ} {k : Fin M₁ → ℕ} {l : Fin M₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l} (h : IsLadderImage K q n k l f) :
    IsPsiImage K q n k l f := by
  obtain ⟨hk, hl, E⟩ := h
  exact (IsPsiImage.intro hk hl ((ladderToDotNBounded K q _ n).map E)).of_eq
    (psiFunctor_map_ladderToDot E)

/-- The canonical isomorphism of §5.3 of `arXiv:1210.6437v4` from an object of the spider with
boundary strands `xs` to the tensor product of upward strands with labels
$(0^a, n^b, \underline{k})$, where $\underline{k}$ is `upWeight xs`: every downward strand
$k^-$ is turned into the upward strand $(n - k)^+$ by a tag (`spiderUpIso`), and then $a$ strands
labelled $0$ and $b$ strands labelled $n$ are inserted on the left (the inverse of `padIso`). -/
def spiderUpPadIso {n : ℕ} (xs : List (Strand n)) (a b : ℕ) :
    (toSpider K q n).obj (FreeSpider.ofList K n xs) ≅
      spiderUpTensor K q n (pad0n n a b (upWeight xs)) :=
  spiderUpIso xs ≪≫ (padIso K q n a b (upWeight xs)).symm

/-- **Theorem 5.3.1 (`thm:laddering`)** in terms of the functor
$\Psi_M^n : \dot{U}^n(\mathfrak{gl}_M) \to \mathcal{S}p(\mathrm{SL}_n)$ of Proposition 5.2.1:
for every morphism `f` of `Spider K q n` there are paddings of its source and target by $0$- and
$n$-strands such that the conjugate of `f` by the canonical isomorphisms `spiderUpPadIso` is
$\Psi_M^n(g)$ for a morphism $g$ of $\dot{U}^n(\mathfrak{gl}_M)$, read through the
identifications `psiFunctorObjIso` (`IsPsiImage`, `isPsiImage_iff`). -/
theorem laddering_theorem_psi {n : ℕ} {xs ys : List (Strand n)}
    (f : (toSpider K q n).obj (FreeSpider.ofList K n xs) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n ys)) :
    ∃ a₁ b₁ a₂ b₂ : ℕ,
      IsPsiImage K q n (pad0n n a₁ b₁ (upWeight xs)) (pad0n n a₂ b₂ (upWeight ys))
        ((spiderUpPadIso xs a₁ b₁).inv ≫ f ≫ (spiderUpPadIso ys a₂ b₂).hom) := by
  obtain ⟨a₁, b₁, a₂, b₂, h⟩ := laddering_theorem f
  refine ⟨a₁, b₁, a₂, b₂, h.isPsiImage.of_eq ?_⟩
  simp only [spiderUpPadIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Category.assoc]

/-- A consequence of **Theorem 5.3.1 (`thm:laddering`)** (`laddering_theorem_psi`): every
morphism `f : X ⟶ Y` of `Spider K q n` is, up to isomorphisms of its source and target, in the
image of `psiFunctor K q M n` for some `M`. -/
theorem exists_iso_psiFunctor_map_conj {n : ℕ} {X Y : Spider K q n} (f : X ⟶ Y) :
    ∃ (M : ℕ) (A B : DotUqGlNBounded K q M n)
      (eX : X ≅ (psiFunctor K q M n).obj A) (eY : Y ≅ (psiFunctor K q M n).obj B)
      (g : A ⟶ B),
      f = eX.hom ≫ (psiFunctor K q M n).map g ≫ eY.inv := by
  obtain ⟨a₁, b₁, a₂, b₂, h⟩ := laddering_theorem_psi (K := K) (q := q)
    (xs := X.as.as.strands) (ys := Y.as.as.strands) f
  obtain ⟨A, B, eA, eB, g, hg⟩ := h.exists_iso
  exact ⟨_, A, B, spiderUpPadIso _ a₁ b₁ ≪≫ eA.symm, spiderUpPadIso _ a₂ b₂ ≪≫ eB.symm, g,
    eq_conj_of_conj_eq (spiderUpPadIso _ a₁ b₁) eA (spiderUpPadIso _ a₂ b₂) eB f _ hg⟩

end Laddering

end Papers.arxiv_1210_6437

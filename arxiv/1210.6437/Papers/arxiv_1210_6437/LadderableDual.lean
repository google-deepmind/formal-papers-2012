/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableHelpers

/-!
# Ladderability of Evaluation and Coevaluation Web Generators

Proves `isLadderable_ev` and `isLadderable_coev`, showing that the cup (`coev`) and cap (`ev`)
web generators for both upward and downward strands, conjugated by `spiderUpIso`, are
`IsLadderable`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LadderableDual

variable {K : Type u} [Field K] {q : K}

private theorem exactPairing_coevaluation_unique {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y : C} (e₁ e₂ : ExactPairing X Y) (h : e₁.evaluation' = e₂.evaluation') :
    e₁.coevaluation' = e₂.coevaluation' := by
  have h1 := e₁.evaluation_coevaluation'
  have h2 := e₂.coevaluation_evaluation'
  rw [← h] at h2
  have hmid : e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
      (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
      (X ◁ (λ_ Y).hom) = e₂.coevaluation' := by
    calc e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
            (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
            (X ◁ (λ_ Y).hom)
        = (λ_ (𝟙_ C)).inv ≫ (e₁.coevaluation' ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ e₂.coevaluation') ≫
            (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y) ≫
            (X ◁ (λ_ Y).hom) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          monoidal
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ e₂.coevaluation' ≫ e₁.coevaluation' ▷ (X ⊗ Y)) ≫
            (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y) ≫
            (X ◁ (λ_ Y).hom) := by
          rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
      _ = e₂.coevaluation' ≫ (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ C) X Y).inv ≫
            ((e₁.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e₁.evaluation') ▷ Y) ≫
            (ρ_ X).hom ▷ Y := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          monoidal
      _ = e₂.coevaluation' := by
          rw [h1]; monoidal
  calc e₁.coevaluation'
      = e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫ (X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv)) ≫
          (X ◁ (λ_ Y).hom) := by monoidal
    _ = e₁.coevaluation' ≫ (X ◁ (ρ_ Y).inv) ≫
          (X ◁ (Y ◁ e₂.coevaluation' ≫ (α_ Y X Y).inv ≫ e₁.evaluation' ▷ Y)) ≫
          (X ◁ (λ_ Y).hom) := by rw [← h2]
    _ = e₂.coevaluation' := hmid

private theorem strictSpider_coeval_singleton {n : ℕ} (s : Strand n) :
    η_ (⟨[s]⟩ : StrictSpider K n) ⟨[s]⟩ᘁ = StrictSpider.mkHom (.gen (.coev s)) :=
  exactPairing_coevaluation_unique (X := (⟨[s]⟩ : StrictSpider K n)) (Y := ⟨[s.dual]⟩)
    (StrictSpider.listExactPairing [s]) (StrictSpider.strandExactPairing s)
    (StrictSpider.eval_singleton (K := K) s)

private theorem spider_eval_singleton {n : ℕ} (s : Strand n) :
    (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.ev s)))) =
      ε_ ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))
        ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))ᘁ :=
  ((congrArg (fun f ↦ (toSpider K q n).map ((toFreeSpider K n).map f))
      (StrictSpider.eval_singleton (K := K) s).symm).trans
    (congrArg (toSpider K q n).map
      (MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) ⟨[s]⟩).symm)).trans
    (MonoidalQuotient.evaluation_rightDual_obj (I := spiderIdeal K q n) _).symm

private theorem spider_coeval_singleton {n : ℕ} (s : Strand n) :
    (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.coev s)))) =
      η_ ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))
        ((toSpider K q n).obj ((toFreeSpider K n).obj ⟨[s]⟩))ᘁ :=
  ((congrArg (fun f ↦ (toSpider K q n).map ((toFreeSpider K n).map f))
      (strictSpider_coeval_singleton (K := K) s).symm).trans
    (congrArg (toSpider K q n).map
      (MonoidalQuotient.coevaluation_rightDual_obj (I := pivotalIdeal K n) ⟨[s]⟩).symm)).trans
    (MonoidalQuotient.coevaluation_rightDual_obj (I := spiderIdeal K q n) _).symm

private theorem spider_leftUnitor_unit_hom {n : ℕ} :
    (λ_ (𝟙_ (Spider K q n))).hom = 𝟙 (𝟙_ (Spider K q n) ⊗ 𝟙_ (Spider K q n)) := by
  -- Unfold strict left unitor on `Spider` as `(toSpider ∘ toFreeSpider).map (𝟙 _)`.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_leftUnitor_unit_inv {n : ℕ} :
    (λ_ (𝟙_ (Spider K q n))).inv = 𝟙 (𝟙_ (Spider K q n)) := by
  -- Unfold strict left unitor on `Spider` as `(toSpider ∘ toFreeSpider).map (𝟙 _)`.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_associator_unit_inv {n : ℕ} (s₁ s₂ : Strand n) :
    (α_ ((toSpider K q n).obj (FreeSpider.ofList K n [s₁]))
        ((toSpider K q n).obj (FreeSpider.ofList K n [s₂]))
        (𝟙_ (Spider K q n))).inv =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n [s₁, s₂])) := by
  -- Unfold strict associator on `Spider` as `(toSpider ∘ toFreeSpider).map (𝟙 _)`.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_associator_unit_hom {n : ℕ} (s₁ s₂ : Strand n) :
    (α_ ((toSpider K q n).obj (FreeSpider.ofList K n [s₁]))
        ((toSpider K q n).obj (FreeSpider.ofList K n [s₂]))
        (𝟙_ (Spider K q n))).hom =
      𝟙 ((toSpider K q n).obj (FreeSpider.ofList K n [s₁, s₂])) := by
  -- Unfold strict associator on `Spider` as `(toSpider ∘ toFreeSpider).map (𝟙 _)`.
  change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
  exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
    ((toSpider K q n).map_id _)

private theorem spider_associator_unit_inv_conj {n : ℕ} {s₁ s₂ : Strand n}
    {A' B' : Spider K q n}
    (hA : A' = (toSpider K q n).obj (FreeSpider.ofList K n [s₁]))
    (hB : B' = (toSpider K q n).obj (FreeSpider.ofList K n [s₂])) :
    (α_ A' B' (𝟙_ (Spider K q n))).inv =
      ((eqToIso hA).hom ⊗ₘ ((eqToIso hB).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (((eqToIso hA.symm).hom ⊗ₘ (eqToIso hB.symm).hom) ▷ 𝟙_ (Spider K q n)) := by
  have hgen : ∀ {A B A' B' : Spider K q n} (hA : A' = A) (hB : B' = B),
      (α_ A' B' (𝟙_ (Spider K q n))).inv =
      ((eqToIso hA).hom ⊗ₘ ((eqToIso hB).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (α_ A B (𝟙_ (Spider K q n))).inv ≫
      (((eqToIso hA.symm).hom ⊗ₘ (eqToIso hB.symm).hom) ▷ 𝟙_ (Spider K q n)) := by
    intro A B A' B' hA hB; subst hA hB
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  exact (hgen hA hB).trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) (spider_associator_unit_inv s₁ s₂)).trans (Category.id_comp _)))

private theorem spider_associator_unit_hom_conj {n : ℕ} {s₁ s₂ : Strand n}
    {A' B' : Spider K q n}
    (hA : A' = (toSpider K q n).obj (FreeSpider.ofList K n [s₁]))
    (hB : B' = (toSpider K q n).obj (FreeSpider.ofList K n [s₂])) :
    (α_ A' B' (𝟙_ (Spider K q n))).hom =
      (((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ▷ 𝟙_ (Spider K q n)) ≫
      (((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) :
        (toSpider K q n).obj (FreeSpider.ofList K n [s₁]) ⊗
          (toSpider K q n).obj (FreeSpider.ofList K n [s₂]) ⊗ 𝟙_ (Spider K q n) ⟶ _) := by
  have hgen : ∀ {A B A' B' : Spider K q n} (hA : A' = A) (hB : B' = B),
      (α_ A' B' (𝟙_ (Spider K q n))).hom =
      (((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ▷ 𝟙_ (Spider K q n)) ≫
      (α_ A B (𝟙_ (Spider K q n))).hom ≫
      ((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
    intro A B A' B' hA hB; subst hA hB
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  exact (hgen hA hB).trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) (spider_associator_unit_hom s₁ s₂)).trans (Category.id_comp _)))

private theorem elimTop_cast_eq_whisker {n a : ℕ} (ha : a = n) :
    (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha)).hom ≫
      (elimTopIso K q n Fin.elim0).hom =
      ((eqToIso ((by rw [ha]; exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
        Spider.strandObj K q n a .up = 𝟙_ (Spider K q n))).hom ▷ 𝟙_ (Spider K q n)) ≫
      (λ_ (𝟙_ (Spider K q n))).hom := by
  subst ha
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)

private theorem elimTop_cast_cancel {n a : ℕ} (ha : a = n) :
    ((eqToIso ((by rw [ha]; exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
        𝟙_ (Spider K q n) = Spider.strandObj K q n a .up)).hom ▷ 𝟙_ (Spider K q n)) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha)).hom ≫
        (elimTopIso K q n Fin.elim0).hom) =
      (λ_ (𝟙_ (Spider K q n))).hom := by
  have hgen : ∀ {A : Spider K q n} (h : A = 𝟙_ (Spider K q n)),
      ((eqToIso h.symm).hom ▷ 𝟙_ (Spider K q n)) ≫
      ((eqToIso h).hom ▷ 𝟙_ (Spider K q n)) ≫ (λ_ (𝟙_ (Spider K q n))).hom =
      (λ_ (𝟙_ (Spider K q n))).hom := by
    intro A h; subst h; simp
  exact (congrArg (_ ≫ ·) (elimTop_cast_eq_whisker ha)).trans
    (hgen (by rw [ha]; exact Spider.strandObj_top (K := K) (q := q) (n := n)))

private theorem elimTop_cast_eq_whisker_only {n a : ℕ} (ha : a = n) :
    (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha)).hom ≫
      (elimTopIso K q n Fin.elim0).hom =
      (eqToIso ((by rw [ha]; exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
        Spider.strandObj K q n a .up = 𝟙_ (Spider K q n))).hom ▷ 𝟙_ (Spider K q n) :=
  (elimTop_cast_eq_whisker ha).trans
    ((congrArg (_ ≫ ·) spider_leftUnitor_unit_hom).trans (Category.comp_id _))

private theorem introTop_cast_eq_whisker {n a : ℕ} (ha : a = n) :
    (elimTopIso K q n Fin.elim0).inv ≫
      (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha.symm)).hom =
      (eqToIso ((by rw [ha]; exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
        𝟙_ (Spider K q n) = Spider.strandObj K q n a .up)).hom ▷ 𝟙_ (Spider K q n) := by
  subst ha
  exact (Category.comp_id _).trans
    ((congrArg (· ≫ _) spider_leftUnitor_unit_inv).trans
      ((Category.id_comp _).trans (MonoidalCategory.tensorHom_id _ _)))

private theorem upWeight_pair_eq {n : ℕ} (s₁ s₂ : Strand n) :
    upWeight [s₁, s₂] = finCons (strandUpWeight s₁) (finCons (strandUpWeight s₂) Fin.elim0) := by
  ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
  cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega

private theorem whiskerLeft_eq_tensor_unit {n : ℕ} {X : Spider K q n} {s₁ s₂ : Strand n}
    (u : (toSpider K q n).obj (FreeSpider.ofList K n [s₁]) ⟶
      (toSpider K q n).obj (FreeSpider.ofList K n [s₂])) :
    X ◁ u = 𝟙 X ⊗ₘ (u ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) :=
  (MonoidalCategory.id_tensorHom _ _).symm.trans
    (congrArg (𝟙 _ ⊗ₘ ·)
      ((spider_whiskerRight_unit_11 u).symm.trans (MonoidalCategory.tensorHom_id _ _).symm))

private theorem spider_eval_up_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) =
      (α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn) (𝟙_ (Spider K q n))).inv ≫
      (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
        ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n) ≫
      (λ_ (𝟙_ (Spider K q n))).hom := by
  have hgen : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) =
      ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
      ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ :=
    (spider_eval_singleton (K := K) (q := q) ⟨k, hk, hkn, .up⟩).trans
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm))
  have hwh := spider_whiskerRight_unit_20 (K := K) (q := q)
    (s₁ := Strand.down k hk hkn) (s₂ := Strand.up k hk hkn)
    (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
      ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ)
  have hstep0 : ∀ {X Y : Spider K q n} (a : X ⟶ X) (b : Y ⟶ Y) (f g : X ⟶ Y),
      a = 𝟙 X → b = 𝟙 Y → g = f → f = a ≫ g ≫ b := fun a b f g ha hb hg ↦ by
    rw [ha, hb, hg, Category.id_comp, Category.comp_id]
  exact hgen.trans (hstep0 (X := (toSpider K q n).obj
    (FreeSpider.ofList K n [Strand.down k hk hkn, Strand.up k hk hkn]))
    (Y := 𝟙_ (Spider K q n)) _ _ _ _
    (spider_associator_unit_inv (Strand.down k hk hkn) (Strand.up k hk hkn))
    spider_leftUnitor_unit_hom hwh)

private theorem isLadderable_ev_up_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
        (𝟙_ (Spider K q n))).inv ≫
      (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
    ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
        (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom) =
    (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
      Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
      (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
        hk hkn)).hom) ⊗ₘ
      ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
    ((α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn) (𝟙_ (Spider K q n))).inv ≫
    (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
      ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n) ≫
    (λ_ (𝟙_ (Spider K q n))).hom) := by
  have hm' : Spider.merge0n K q n (n - k) k (by omega) =
      ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
      (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
      ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
        hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
      ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
      ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
      (eqToIso ((by rw [Nat.sub_add_cancel hkn.le]
                    exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
        𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom := by
    rw [Spider.merge0n_top_eq (K := K) (q := q) (n := n) (n - k) k (by omega) hk (by omega)]
    simp only [← MonoidalCategory.comp_whiskerRight_assoc, eqToIso.hom, eqToHom_trans]
  have hpre :
      ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom) =
      ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).inv ≫
        ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
          (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
          ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n))) ≫
      (λ_ (𝟙_ (Spider K q n))).hom := by
    rw [hm']
    have hgen : ∀ {A B C D : Spider K q n} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D)
        (t : D ⟶ 𝟙_ (Spider K q n)) (l : C ⟶ 𝟙_ (Spider K q n)),
        c ≫ t = l → (a ≫ (b ≫ c)) ≫ t = (a ≫ b) ≫ l := fun a b c t l hct ↦ by
      rw [← hct]; simp only [Category.assoc]
    have hsplit : ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
          (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
          ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
          (eqToIso ((by rw [Nat.sub_add_cancel hkn.le]
                        exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom) ▷
            𝟙_ (Spider K q n)) =
        ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
          (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
          ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
          ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n)) ≫
        ((eqToIso ((by rw [Nat.sub_add_cancel hkn.le]
                       exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
          𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
          𝟙_ (Spider K q n)) := by
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    exact (congrArg (fun x ↦ ((α_ _ _ _).inv ≫ x) ≫ _) hsplit).trans
      (hgen _ _ _ _ _ (elimTop_cast_cancel (Nat.sub_add_cancel hkn.le)))
  refine hpre.trans ?_
  have hstep :
      (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
        (𝟙_ (Spider K q n))).inv ≫
      (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ▷ 𝟙_ (Spider K q n)) =
      ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (α_ (Spider.up K q n (n - k) (by omega) (by omega)) (Spider.up K q n k hk hkn)
        (𝟙_ (Spider K q n))).inv := by
    rw [← MonoidalCategory.tensorHom_id, associator_inv_naturality]
  have hstep2 :
      (α_ (Spider.up K q n (n - k) (by omega) (by omega)) (Spider.up K q n k hk hkn)
        (𝟙_ (Spider K q n))).inv ≫
      ((Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom) ▷ Spider.up K q n k hk hkn ▷ 𝟙_ (Spider K q n)) =
      ((Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom) ⊗ₘ 𝟙 (Spider.up K q n k hk hkn ⊗ 𝟙_ (Spider K q n))) ≫
      (α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn)
        (𝟙_ (Spider K q n))).inv := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      ← associator_inv_naturality, MonoidalCategory.id_tensorHom_id]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (α_ _ _ _).inv, hstep, Category.assoc]
  rw [← Category.assoc (α_ _ _ _).inv, ← Category.assoc ((α_ _ _ _).inv ≫ _),
    Category.assoc (α_ _ _ _).inv,
    ← MonoidalCategory.comp_whiskerRight (Spider.tagUpL K q n (n - k) _ _ ▷ _),
    ← MonoidalCategory.comp_whiskerRight (Spider.tagUpL K q n (n - k) _ _),
    hstep2, Category.assoc]
  rw [← Category.assoc ((eqToIso _).hom ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id]

private theorem isLadderable_ev_up {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n (upWeight [Strand.down k hk hkn, Strand.up k hk hkn]) (upWeight [])
      ((spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) ≫
        (spiderUpIso hq []).hom) := by
  let u : Fin 2 → ℕ := finCons (n - k) (finCons k Fin.elim0)
  have hu_eq : upWeight [Strand.down k hk hkn, Strand.up k hk hkn] = u :=
    upWeight_pair_eq (Strand.down k hk hkn) (Strand.up k hk hkn)
  have hcomp := (isLadderable_merge_two (K := K) (q := q) (n := n) (n - k) k (by omega)).comp
    (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => dsimp only [finCons]; omega
      | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun i ↦ Fin.elim0 i)
    (isLadderable_elimTop_zero (K := K) (q := q) (n := n) (Nat.sub_add_cancel hkn.le) (by omega))
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
    (l' := upWeight ([] : List (Strand n))) rfl rfl
    (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ Fin.elim0 i) hcomp
  have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
      (((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom)) ≫
      (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
      ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) ≫
      (spiderUpIso hq []).hom =
      (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
        Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom) ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  exact (hL.trans (((isLadderable_ev_up_mid hk hkn).trans
    (congrArg (_ ≫ ·) (spider_eval_up_eq hk hkn).symm)).trans hR.symm)) ▸ hcast

private theorem isLadderable_ev_down_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (((-1 : K) ^ (k * (n - k))) •
      ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
    ((eqToIso ((by rw [Nat.add_sub_of_le hkn.le]
                   exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
      Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷ 𝟙_ (Spider K q n)) =
    ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
      (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
        Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
    (((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷ Spider.down K q n k hk hkn) ≫
      ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ) := by
  have hassoc := spider_associator_unit_inv_conj (K := K) (q := q)
    (s₁ := Strand.up k hk hkn) (s₂ := Strand.up (n - k) (by omega) (by omega))
    (Spider.strandObj_up_eq k hk hkn)
    (Spider.strandObj_up_eq (n - k) (by omega) (by omega))
  have hstep :
      ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n)))) ≫
      (Spider.up K q n k hk hkn ◁
        (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom)) =
      (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
        (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
          Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) := by
    have h1 := whiskerLeft_eq_tensor_unit (K := K) (q := q) (X := Spider.up K q n k hk hkn)
      (s₁ := Strand.up (n - k) (by omega) (by omega)) (s₂ := Strand.down k hk hkn)
      (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom)
    have hgen : ∀ {A B C D E : Spider K q n} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E)
        (k1 : B ⊗ D ⟶ B ⊗ E), k1 = 𝟙 B ⊗ₘ h → (f ⊗ₘ g) ≫ k1 = f ⊗ₘ (g ≫ h) := by
      intro _ _ _ _ _ f g h k1 hk1
      rw [hk1, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    exact (hgen _ _ _ _ h1).trans (congrArg (_ ⊗ₘ ·)
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg₂ (· ⊗ₘ ·) rfl (Category.id_comp _))))
  have hgen_ev : ∀ {A B C D E : Spider K q n} (c : K) (a : A ⟶ B) (b : B ⟶ C)
      (m : C ⟶ D) (t : D ⟶ E) (r : B ⟶ E),
      c • (b ≫ m ≫ t) = r → (c • ((a ≫ b) ≫ m)) ≫ t = a ≫ r := fun c a b m t r hr ↦ by
    rw [← hr, Linear.smul_comp, Linear.comp_smul]; simp only [Category.assoc]
  have hrhs_eq : ((-1 : K) ^ (k * (n - k))) •
      ((((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
          (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ▷
        𝟙_ (Spider K q n)) ≫
      (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
      ((eqToIso ((by rw [Nat.add_sub_of_le hkn.le]
                     exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
        Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
        𝟙_ (Spider K q n))) =
      (Spider.up K q n k hk hkn ◁
        (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom)) ≫
      ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷ Spider.down K q n k hk hkn) ≫
      ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight,
      ← Spider.eval_down_eq_merge0n (K := K) (q := q) (n := n) k hk hkn]
    exact spider_whiskerRight_unit_20 (K := K) (q := q)
      (s₁ := Strand.up k hk hkn) (s₂ := Strand.up (n - k) (by omega) (by omega)) _
  rw [hassoc]
  exact (hgen_ev _ _ _ _ _ _ hrhs_eq).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hstep))

private theorem isLadderable_ev_down {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n (upWeight [Strand.up k hk hkn, Strand.down k hk hkn]) (upWeight [])
      ((spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) ≫
        (spiderUpIso hq []).hom) := by
  let u : Fin 2 → ℕ := finCons k (finCons (n - k) Fin.elim0)
  have hu_eq : upWeight [Strand.up k hk hkn, Strand.down k hk hkn] = u :=
    upWeight_pair_eq (Strand.up k hk hkn) (Strand.down k hk hkn)
  have hbase := (isLadderable_merge_two (K := K) (q := q) (n := n) k (n - k) (by omega)).smul
    ((-1 : K) ^ (k * (n - k)))
  have hcomp := hbase.comp
    (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => dsimp only [finCons]; omega
      | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun i ↦ Fin.elim0 i)
    (isLadderable_elimTop_zero (K := K) (q := q) (n := n) (Nat.add_sub_of_le hkn.le) (by omega))
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
    (l' := upWeight ([] : List (Strand n))) rfl rfl
    (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ Fin.elim0 i) hcomp
  have hev_eq : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) =
      ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷ Spider.down K q n k hk hkn) ≫
      ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ :=
    (spider_eval_singleton (K := K) (q := q) ⟨k, hk, hkn, .down⟩).trans
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm))
  have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
      ((((-1 : K) ^ (k * (n - k))) •
        ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
            (𝟙_ (Spider K q n))).inv ≫
          (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.add_sub_of_le hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom)) ≫
      (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
      (((-1 : K) ^ (k * (n - k))) •
        ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
            (𝟙_ (Spider K q n))).inv ≫
          (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
      ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.add_sub_of_le hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) ≫
      (spiderUpIso hq []).hom =
      ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
        (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
          Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  exact (hL.trans (((congrArg (_ ≫ ·)
      (elimTop_cast_eq_whisker_only (Nat.add_sub_of_le hkn.le))).trans
    (isLadderable_ev_down_mid hk hkn)).trans
    ((congrArg (_ ≫ ·) hev_eq.symm).trans hR.symm))) ▸ hcast

/-- The cap (`ev`) web generator, conjugated by `spiderUpIso`, is ladderable. -/
theorem isLadderable_ev {n : ℕ} (hq : IsGenericQuantumParameter q) (s : Strand n) :
    IsLadderable K q n (upWeight [s.dual, s]) (upWeight [])
      ((spiderUpIso hq [s.dual, s]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.ev s)))) ≫
        (spiderUpIso hq []).hom) := by
  rcases s with ⟨k, hk, hkn, d⟩
  cases d with
  | up => exact isLadderable_ev_up hq hk hkn
  | down => exact isLadderable_ev_down hq hk hkn

private theorem isLadderable_coev_up_core {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (eqToIso ((by rw [Nat.add_sub_of_le hkn.le]
                  exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
      𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ≫
    (((-1 : K) ^ (k * (n - k))) • Spider.split0n K q n k (n - k) (by omega)) ≫
    ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
      (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom) =
    η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
    (Spider.up K q n k hk hkn ◁
      ((eqToIso (Spider.up_rightDual k hk hkn)).hom ≫ Spider.tagDownR K q n k hk hkn)) := by
  have hsgn2 : ((-1 : K) ^ (k * (n - k))) * ((-1 : K) ^ (k * (n - k))) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [Spider.split0n_top_eq (K := K) (q := q) (n := n) k (n - k) hk (by omega) (by omega),
    Spider.switch_down (K := K) (q := q) (n := n) k hk hkn]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
    smul_smul, hsgn2, one_smul, Category.assoc]
  rw [← Category.assoc (eqToIso _).hom (eqToIso _).hom, eqToIso.hom, eqToIso.hom,
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hcancel :
      ((eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n) k hk hkn).symm).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n)
          (n - k) (by omega) (by omega)).symm).hom) ≫
      ((eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n) k hk hkn)).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n)
          (n - k) (by omega) (by omega))).hom) = 𝟙 _ := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans,
      eqToHom_refl, MonoidalCategory.id_tensorHom_id]
  rw [hcancel, Category.comp_id]
  have htriv : (eqToIso (spider_up_eq_of_eq (K := K) (q := q) (n := n)
      (rfl : n - k = n - k) (by omega) (by omega) (by omega) (by omega))).hom = 𝟙 _ := by simp
  rw [htriv, Category.comp_id]

private theorem isLadderable_coev_up_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((eqToIso ((by rw [Nat.add_sub_of_le hkn.le]
                   exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
      𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷ 𝟙_ (Spider K q n)) ≫
      (((-1 : K) ^ (k * (n - k))) •
        ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
            (𝟙_ (Spider K q n))).hom)) =
    (η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
      (Spider.up K q n k hk hkn ◁ (eqToIso (Spider.up_rightDual k hk hkn)).hom)) ≫
    ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
      ((Spider.tagDownR K q n k hk hkn ≫
        (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
        𝟙 (𝟙_ (Spider K q n)))) := by
  have hassoc_eq := spider_associator_unit_hom_conj (K := K) (q := q)
    (s₁ := Strand.up k hk hkn) (s₂ := Strand.up (n - k) (by omega) (by omega))
    (Spider.strandObj_up_eq k hk hkn)
    (Spider.strandObj_up_eq (n - k) (by omega) (by omega))
  have hcore_wh :
      ((eqToIso ((by rw [Nat.add_sub_of_le hkn.le]
                     exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
        𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷ 𝟙_ (Spider K q n)) ≫
      (((-1 : K) ^ (k * (n - k))) •
        (Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n))) ≫
      (((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom) ▷ 𝟙_ (Spider K q n)) =
      η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
      (Spider.up K q n k hk hkn ◁
        ((eqToIso (Spider.up_rightDual k hk hkn)).hom ≫ Spider.tagDownR K q n k hk hkn)) := by
    have hwh := (congrArg (· ▷ 𝟙_ (Spider K q n)) (isLadderable_coev_up_core hk hkn)).trans
      (spider_whiskerRight_unit_02 (K := K) (q := q)
        (t₁ := Strand.up k hk hkn) (t₂ := Strand.up (n - k) (by omega) (by omega)) _)
    simpa only [MonoidalCategory.comp_whiskerRight, MonoidalLinear.smul_whiskerRight] using hwh
  have hgen_co : ∀ {A B C D E : Spider K q n} (c : K)
      (t : A ⟶ B) (s : B ⟶ C) (a : C ⟶ D) (b : D ⟶ E) (r : A ⟶ D),
      t ≫ (c • s) ≫ a = r → t ≫ (c • (s ≫ (a ≫ b))) = r ≫ b := by
    intro _ _ _ _ _ c t s a b r hr
    rw [← hr]; simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [hassoc_eq]
  refine (hgen_co _ _ _ _ _ _ hcore_wh).trans ?_
  have hmid2 :
      (Spider.up K q n k hk hkn ◁ Spider.tagDownR K q n k hk hkn) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n)))) =
      (eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
        ((Spider.tagDownR K q n k hk hkn ≫
          (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
          𝟙 (𝟙_ (Spider K q n))) := by
    have h1' := whiskerLeft_eq_tensor_unit (K := K) (q := q) (X := Spider.up K q n k hk hkn)
      (s₁ := Strand.down k hk hkn) (s₂ := Strand.up (n - k) (by omega) (by omega))
      (Spider.tagDownR K q n k hk hkn)
    have hgen_t : ∀ {A B C D E : Spider K q n} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E)
        (k1 : A ⊗ C ⟶ A ⊗ D), k1 = 𝟙 A ⊗ₘ g → k1 ≫ (f ⊗ₘ h) = f ⊗ₘ (g ≫ h) := by
      intro _ _ _ _ _ f g h k1 hk1
      rw [hk1, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    exact (hgen_t _ _ _ _ h1').trans (congrArg (_ ⊗ₘ ·)
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg₂ (· ⊗ₘ ·) rfl (Category.id_comp _))))
  have hgen_r : ∀ {A B C D E : Spider K q n}
      (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (e : C ⟶ E),
      c ≫ d = e → (a ≫ (b ≫ c)) ≫ d = (a ≫ b) ≫ e := fun a b c d e hcd ↦ by
    rw [← hcd]; simp only [Category.assoc]
  exact (congrArg (fun x ↦ (η_ _ _ ≫ x) ≫ _)
    (MonoidalCategory.whiskerLeft_comp _ _ _)).trans (hgen_r _ _ _ _ _ hmid2)

private theorem isLadderable_coev_up {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n (upWeight []) (upWeight [Strand.up k hk hkn, Strand.down k hk hkn])
      ((spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) ≫
        (spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).hom) := by
  let u : Fin 2 → ℕ := finCons k (finCons (n - k) Fin.elim0)
  have hu_eq : upWeight [Strand.up k hk hkn, Strand.down k hk hkn] = u :=
    upWeight_pair_eq (Strand.up k hk hkn) (Strand.down k hk hkn)
  have hcomp := (isLadderable_introTop_zero (K := K) (q := q) (n := n)
      (Nat.add_sub_of_le hkn.le) (by omega)).comp (fun i ↦ Fin.elim0 i)
    (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => dsimp only [finCons]; omega
      | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
    ((isLadderable_split_two (K := K) (q := q) (n := n) k (n - k) (by omega)).smul
      ((-1 : K) ^ (k * (n - k))))
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
    (k' := upWeight ([] : List (Strand n))) rfl rfl
    (fun i ↦ Fin.elim0 i) (fun i ↦ congrFun hu_eq.symm i) hcomp
  have hcoev_eq : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) =
      η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
      (Spider.up K q n k hk hkn ◁ (eqToIso (Spider.up_rightDual k hk hkn)).hom) :=
    (spider_coeval_singleton (K := K) (q := q) ⟨k, hk, hkn, .up⟩).trans
      ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))
  have hL : (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).inv ≫
      (((elimTopIso K q n Fin.elim0).inv ≫
        (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.add_sub_of_le hkn.le).symm)).hom) ≫
        (((-1 : K) ^ (k * (n - k))) •
          ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
              (𝟙_ (Spider K q n))).hom))) ≫
      (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
      ((elimTopIso K q n Fin.elim0).inv ≫
        (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.add_sub_of_le hkn.le).symm)).hom) ≫
        (((-1 : K) ^ (k * (n - k))) •
          ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
              (𝟙_ (Spider K q n))).hom)) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq []).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) ≫
      (spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).hom =
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
        ((Spider.tagDownR K q n k hk hkn ≫
          (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
          𝟙 (𝟙_ (Spider K q n)))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
    exact Category.id_comp _
  exact (hL.trans (((congrArg (· ≫ _) (introTop_cast_eq_whisker (Nat.add_sub_of_le hkn.le))).trans
    (isLadderable_coev_up_mid hk hkn)).trans ((congrArg (· ≫ _) hcoev_eq.symm).trans hR.symm))) ▸
    hcast

private theorem isLadderable_coev_down_step {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ) ≫
    (Spider.up K q n (n - k) (by omega) (by omega) ◁
      (eqToIso (Spider.down_rightDual k hk hkn)).hom) ≫
    ((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
      ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) =
    (Spider.down K q n k hk hkn ◁ (eqToIso (Spider.down_rightDual k hk hkn)).hom) ≫
    ((Spider.tagDownR K q n k hk hkn ≫
      (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
      ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
  have h2 : Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ =
      Spider.tagDownR K q n k hk hkn ⊗ₘ 𝟙 ((Spider.down K q n k hk hkn)ᘁ ⊗ 𝟙_ (Spider K q n)) :=
    ((MonoidalCategory.tensorHom_id _ _).symm.trans
      (congrArg (Spider.tagDownR K q n k hk hkn ⊗ₘ ·)
        ((spider_whiskerRight_unit_11 (K := K) (q := q)
          (s := Strand.up k hk hkn) (t := Strand.up k hk hkn)
          (𝟙 (Spider.down K q n k hk hkn)ᘁ)).symm.trans
          (MonoidalCategory.tensorHom_id _ _).symm))).trans
      (congrArg (Spider.tagDownR K q n k hk hkn ⊗ₘ ·) (MonoidalCategory.id_tensorHom_id _ _))
  have hgen_sw : ∀ {A B C D E F : Spider K q n}
      (f : A ⟶ B) (g : C ⟶ D) (p : B ⟶ E) (r : D ⟶ F)
      (k1 : A ⊗ C ⟶ B ⊗ C) (k2 : B ⊗ C ⟶ B ⊗ D) (k3 : A ⊗ C ⟶ A ⊗ D),
      k1 = f ⊗ₘ 𝟙 C → k2 = 𝟙 B ⊗ₘ g → k3 = 𝟙 A ⊗ₘ g →
      k1 ≫ k2 ≫ (p ⊗ₘ r) = k3 ≫ ((f ≫ p) ⊗ₘ r) := by
    intro _ _ _ _ _ _ f g p r k1 k2 k3 hk1 hk2 hk3
    rw [hk1, hk2, hk3]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  exact hgen_sw (Spider.tagDownR K q n k hk hkn)
    ((eqToIso (Spider.down_rightDual k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))
    (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom
    ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))
    _ _ _ h2
    (whiskerLeft_eq_tensor_unit (s₁ := Strand.up k hk hkn) (s₂ := Strand.up k hk hkn) _)
    (whiskerLeft_eq_tensor_unit (s₁ := Strand.up k hk hkn) (s₂ := Strand.up k hk hkn) _)

private theorem isLadderable_coev_down_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((eqToIso ((by rw [Nat.sub_add_cancel hkn.le]
                   exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
      𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷ 𝟙_ (Spider K q n)) ≫
      (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
      (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
        (𝟙_ (Spider K q n))).hom =
    (η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
      (Spider.down K q n k hk hkn ◁ (eqToIso (Spider.down_rightDual k hk hkn)).hom)) ≫
    ((Spider.tagDownR K q n k hk hkn ≫
      (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
      ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
  have hassoc_eq := spider_associator_unit_hom_conj (K := K) (q := q)
    (s₁ := Strand.up (n - k) (by omega) (by omega)) (s₂ := Strand.up k hk hkn)
    (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega))
    (Spider.strandObj_up_eq k hk hkn)
  have hcore_wh :
      ((eqToIso ((by rw [Nat.sub_add_cancel hkn.le]
                     exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
        𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷ 𝟙_ (Spider K q n)) ≫
      (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
      (((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ▷ 𝟙_ (Spider K q n)) =
      η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
      (Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ) ≫
      (Spider.up K q n (n - k) (by omega) (by omega) ◁
        (eqToIso (Spider.down_rightDual k hk hkn)).hom) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
      ← Spider.coeval_down_eq_split0n (K := K) (q := q) (n := n) k hk hkn]
    exact spider_whiskerRight_unit_02 (K := K) (q := q)
      (t₁ := Strand.up (n - k) (by omega) (by omega)) (t₂ := Strand.up k hk hkn) _
  have hgen_co : ∀ {A B C D E : Spider K q n}
      (t : A ⟶ B) (s : B ⟶ C) (a : C ⟶ D) (b : D ⟶ E) (r : A ⟶ D),
      t ≫ s ≫ a = r → t ≫ s ≫ (a ≫ b) = r ≫ b := fun t s a b r hr ↦ by
    rw [← hr]; simp only [Category.assoc]
  have hgen_r : ∀ {A B C D E F : Spider K q n}
      (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (b' : B ⟶ F) (d' : F ⟶ E),
      b ≫ c ≫ d = b' ≫ d' → (a ≫ b ≫ c) ≫ d = (a ≫ b') ≫ d' := by
    intro _ _ _ _ _ _ a b c d b' d' h
    calc (a ≫ b ≫ c) ≫ d = a ≫ (b ≫ c ≫ d) := by simp only [Category.assoc]
      _ = a ≫ (b' ≫ d') := by rw [h]
      _ = (a ≫ b') ≫ d' := by simp only [Category.assoc]
  rw [hassoc_eq]
  exact (hgen_co _ _ _ _ _ hcore_wh).trans (hgen_r _ _ _ _ _ _ (isLadderable_coev_down_step hk hkn))

private theorem isLadderable_coev_down {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n (upWeight []) (upWeight [Strand.down k hk hkn, Strand.up k hk hkn])
      ((spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) ≫
        (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).hom) := by
  let u : Fin 2 → ℕ := finCons (n - k) (finCons k Fin.elim0)
  have hu_eq : upWeight [Strand.down k hk hkn, Strand.up k hk hkn] = u :=
    upWeight_pair_eq (Strand.down k hk hkn) (Strand.up k hk hkn)
  have hcomp := (isLadderable_introTop_zero (K := K) (q := q) (n := n)
      (Nat.sub_add_cancel hkn.le) (by omega)).comp (fun i ↦ Fin.elim0 i)
    (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero => dsimp only [finCons]; omega
      | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
    (isLadderable_split_two (K := K) (q := q) (n := n) (n - k) k (by omega))
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
    (k' := upWeight ([] : List (Strand n))) rfl rfl
    (fun i ↦ Fin.elim0 i) (fun i ↦ congrFun hu_eq.symm i) hcomp
  have hcoev_eq : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) =
      η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
      (Spider.down K q n k hk hkn ◁ (eqToIso (Spider.down_rightDual k hk hkn)).hom) :=
    (spider_coeval_singleton (K := K) (q := q) ⟨k, hk, hkn, .down⟩).trans
      ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))
  have hL : (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).inv ≫
      (((elimTopIso K q n Fin.elim0).inv ≫
        (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.sub_add_cancel hkn.le).symm)).hom) ≫
        (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).hom) ≫
      (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
      ((elimTopIso K q n Fin.elim0).inv ≫
        (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
          (Nat.sub_add_cancel hkn.le).symm)).hom) ≫
        (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
          (𝟙_ (Spider K q n))).hom :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq []).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) ≫
      (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).hom =
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) ≫
      ((Spider.tagDownR K q n k hk hkn ≫
        (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
    exact Category.id_comp _
  exact (hL.trans (((congrArg (· ≫ _) (introTop_cast_eq_whisker (Nat.sub_add_cancel hkn.le))).trans
    (isLadderable_coev_down_mid hk hkn)).trans ((congrArg (· ≫ _) hcoev_eq.symm).trans hR.symm))) ▸
    hcast

/-- The cup (`coev`) web generator, conjugated by `spiderUpIso`, is ladderable. -/
theorem isLadderable_coev {n : ℕ} (hq : IsGenericQuantumParameter q) (s : Strand n) :
    IsLadderable K q n (upWeight []) (upWeight [s, s.dual])
      ((spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.coev s)))) ≫
        (spiderUpIso hq [s, s.dual]).hom) := by
  rcases s with ⟨k, hk, hkn, d⟩
  cases d with
  | up => exact isLadderable_coev_up hq hk hkn
  | down => exact isLadderable_coev_down hq hk hkn

end LadderableDual

end Papers.arxiv_1210_6437

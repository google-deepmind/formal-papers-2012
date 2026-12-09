/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableHelpers

/-!
# Ladderability of Elementary Web Generators

Proves `isLadderable_webGen` showing that all six elementary web generators (`merge`, `split`,
`tagUpL`, `tagDownL`, `ev`, `coev`) conjugated by `spiderUpIso` are `IsLadderable`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LadderableGen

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
    η_ (⟨[s]⟩ : StrictSpider K n) ⟨[s]⟩ᘁ = StrictSpider.mkHom (.gen (.coev s)) := by
  exact exactPairing_coevaluation_unique (X := (⟨[s]⟩ : StrictSpider K n)) (Y := ⟨[s.dual]⟩)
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

private theorem isLadderable_ev {n : ℕ} (hq : IsGenericQuantumParameter q) (s : Strand n) :
    IsLadderable K q n (upWeight [s.dual, s]) (upWeight [])
      ((spiderUpIso hq [s.dual, s]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.ev s)))) ≫
        (spiderUpIso hq []).hom) := by
  rcases s with ⟨k, hk, hkn, d⟩
  cases d with
  | up =>
    let u : Fin 2 → ℕ := finCons (n - k) (finCons k Fin.elim0)
    have hu_eq : upWeight [Strand.down k hk hkn, Strand.up k hk hkn] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have hbase := isLadderable_merge_two (K := K) (q := q) (n := n) (n - k) k (by omega)
    have htop_elim := isLadderable_elimTop_zero (K := K) (q := q) (n := n)
      (Nat.sub_add_cancel hkn.le) (by omega)
    have hcomp := hbase.comp
      (fun ⟨i, hi⟩ ↦ by
        cases i with
        | zero => dsimp only [finCons]; omega
        | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun i ↦ Fin.elim0 i) htop_elim
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
      (l' := upWeight ([] : List (Strand n))) rfl rfl
      (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ Fin.elim0 i) hcomp
    have heq : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
        (((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
            (𝟙_ (Spider K q n))).inv ≫
          (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
        ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.sub_add_cancel hkn.le))).hom ≫
          (elimTopIso K q n Fin.elim0).hom)) ≫
        (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
        (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) ≫
        (spiderUpIso hq []).hom := by
      have hm := Spider.merge0n_top_eq (K := K) (q := q) (n := n)
        (n - k) k (by omega) hk (by omega)
      have htop_cast :
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom =
          ((eqToIso ((by
            rw [Nat.sub_add_cancel hkn.le]
            exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
            Spider.strandObj K q n ((n - k) + k) .up = 𝟙_ (Spider K q n))).hom ▷
            𝟙_ (Spider K q n)) ≫ (λ_ (𝟙_ (Spider K q n))).hom := by
        have hgen : ∀ (a : ℕ) (ha : a = n),
            (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha)).hom ≫
            (elimTopIso K q n Fin.elim0).hom =
            ((eqToIso ((by rw [ha]; exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
              Spider.strandObj K q n a .up = 𝟙_ (Spider K q n))).hom ▷ 𝟙_ (Spider K q n)) ≫
              (λ_ (𝟙_ (Spider K q n))).hom := by
          intro a ha; subst ha
          simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
          exact congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)
        exact hgen ((n - k) + k) (Nat.sub_add_cancel hkn.le)
      have htop_cancel :
          ((eqToIso ((by
            rw [Nat.sub_add_cancel hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
            𝟙_ (Spider K q n)) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.sub_add_cancel hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom) = (λ_ (𝟙_ (Spider K q n))).hom := by
        have hgen : ∀ {A : Spider K q n} (h : A = 𝟙_ (Spider K q n)),
            ((eqToIso h.symm).hom ▷ 𝟙_ (Spider K q n)) ≫
            ((eqToIso h).hom ▷ 𝟙_ (Spider K q n)) ≫ (λ_ (𝟙_ (Spider K q n))).hom =
            (λ_ (𝟙_ (Spider K q n))).hom := by
          intro A h; subst h; simp
        exact (congrArg (_ ≫ ·) htop_cast).trans
          (hgen (by rw [Nat.sub_add_cancel hkn.le]
                    exact Spider.strandObj_top (K := K) (q := q) (n := n)))
      have hev_eq : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) =
          (α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn)
            (𝟙_ (Spider K q n))).inv ≫
          (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷
            Spider.up K q n k hk hkn) ≫
            ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n) ≫
          (λ_ (𝟙_ (Spider K q n))).hom := by
        have hgen : (toSpider K q n).map ((toFreeSpider K n).map
              (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) =
            ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷
              Spider.up K q n k hk hkn) ≫
            ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ :=
          (spider_eval_singleton (K := K) (q := q) ⟨k, hk, hkn, .up⟩).trans
            ((Category.id_comp _).symm.trans
              (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm))
        have hru : (α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn)
              (𝟙_ (Spider K q n))).inv = 𝟙 _ := by
          change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
          exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
            ((toSpider K q n).map_id _)
        have hlu : (λ_ (𝟙_ (Spider K q n))).hom = 𝟙 _ := by
          change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
          exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
            ((toSpider K q n).map_id _)
        have hwh := spider_whiskerRight_unit_20 (K := K) (q := q)
          (s₁ := Strand.down k hk hkn) (s₂ := Strand.up k hk hkn)
          (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷
            Spider.up K q n k hk hkn) ≫
            ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ)
        have hstep0 : ∀ {X Y : Spider K q n} (a : X ⟶ X) (b : Y ⟶ Y) (f g : X ⟶ Y),
            a = 𝟙 X → b = 𝟙 Y → g = f → f = a ≫ g ≫ b := fun a b f g ha hb hg ↦ by
          rw [ha, hb, hg, Category.id_comp, Category.comp_id]
        exact hgen.trans (hstep0 (X := (toSpider K q n).obj
          (FreeSpider.ofList K n [Strand.down k hk hkn, Strand.up k hk hkn]))
          (Y := 𝟙_ (Spider K q n)) _ _ _ _ hru hlu hwh)
      have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
          (((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.sub_add_cancel hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom)) ≫
          (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
          ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.sub_add_cancel hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom) :=
        (Category.id_comp _).trans (Category.comp_id _)
      have hR : (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) ≫
          (spiderUpIso hq []).hom =
          (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
            Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom) ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .up⟩)))) := by
        rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        exact congrArg (_ ≫ ·) (Category.comp_id _)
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
      have hmid_core :
          ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
              (𝟙_ (Spider K q n))).inv ≫
            ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
                (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
              (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
              ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
              ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
              ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷
                𝟙_ (Spider K q n))) ≫
          (λ_ (𝟙_ (Spider K q n))).hom =
          (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
            Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom) ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          ((α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn)
            (𝟙_ (Spider K q n))).inv ≫
          (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷
            Spider.up K q n k hk hkn) ≫
            ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n) ≫
          (λ_ (𝟙_ (Spider K q n))).hom) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← Category.assoc (α_ _ _ _).inv, hstep, Category.assoc]
        rw [← Category.assoc (α_ _ _ _).inv,
          ← Category.assoc ((α_ _ _ _).inv ≫ _),
          Category.assoc (α_ _ _ _).inv,
          ← MonoidalCategory.comp_whiskerRight (Spider.tagUpL K q n (n - k) _ _ ▷ _),
          ← MonoidalCategory.comp_whiskerRight (Spider.tagUpL K q n (n - k) _ _),
          hstep2, Category.assoc]
        rw [← Category.assoc ((eqToIso _).hom ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom,
          Category.comp_id]
      have hmid : ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.sub_add_cancel hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom) =
          (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
            Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom) ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          ((α_ (Spider.down K q n k hk hkn) (Spider.up K q n k hk hkn)
            (𝟙_ (Spider K q n))).inv ≫
          (((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷
            Spider.up K q n k hk hkn) ≫
            ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷ 𝟙_ (Spider K q n) ≫
          (λ_ (𝟙_ (Spider K q n))).hom) := by
        have hpre :
            ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
                (𝟙_ (Spider K q n))).inv ≫
              (Spider.merge0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n))) ≫
            ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
                (Nat.sub_add_cancel hkn.le))).hom ≫
              (elimTopIso K q n Fin.elim0).hom) =
            ((α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
                (𝟙_ (Spider K q n))).inv ≫
              ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
                  (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
                (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
                ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                  hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
                ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
                ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷
                  𝟙_ (Spider K q n))) ≫
            (λ_ (𝟙_ (Spider K q n))).hom := by
          have hm' : Spider.merge0n K q n (n - k) k (by omega) =
              ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
                (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
              (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
              ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
              ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
              ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
              (eqToIso ((by
                rw [Nat.sub_add_cancel hkn.le]
                exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
                𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom := by
            rw [hm]
            simp only [← MonoidalCategory.comp_whiskerRight_assoc, eqToIso_hom_comp]
          have h1 := congrArg (fun x ↦ ((α_ (Spider.strandObj K q n (n - k) .up)
              (Spider.strandObj K q n k .up) (𝟙_ (Spider K q n))).inv ≫
              (x ▷ 𝟙_ (Spider K q n))) ≫
              ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
                (Nat.sub_add_cancel hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom)) hm'
          refine h1.trans ?_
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
                (eqToIso ((by
                  rw [Nat.sub_add_cancel hkn.le]
                  exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
                  𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom) ▷
                  𝟙_ (Spider K q n)) =
              ((((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
                  (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ≫
                (Spider.tagUpL K q n (n - k) (by omega) (by omega) ▷ Spider.up K q n k hk hkn) ≫
                ((eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                  hk hkn)).hom ▷ Spider.up K q n k hk hkn) ≫
                ((eqToIso (Spider.up_rightDual k hk hkn).symm).hom ▷ Spider.up K q n k hk hkn) ≫
                ε_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ) ▷
                  𝟙_ (Spider K q n)) ≫
              ((eqToIso ((by
                rw [Nat.sub_add_cancel hkn.le]
                exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
                𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
                𝟙_ (Spider K q n)) := by
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          exact (congrArg (fun x ↦ ((α_ _ _ _).inv ≫ x) ≫ _) hsplit).trans
            (hgen _ _ _ _ _ htop_cancel)
        exact hpre.trans hmid_core
      exact hL.trans ((hmid.trans (congrArg (_ ≫ ·) hev_eq.symm)).trans hR.symm)
    exact heq ▸ hcast
  | down =>
    let u : Fin 2 → ℕ := finCons k (finCons (n - k) Fin.elim0)
    have hu_eq : upWeight [Strand.up k hk hkn, Strand.down k hk hkn] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have hbase := (isLadderable_merge_two (K := K) (q := q) (n := n) k (n - k) (by omega)).smul
      ((-1 : K) ^ (k * (n - k)))
    have htop_elim := isLadderable_elimTop_zero (K := K) (q := q) (n := n)
      (Nat.add_sub_of_le hkn.le) (by omega)
    have hcomp := hbase.comp
      (fun ⟨i, hi⟩ ↦ by
        cases i with
        | zero => dsimp only [finCons]; omega
        | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun i ↦ Fin.elim0 i) htop_elim
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
      (l' := upWeight ([] : List (Strand n))) rfl rfl
      (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ Fin.elim0 i) hcomp
    have heq : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
        ((((-1 : K) ^ (k * (n - k))) •
          ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
        ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.add_sub_of_le hkn.le))).hom ≫
          (elimTopIso K q n Fin.elim0).hom)) ≫
        (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
        (spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) ≫
        (spiderUpIso hq []).hom := by
      have hm := Spider.eval_down_eq_merge0n (K := K) (q := q) (n := n) k hk hkn
      have hev_eq : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.ev ⟨k, hk, hkn, .down⟩)))) =
          ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷
            Spider.down K q n k hk hkn) ≫
          ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ :=
        (spider_eval_singleton (K := K) (q := q) ⟨k, hk, hkn, .down⟩).trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _).symm))
      have htop_eq :
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.add_sub_of_le hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom =
          ((eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
            Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
            𝟙_ (Spider K q n)) ≫ (λ_ (𝟙_ (Spider K q n))).hom := by
        have hgen : ∀ (a : ℕ) (ha : a = n),
            (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0)) ha)).hom ≫
            (elimTopIso K q n Fin.elim0).hom =
            ((eqToIso ((by rw [ha]; exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
              Spider.strandObj K q n a .up = 𝟙_ (Spider K q n))).hom ▷ 𝟙_ (Spider K q n)) ≫
              (λ_ (𝟙_ (Spider K q n))).hom := by
          intro a ha; subst ha
          simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
          exact congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ _)
        exact hgen (k + (n - k)) (Nat.add_sub_of_le hkn.le)
      have hlu : (λ_ (𝟙_ (Spider K q n))).hom = 𝟙 _ := by
        change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
        exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
          ((toSpider K q n).map_id _)
      have hassoc : (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
          (𝟙_ (Spider K q n))).inv =
          ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          (((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ▷
            𝟙_ (Spider K q n)) := by
        have h1 : (α_ (Spider.up K q n k hk hkn)
            (Spider.up K q n (n - k) (by omega) (by omega)) (𝟙_ (Spider K q n))).inv = 𝟙 _ := by
          change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
          exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
            ((toSpider K q n).map_id _)
        have hgen : ∀ {A B A' B' : Spider K q n} (hA : A' = A) (hB : B' = B),
            (α_ A' B' (𝟙_ (Spider K q n))).inv =
            ((eqToIso hA).hom ⊗ₘ ((eqToIso hB).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
            (α_ A B (𝟙_ (Spider K q n))).inv ≫
            (((eqToIso hA.symm).hom ⊗ₘ (eqToIso hB.symm).hom) ▷ 𝟙_ (Spider K q n)) := by
          intro A B A' B' hA hB; subst hA hB
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        have h2 := hgen (Spider.strandObj_up_eq k hk hkn)
          (Spider.strandObj_up_eq (n - k) (by omega) (by omega))
        exact h2.trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))
      have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
          ((((-1 : K) ^ (k * (n - k))) •
            ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
                (𝟙_ (Spider K q n))).inv ≫
              (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.add_sub_of_le hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom)) ≫
          (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).hom =
          (((-1 : K) ^ (k * (n - k))) •
            ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
                (𝟙_ (Spider K q n))).inv ≫
              (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
          ((eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              (Nat.add_sub_of_le hkn.le))).hom ≫
            (elimTopIso K q n Fin.elim0).hom) :=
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
        have hwh := spider_whiskerRight_unit_11 (K := K) (q := q)
          (s := Strand.up (n - k) (by omega) (by omega)) (t := Strand.down k hk hkn)
          (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom)
        have h1 : Spider.up K q n k hk hkn ◁
            (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
              (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                hk hkn)).hom) =
            𝟙 (Spider.up K q n k hk hkn) ⊗ₘ
              ((Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
                (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                  hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) :=
          (MonoidalCategory.id_tensorHom _ _).symm.trans
            (congrArg (𝟙 (Spider.up K q n k hk hkn) ⊗ₘ ·)
              (hwh.symm.trans (MonoidalCategory.tensorHom_id _ _).symm))
        have hgen : ∀ {A B C D E : Spider K q n} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E)
            (k1 : B ⊗ D ⟶ B ⊗ E), k1 = 𝟙 B ⊗ₘ h →
            (f ⊗ₘ g) ≫ k1 = f ⊗ₘ (g ≫ h) := fun f g h k1 hk1 ↦ by
          rw [hk1, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
        exact (hgen _ _ _ _ h1).trans (congrArg (_ ⊗ₘ ·)
          ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
            (congrArg₂ (· ⊗ₘ ·) rfl (Category.id_comp _))))
      have htop1 : (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.add_sub_of_le hkn.le))).hom ≫ (elimTopIso K q n Fin.elim0).hom =
          (eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
            Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
            𝟙_ (Spider K q n) :=
        htop_eq.trans ((congrArg (_ ≫ ·) hlu).trans (Category.comp_id _))
      have hmid :
          (((-1 : K) ^ (k * (n - k))) •
            ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
                (𝟙_ (Spider K q n))).inv ≫
              (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
          ((eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
            Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
            𝟙_ (Spider K q n)) =
          ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
            (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
              Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
              (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
          (((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷
            Spider.down K q n k hk hkn) ≫
            ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ) := by
        have hgen_ev : ∀ {A B C D E : Spider K q n} (c : K) (a : A ⟶ B) (b : B ⟶ C)
            (m : C ⟶ D) (t : D ⟶ E) (r : B ⟶ E),
            c • (b ≫ m ≫ t) = r → (c • ((a ≫ b) ≫ m)) ≫ t = a ≫ r := fun c a b m t r hr ↦ by
          rw [← hr, Linear.smul_comp, Linear.comp_smul]
          simp only [Category.assoc]
        have hrhs_eq : ((-1 : K) ^ (k * (n - k))) •
            ((((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
                (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ▷
              𝟙_ (Spider K q n)) ≫
            (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            ((eqToIso ((by
              rw [Nat.add_sub_of_le hkn.le]
              exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
              Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
              𝟙_ (Spider K q n))) =
            (Spider.up K q n k hk hkn ◁
              (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
                (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
                  hk hkn)).hom)) ≫
            ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷
              Spider.down K q n k hk hkn) ≫
            ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ := by
          rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
            ← MonoidalLinear.smul_whiskerRight, ← hm]
          exact spider_whiskerRight_unit_20 (K := K) (q := q)
            (s₁ := Strand.up k hk hkn) (s₂ := Strand.up (n - k) (by omega) (by omega)) _
        have h1 := congrArg (fun x ↦ (((-1 : K) ^ (k * (n - k))) •
            (x ≫ (Spider.merge0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)))) ≫
            ((eqToIso ((by
              rw [Nat.add_sub_of_le hkn.le]
              exact Spider.strandObj_top (K := K) (q := q) (n := n)) :
              Spider.strandObj K q n (k + (n - k)) .up = 𝟙_ (Spider K q n))).hom ▷
              𝟙_ (Spider K q n))) hassoc
        refine h1.trans ((hgen_ev _ _ _ _ _ _ hrhs_eq).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hstep)
      exact hL.trans (((congrArg (_ ≫ ·) htop1).trans hmid).trans
        ((congrArg (_ ≫ ·) hev_eq.symm).trans hR.symm))
    exact heq ▸ hcast

private theorem isLadderable_coev {n : ℕ} (hq : IsGenericQuantumParameter q) (s : Strand n) :
    IsLadderable K q n (upWeight []) (upWeight [s, s.dual])
      ((spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen (.coev s)))) ≫
        (spiderUpIso hq [s, s.dual]).hom) := by
  rcases s with ⟨k, hk, hkn, d⟩
  cases d with
  | up =>
    let u : Fin 2 → ℕ := finCons k (finCons (n - k) Fin.elim0)
    have hu_eq : upWeight [Strand.up k hk hkn, Strand.down k hk hkn] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have htop_intro := isLadderable_introTop_zero (K := K) (q := q) (n := n)
      (Nat.add_sub_of_le hkn.le) (by omega)
    have hbase := (isLadderable_split_two (K := K) (q := q) (n := n) k (n - k) (by omega)).smul
      ((-1 : K) ^ (k * (n - k)))
    have hcomp := htop_intro.comp (fun i ↦ Fin.elim0 i)
      (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun ⟨i, hi⟩ ↦ by
        cases i with
        | zero => dsimp only [finCons]; omega
        | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
      hbase
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
      (k' := upWeight ([] : List (Strand n))) rfl rfl
      (fun i ↦ Fin.elim0 i) (fun i ↦ congrFun hu_eq.symm i) hcomp
    have heq : (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).inv ≫
        (((elimTopIso K q n Fin.elim0).inv ≫
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.add_sub_of_le hkn.le).symm)).hom) ≫
          (((-1 : K) ^ (k * (n - k))) •
            ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
              (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
                (𝟙_ (Spider K q n))).hom))) ≫
        (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
        (spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) ≫
        (spiderUpIso hq [Strand.up k hk hkn, Strand.down k hk hkn]).hom := by
      have hsp := Spider.split0n_top_eq (K := K) (q := q) (n := n) k (n - k) hk
        (by omega) (by omega)
      have hsw := Spider.switch_down (K := K) (q := q) (n := n) k hk hkn
      have hsgn2 : ((-1 : K) ^ (k * (n - k))) * ((-1 : K) ^ (k * (n - k))) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      have hcoev_eq : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .up⟩)))) =
          η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
          (Spider.up K q n k hk hkn ◁
            (eqToIso (Spider.up_rightDual k hk hkn)).hom) :=
        (spider_coeval_singleton (K := K) (q := q) ⟨k, hk, hkn, .up⟩).trans
          ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))
      have hlu : (λ_ (𝟙_ (Spider K q n))).inv = 𝟙 _ := by
        change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
        exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
          ((toSpider K q n).map_id _)
      have htop_inv : (elimTopIso K q n Fin.elim0).inv ≫
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.add_sub_of_le hkn.le).symm)).hom =
          (eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷
            𝟙_ (Spider K q n) := by
        have hgen : ∀ (a : ℕ) (ha : a = n),
            (elimTopIso K q n Fin.elim0).inv ≫
            (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              ha.symm)).hom =
            (eqToIso ((by rw [ha]; exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
              𝟙_ (Spider K q n) = Spider.strandObj K q n a .up)).hom ▷ 𝟙_ (Spider K q n) := by
          intro a ha; subst ha
          exact (Category.comp_id _).trans
            ((congrArg (· ≫ _) hlu).trans
              ((Category.id_comp _).trans (MonoidalCategory.tensorHom_id _ _)))
        exact hgen (k + (n - k)) (Nat.add_sub_of_le hkn.le)
      have hassoc_eq : (α_ (Spider.strandObj K q n k .up)
          (Spider.strandObj K q n (n - k) .up) (𝟙_ (Spider K q n))).hom =
          (((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom) ▷
            𝟙_ (Spider K q n)) ≫
          (((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) :
            Spider.up K q n k hk hkn ⊗
              Spider.up K q n (n - k) (by omega) (by omega) ⊗ 𝟙_ (Spider K q n) ⟶ _) := by
        have h1 : (α_ (Spider.up K q n k hk hkn)
            (Spider.up K q n (n - k) (by omega) (by omega)) (𝟙_ (Spider K q n))).hom = 𝟙 _ := by
          change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
          exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
            ((toSpider K q n).map_id _)
        have hgen : ∀ {A B A' B' : Spider K q n} (hA : A' = A) (hB : B' = B),
            (α_ A' B' (𝟙_ (Spider K q n))).hom =
            (((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ A B (𝟙_ (Spider K q n))).hom ≫
            ((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
          intro A B A' B' hA hB; subst hA hB
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        have h2 := hgen (Spider.strandObj_up_eq k hk hkn)
          (Spider.strandObj_up_eq (n - k) (by omega) (by omega))
        exact h2.trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))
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
      have hmid :
          ((eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷
            𝟙_ (Spider K q n)) ≫
            (((-1 : K) ^ (k * (n - k))) •
              ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫
                (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n (n - k) .up)
                  (𝟙_ (Spider K q n))).hom)) =
          (η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
            (Spider.up K q n k hk hkn ◁
              (eqToIso (Spider.up_rightDual k hk hkn)).hom)) ≫
          ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
            ((Spider.tagDownR K q n k hk hkn ≫
              (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) := by
        have hcore :
            (eqToIso ((by
              rw [Nat.add_sub_of_le hkn.le]
              exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
              𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ≫
            (((-1 : K) ^ (k * (n - k))) • Spider.split0n K q n k (n - k) (by omega)) ≫
            ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
              (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom) =
            η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
            (Spider.up K q n k hk hkn ◁
              ((eqToIso (Spider.up_rightDual k hk hkn)).hom ≫
                Spider.tagDownR K q n k hk hkn)) := by
          rw [hsp, hsw]
          simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
            smul_smul, hsgn2, one_smul, Category.assoc]
          rw [← Category.assoc (eqToIso _).hom (eqToIso _).hom, eqToIso_hom_comp, eqToIso_refl,
            Iso.refl_hom, Category.id_comp]
          have hcancel :
              ((eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n) k hk hkn).symm).hom ⊗ₘ
                (eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n)
                  (n - k) (by omega) (by omega)).symm).hom) ≫
              ((eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n) k hk hkn)).hom ⊗ₘ
                (eqToIso (Spider.strandObj_up_eq (K := K) (q := q) (n := n)
                  (n - k) (by omega) (by omega))).hom) = 𝟙 _ := by
            simp only [MonoidalCategory.tensorHom_comp_tensorHom, eqToIso_hom_comp, eqToIso_refl,
              Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
          rw [hcancel, Category.comp_id]
          have htriv : (eqToIso (spider_up_eq_of_eq (K := K) (q := q) (n := n)
              (rfl : n - k = n - k) (by omega) (by omega) (by omega) (by omega))).hom = 𝟙 _ := by
            simp
          rw [htriv, Category.comp_id]
        have hwh := (congrArg (· ▷ 𝟙_ (Spider K q n)) hcore).trans
          (spider_whiskerRight_unit_02 (K := K) (q := q)
            (t₁ := Strand.up k hk hkn) (t₂ := Strand.up (n - k) (by omega) (by omega)) _)
        have hgen_co : ∀ {A B C D E : Spider K q n} (c : K)
            (t : A ⟶ B) (s : B ⟶ C) (a : C ⟶ D) (b : D ⟶ E) (r : A ⟶ D),
            t ≫ (c • s) ≫ a = r → t ≫ (c • (s ≫ (a ≫ b))) = r ≫ b := by
          intro _ _ _ _ _ c t s a b r hr
          rw [← hr]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
        have hcore_wh :
            ((eqToIso ((by
              rw [Nat.add_sub_of_le hkn.le]
              exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
              𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷
              𝟙_ (Spider K q n)) ≫
            (((-1 : K) ^ (k * (n - k))) •
              (Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n))) ≫
            (((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ
              (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom) ▷
              𝟙_ (Spider K q n)) =
            η_ (Spider.up K q n k hk hkn) (Spider.up K q n k hk hkn)ᘁ ≫
            (Spider.up K q n k hk hkn ◁
              ((eqToIso (Spider.up_rightDual k hk hkn)).hom ≫
                Spider.tagDownR K q n k hk hkn)) := by
          simpa only [MonoidalCategory.comp_whiskerRight, MonoidalLinear.smul_whiskerRight]
            using hwh
        have h1 := congrArg (fun x ↦
          ((eqToIso ((by
            rw [Nat.add_sub_of_le hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n (k + (n - k)) .up)).hom ▷
            𝟙_ (Spider K q n)) ≫
          (((-1 : K) ^ (k * (n - k))) •
            ((Spider.split0n K q n k (n - k) (by omega) ▷ 𝟙_ (Spider K q n)) ≫ x))) hassoc_eq
        refine h1.trans ((hgen_co _ _ _ _ _ _ hcore_wh).trans ?_)
        have hmid2 :
            (Spider.up K q n k hk hkn ◁ Spider.tagDownR K q n k hk hkn) ≫
            ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
              ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
                𝟙 (𝟙_ (Spider K q n)))) =
            (eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
              ((Spider.tagDownR K q n k hk hkn ≫
                (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
                𝟙 (𝟙_ (Spider K q n))) := by
          have h1' : Spider.up K q n k hk hkn ◁ Spider.tagDownR K q n k hk hkn =
              𝟙 (Spider.up K q n k hk hkn) ⊗ₘ
                (Spider.tagDownR K q n k hk hkn ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) := by
            have hw := spider_whiskerRight_unit_11 (K := K) (q := q)
              (s := Strand.down k hk hkn) (t := Strand.up (n - k) (by omega) (by omega))
              (Spider.tagDownR K q n k hk hkn)
            exact (MonoidalCategory.id_tensorHom _ _).symm.trans
              (congrArg (𝟙 _ ⊗ₘ ·) (hw.symm.trans (MonoidalCategory.tensorHom_id _ _).symm))
          have hgen_t : ∀ {A B C D E : Spider K q n} (f : A ⟶ B) (g : C ⟶ D) (h : D ⟶ E)
              (k1 : A ⊗ C ⟶ A ⊗ D), k1 = 𝟙 A ⊗ₘ g →
              k1 ≫ (f ⊗ₘ h) = f ⊗ₘ (g ≫ h) := fun f g h k1 hk1 ↦ by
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
      exact hL.trans (((congrArg (· ≫ _) htop_inv).trans hmid).trans
        ((congrArg (· ≫ _) hcoev_eq.symm).trans hR.symm))
    exact heq ▸ hcast
  | down =>
    let u : Fin 2 → ℕ := finCons (n - k) (finCons k Fin.elim0)
    have hu_eq : upWeight [Strand.down k hk hkn, Strand.up k hk hkn] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have htop_intro := isLadderable_introTop_zero (K := K) (q := q) (n := n)
      (Nat.sub_add_cancel hkn.le) (by omega)
    have hbase := isLadderable_split_two (K := K) (q := q) (n := n) (n - k) k (by omega)
    have hcomp := htop_intro.comp (fun i ↦ Fin.elim0 i)
      (fun ⟨i, hi⟩ ↦ by cases i with | zero => dsimp only [finCons]; omega | succ _ => omega)
      (fun ⟨i, hi⟩ ↦ by
        cases i with
        | zero => dsimp only [finCons]; omega
        | succ i' => cases i' with | zero => dsimp only [finCons]; omega | succ _ => omega)
      hbase
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n)
      (k' := upWeight ([] : List (Strand n))) rfl rfl
      (fun i ↦ Fin.elim0 i) (fun i ↦ congrFun hu_eq.symm i) hcomp
    have heq : (eqToIso (spiderUpTensorCast rfl Fin.elim0 _ (fun i ↦ Fin.elim0 i))).inv ≫
        (((elimTopIso K q n Fin.elim0).inv ≫
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.sub_add_cancel hkn.le).symm)).hom) ≫
          (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
            (𝟙_ (Spider K q n))).hom) ≫
        (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
        (spiderUpIso hq []).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) ≫
        (spiderUpIso hq [Strand.down k hk hkn, Strand.up k hk hkn]).hom := by
      have hsp := Spider.coeval_down_eq_split0n (K := K) (q := q) (n := n) k hk hkn
      have hcoev_eq : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.coev ⟨k, hk, hkn, .down⟩)))) =
          η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
          (Spider.down K q n k hk hkn ◁
            (eqToIso (Spider.down_rightDual k hk hkn)).hom) :=
        (spider_coeval_singleton (K := K) (q := q) ⟨k, hk, hkn, .down⟩).trans
          ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))
      have hlu : (λ_ (𝟙_ (Spider K q n))).inv = 𝟙 _ := by
        change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
        exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
          ((toSpider K q n).map_id _)
      have htop_inv : (elimTopIso K q n Fin.elim0).inv ≫
          (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
            (Nat.sub_add_cancel hkn.le).symm)).hom =
          (eqToIso ((by
            rw [Nat.sub_add_cancel hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
            𝟙_ (Spider K q n) := by
        have hgen : ∀ (a : ℕ) (ha : a = n),
            (elimTopIso K q n Fin.elim0).inv ≫
            (eqToIso (congrArg (fun c ↦ spiderUpTensor K q n (finCons c Fin.elim0))
              ha.symm)).hom =
            (eqToIso ((by rw [ha]; exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
              𝟙_ (Spider K q n) = Spider.strandObj K q n a .up)).hom ▷ 𝟙_ (Spider K q n) := by
          intro a ha; subst ha
          exact (Category.comp_id _).trans
            ((congrArg (· ≫ _) hlu).trans
              ((Category.id_comp _).trans (MonoidalCategory.tensorHom_id _ _)))
        exact hgen ((n - k) + k) (Nat.sub_add_cancel hkn.le)
      have hassoc_eq : (α_ (Spider.strandObj K q n (n - k) .up)
          (Spider.strandObj K q n k .up) (𝟙_ (Spider K q n))).hom =
          (((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega))).hom ⊗ₘ
            (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ▷ 𝟙_ (Spider K q n)) ≫
          (((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) :
            Spider.up K q n (n - k) (by omega) (by omega) ⊗
              Spider.up K q n k hk hkn ⊗ 𝟙_ (Spider K q n) ⟶ _) := by
        have h1 : (α_ (Spider.up K q n (n - k) (by omega) (by omega))
            (Spider.up K q n k hk hkn) (𝟙_ (Spider K q n))).hom = 𝟙 _ := by
          change (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) = _
          exact (congrArg (toSpider K q n).map ((toFreeSpider K n).map_id _)).trans
            ((toSpider K q n).map_id _)
        have hgen : ∀ {A B A' B' : Spider K q n} (hA : A' = A) (hB : B' = B),
            (α_ A' B' (𝟙_ (Spider K q n))).hom =
            (((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ A B (𝟙_ (Spider K q n))).hom ≫
            ((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
          intro A B A' B' hA hB; subst hA hB
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        have h2 := hgen (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega))
          (Spider.strandObj_up_eq k hk hkn)
        exact h2.trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))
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
            ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) := by
        rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        exact Category.id_comp _
      have hmid :
          ((eqToIso ((by
            rw [Nat.sub_add_cancel hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
            𝟙_ (Spider K q n)) ≫
            (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n (n - k) .up) (Spider.strandObj K q n k .up)
              (𝟙_ (Spider K q n))).hom =
          (η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
            (Spider.down K q n k hk hkn ◁
              (eqToIso (Spider.down_rightDual k hk hkn)).hom)) ≫
          ((Spider.tagDownR K q n k hk hkn ≫
            (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega)).symm).hom) ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) := by
        have hcore_wh :
            ((eqToIso ((by
              rw [Nat.sub_add_cancel hkn.le]
              exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
              𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
              𝟙_ (Spider K q n)) ≫
            (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega) (by omega))).hom ⊗ₘ
              (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) ▷ 𝟙_ (Spider K q n)) =
            η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
            (Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ) ≫
            (Spider.up K q n (n - k) (by omega) (by omega) ◁
              (eqToIso (Spider.down_rightDual k hk hkn)).hom) := by
          rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, ← hsp]
          exact spider_whiskerRight_unit_02 (K := K) (q := q)
            (t₁ := Strand.up (n - k) (by omega) (by omega)) (t₂ := Strand.up k hk hkn) _
        have hgen_co : ∀ {A B C D E : Spider K q n}
            (t : A ⟶ B) (s : B ⟶ C) (a : C ⟶ D) (b : D ⟶ E) (r : A ⟶ D),
            t ≫ s ≫ a = r → t ≫ s ≫ (a ≫ b) = r ≫ b := fun t s a b r hr ↦ by
          rw [← hr]; simp only [Category.assoc]
        have h1 := congrArg (fun x ↦
          ((eqToIso ((by
            rw [Nat.sub_add_cancel hkn.le]
            exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm) :
            𝟙_ (Spider K q n) = Spider.strandObj K q n ((n - k) + k) .up)).hom ▷
            𝟙_ (Spider K q n)) ≫
          (Spider.split0n K q n (n - k) k (by omega) ▷ 𝟙_ (Spider K q n)) ≫ x) hassoc_eq
        refine h1.trans ((hgen_co _ _ _ _ _ hcore_wh).trans ?_)
        have hstep' : (Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ) ≫
            (Spider.up K q n (n - k) (by omega) (by omega) ◁
              (eqToIso (Spider.down_rightDual k hk hkn)).hom) ≫
            ((eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega)
                (by omega)).symm).hom ⊗ₘ
              ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
                𝟙 (𝟙_ (Spider K q n)))) =
            (Spider.down K q n k hk hkn ◁
              (eqToIso (Spider.down_rightDual k hk hkn)).hom) ≫
            ((Spider.tagDownR K q n k hk hkn ≫
              (eqToIso (Spider.strandObj_up_eq (n := n) (n - k) (by omega)
                (by omega)).symm).hom) ⊗ₘ
              ((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
                𝟙 (𝟙_ (Spider K q n)))) := by
          have h1 : ∀ {X : Spider K q n} {s₁ s₂ : Strand n}
              (u : (toSpider K q n).obj (FreeSpider.ofList K n [s₁]) ⟶
                (toSpider K q n).obj (FreeSpider.ofList K n [s₂])),
              X ◁ u = 𝟙 X ⊗ₘ (u ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) := fun u ↦
            (MonoidalCategory.id_tensorHom _ _).symm.trans
              (congrArg (𝟙 _ ⊗ₘ ·)
                ((spider_whiskerRight_unit_11 u).symm.trans
                  (MonoidalCategory.tensorHom_id _ _).symm))
          have h2 : Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ =
              Spider.tagDownR K q n k hk hkn ⊗ₘ
                𝟙 ((Spider.down K q n k hk hkn)ᘁ ⊗ 𝟙_ (Spider K q n)) :=
            ((MonoidalCategory.tensorHom_id _ _).symm.trans
              (congrArg (Spider.tagDownR K q n k hk hkn ⊗ₘ ·)
                ((spider_whiskerRight_unit_11 (K := K) (q := q)
                  (s := Strand.up k hk hkn) (t := Strand.up k hk hkn)
                  (𝟙 (Spider.down K q n k hk hkn)ᘁ)).symm.trans
                  (MonoidalCategory.tensorHom_id _ _).symm))).trans
              (congrArg (Spider.tagDownR K q n k hk hkn ⊗ₘ ·)
                (MonoidalCategory.id_tensorHom_id _ _))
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
            (h1 (s₁ := Strand.up k hk hkn) (s₂ := Strand.up k hk hkn) _)
            (h1 (s₁ := Strand.up k hk hkn) (s₂ := Strand.up k hk hkn) _)
        have hgen_r : ∀ {A B C D E F : Spider K q n}
            (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (b' : B ⟶ F) (d' : F ⟶ E),
            b ≫ c ≫ d = b' ≫ d' → (a ≫ b ≫ c) ≫ d = (a ≫ b') ≫ d' := by
          intro _ _ _ _ _ _ a b c d b' d' h
          calc (a ≫ b ≫ c) ≫ d = a ≫ (b ≫ c ≫ d) := by simp only [Category.assoc]
            _ = a ≫ (b' ≫ d') := by rw [h]
            _ = (a ≫ b') ≫ d' := by simp only [Category.assoc]
        exact hgen_r _ _ _ _ _ _ hstep'
      exact hL.trans (((congrArg (· ≫ _) htop_inv).trans hmid).trans
        ((congrArg (· ≫ _) hcoev_eq.symm).trans hR.symm))
    exact heq ▸ hcast


/-- Every elementary web generator `g : WebGen n xs ys`, conjugated by `spiderUpIso`, is
ladderable. -/
theorem isLadderable_webGen {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)} (g : WebGen n xs ys) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen g))) ≫
        (spiderUpIso hq ys).hom) := by
  cases g with
  | merge k l hk hl hkl =>
    let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
    let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
    have hu_eq : upWeight [Strand.up (n := n) k hk (by omega),
        Strand.up (n := n) l hl (by omega)] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have hv_eq : upWeight [Strand.up (n := n) (k + l) (by omega) hkl] = v := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ _ => omega
    have hmerge0n : Spider.merge0n K q n k l (by omega) =
        ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
          (eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom) ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
        (eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom := by
      change (toSpider K q n).map (FreeSpider.merge0n K n k l (by omega)) = _
      have h1 : ¬ k = 0 := by omega
      have h2 : ¬ l = 0 := by omega
      have hfree : FreeSpider.merge0n K n k l (by omega) =
          ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
            (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega))).hom) ≫
          FreeSpider.merge k l hk hl hkl ≫
          (eqToIso (FreeSpider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom := by
        unfold FreeSpider.merge0n
        simp only [h1, h2, hkl, ↓reduceDIte]
      rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        toSpider_map_tensor_eqToIso, toSpider_map_eqToIso]
      rfl
    have hbase := isLadderable_merge_two (K := K) (q := q) (n := n) k l (by omega)
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
      (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ congrFun hv_eq.symm i) hbase
    have heq : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
        ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n))) ≫
        (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).hom =
        (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
        (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).hom := by
      have hgen_m : ∀ {A B C A' B' C' : Spider K q n}
          (hA : A' = A) (hB : B' = B) (hC : C' = C)
          (m : A ⊗ B ⟶ C)
          (hm_rhs : (A ⊗ B ⊗ 𝟙_ (Spider K q n)) ⟶ C ⊗ 𝟙_ (Spider K q n)),
          hm_rhs = (α_ A B (𝟙_ (Spider K q n))).inv ≫ (m ▷ 𝟙_ (Spider K q n)) →
          (α_ A' B' (𝟙_ (Spider K q n))).inv ≫
            ((((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ≫ m ≫ (eqToIso hC.symm).hom) ▷
              𝟙_ (Spider K q n)) =
          ((eqToIso hA).hom ⊗ₘ ((eqToIso hB).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
            hm_rhs ≫ ((eqToIso hC.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) := by
        intro A B C A' B' C' hA hB hC m hm_rhs hmr
        subst hA hB hC hmr
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
          Category.id_comp, Category.comp_id]
      have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) =
          (α_ (Spider.up K q n k hk (by omega)) (Spider.up K q n l hl (by omega))
            (𝟙_ (Spider K q n))).inv ≫
          ((toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ▷ 𝟙_ (Spider K q n)) := by
        change _ = (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) ▷ ⟨[]⟩))
        have htr : StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) ▷ (⟨[]⟩ : StrictSpider K n) =
            StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) := by
          change StrictSpider.mkHom (.tensor (.gen (.merge k l hk hl hkl)) (.id [])) = _
          exact StrictSpider.mkHom_eq (RigidWebRel.tensor_unit_right _)
        rw [htr, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
          ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n))) ≫
          (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).hom =
          (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
              (𝟙_ (Spider K q n))).inv ≫
            (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) :=
        (Category.id_comp _).trans (Category.comp_id _)
      have hR : (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
          (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).hom =
          ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
          ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) := by
        rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        rfl
      have hstep := hgen_m (Spider.strandObj_up_eq k hk (by omega))
        (Spider.strandObj_up_eq l hl (by omega))
        (Spider.strandObj_up_eq (k + l) (by omega) hkl)
        ((toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))))
        ((toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.merge k l hk hl hkl))))) hstrict
      have hmid : (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
            (𝟙_ (Spider K q n))).inv ≫
          (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) =
          ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
          ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) := by
        rw [hmerge0n]; exact hstep
      exact hL.trans (hmid.trans hR.symm)
    exact heq ▸ hcast
  | split k l hk hl hkl =>
    let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
    let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
    have hv_eq : upWeight [Strand.up (n := n) (k + l) (by omega) hkl] = v := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ _ => omega
    have hu_eq : upWeight [Strand.up (n := n) k hk (by omega),
        Strand.up (n := n) l hl (by omega)] = u := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
    have hsplit0n : Spider.split0n K q n k l (by omega) =
        (eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
        ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
          (eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom) := by
      change (toSpider K q n).map (FreeSpider.split0n K n k l (by omega)) = _
      have h1 : ¬ k = 0 := by omega
      have h2 : ¬ l = 0 := by omega
      have hfree : FreeSpider.split0n K n k l (by omega) =
          (eqToIso (FreeSpider.strandObj_up_eq (k + l) (by omega) hkl)).hom ≫
          FreeSpider.split k l hk hl hkl ≫
          ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
            (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega)).symm).hom) := by
        unfold FreeSpider.split0n
        simp only [h1, h2, hkl, ↓reduceDIte]
      rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        toSpider_map_eqToIso, toSpider_map_tensor_eqToIso]
      rfl
    have hbase := isLadderable_split_two (K := K) (q := q) (n := n) k l (by omega)
    have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
      (fun i ↦ congrFun hv_eq.symm i) (fun i ↦ congrFun hu_eq.symm i) hbase
    have heq : (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).inv ≫
        ((Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
            (𝟙_ (Spider K q n))).hom) ≫
        (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
        (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
        (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).hom := by
      have hgen_s : ∀ {A B C A' B' C' : Spider K q n}
          (hA : A' = A) (hB : B' = B) (hC : C' = C)
          (s : C ⟶ A ⊗ B)
          (hs_rhs : C ⊗ 𝟙_ (Spider K q n) ⟶ A ⊗ B ⊗ 𝟙_ (Spider K q n)),
          hs_rhs = (s ▷ 𝟙_ (Spider K q n)) ≫ (α_ A B (𝟙_ (Spider K q n))).hom →
          (((eqToIso hC).hom ≫ s ≫ ((eqToIso hA.symm).hom ⊗ₘ (eqToIso hB.symm).hom)) ▷
              𝟙_ (Spider K q n)) ≫
            (α_ A' B' (𝟙_ (Spider K q n))).hom =
          ((eqToIso hC).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫ hs_rhs ≫
            ((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
        intro A B C A' B' C' hA hB hC s hs_rhs hsr
        subst hA hB hC hsr
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
          Category.id_comp, Category.comp_id]
      have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) =
          ((toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.up K q n k hk (by omega)) (Spider.up K q n l hl (by omega))
            (𝟙_ (Spider K q n))).hom := by
        change _ = (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)) ▷ ⟨[]⟩)) ≫
          (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _))
        have htr : StrictSpider.mkHom (.gen (.split k l hk hl hkl)) ▷ (⟨[]⟩ : StrictSpider K n) =
            StrictSpider.mkHom (.gen (.split k l hk hl hkl)) := by
          change StrictSpider.mkHom (.tensor (.gen (.split k l hk hl hkl)) (.id [])) = _
          exact StrictSpider.mkHom_eq (RigidWebRel.tensor_unit_right _)
        rw [htr, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have hL : (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).inv ≫
          ((Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
              (𝟙_ (Spider K q n))).hom) ≫
          (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
          (Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
            (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
              (𝟙_ (Spider K q n))).hom :=
        (Category.id_comp _).trans (Category.comp_id _)
      have hR : (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).inv ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
          (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).hom =
          ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
          ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) := by
        rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        rfl
      have hstep := hgen_s (Spider.strandObj_up_eq k hk (by omega))
        (Spider.strandObj_up_eq l hl (by omega))
        (Spider.strandObj_up_eq (k + l) (by omega) hkl)
        ((toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))))
        ((toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.split k l hk hl hkl))))) hstrict
      have hmid : (Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
          (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
            (𝟙_ (Spider K q n))).hom =
          ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) ≫
          (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
          ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
            ((eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom ⊗ₘ
              𝟙 (𝟙_ (Spider K q n)))) := by
        rw [hsplit0n]; exact hstep
      exact hL.trans (hmid.trans hR.symm)
    exact heq ▸ hcast
  | tagUpL k hk hkn =>
    -- Conjugated by `spiderUpIso`, `tagUpL k ≫ tagDownR (n - k) = 𝟙 k⁺` by `Spider.cancel_tags`!
    have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
    have hw_eq : upWeight [Strand.up k hk hkn] =
        upWeight [Strand.down (n - k) (by omega) (by omega)] := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with
      | zero => simp [upWeight, strandUpWeight, Strand.up, Strand.down, hnk]
      | succ _ => omega
    have h1 : (spiderUpIso hq [Strand.up k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagUpL k hk hkn)))) ≫
        (spiderUpIso hq [Strand.down (n - k) (by omega) (by omega)]).hom =
        (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
      have hc := Spider.cancel_tags (K := K) (q := q) (n := n) hq k hk hkn
      have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.tagUpL k hk hkn)))) =
          Spider.tagUpL K q n k hk hkn ▷ 𝟙_ (Spider K q n) :=
        (spider_whiskerRight_unit_11 (K := K) (q := q) (Spider.tagUpL K q n k hk hkn)).symm
      have hstep : (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ≫
          Spider.tagUpL K q n k hk hkn ≫
          Spider.tagDownR K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom =
          (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom := by
        have hmid :
            (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom =
            (eqToIso (spider_up_eq_of_eq hnk (by omega) (by omega) hk hkn)).hom ≫
            (eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ≫
            (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom := by
          rw [eqToIso_hom_comp, eqToIso_hom_comp]
        rw [hmid, ← Category.assoc (Spider.tagDownR _ _ _ _ _ _),
          ← Category.assoc (Spider.tagUpL _ _ _ _ _ _), hc, Category.id_comp,
          eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom, Category.id_comp]
      have hwh := congrArg (· ▷ 𝟙_ (Spider K q n)) hstep
      simp only [MonoidalCategory.comp_whiskerRight] at hwh
      have hcast_r : (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom ▷
          𝟙_ (Spider K q n) = (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
        have hgen : ∀ {a b : ℕ} (hab : a = b),
            (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hab)).hom ▷
              𝟙_ (Spider K q n) =
            (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up ⊗ 𝟙_ (Spider K q n))
              hab)).hom := by
          intro a b hab; subst hab; simp
        exact hgen hnk.symm
      have hgen_t : ∀ (f : (toSpider K q n).obj (FreeSpider.ofList K n [Strand.up k hk hkn]) ⟶
            (toSpider K q n).obj (FreeSpider.ofList K n
              [Strand.down (n - k) (by omega) (by omega)])),
          f = Spider.tagUpL K q n k hk hkn ▷ 𝟙_ (Spider K q n) →
          (spiderUpIso hq [Strand.up k hk hkn]).inv ≫ f ≫
            (spiderUpIso hq [Strand.down (n - k) (by omega) (by omega)]).hom =
          (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := fun f hf ↦ by
        rw [hf, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        change ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
          (Spider.tagUpL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
          ((Spider.tagDownR K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom) ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) = _
        simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
          Category.assoc] using hwh.trans hcast_r
      exact hgen_t _ hstrict
    rw [h1]
    have hid := IsLadderable.id (K := K) (q := q) (n := n)
      (upWeight_le [Strand.up k hk hkn])
    simpa using isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
      (fun _ ↦ rfl) (fun i ↦ congrFun hw_eq i) hid
  | tagDownL k hk hkn =>
    -- Conjugated by `spiderUpIso`, `tagUpL (n-k) ≫ tagDownL k = (-1)^(k*(n-k)) • 𝟙 (n-k)⁺`!
    have hw_eq : upWeight [Strand.down k hk hkn] =
        upWeight [Strand.up (n - k) (by omega) (by omega)] := by
      ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
      cases i with | zero => rfl | succ _ => omega
    have h1 : (spiderUpIso hq [Strand.down k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagDownL k hk hkn)))) ≫
        (spiderUpIso hq [Strand.up (n - k) (by omega) (by omega)]).hom =
        ((-1 : K) ^ (k * (n - k))) •
          (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
      have hc := Spider.cancel_tags (K := K) (q := q) (n := n) hq (n - k) (by omega) (by omega)
      have hsw := Spider.switch_down (K := K) (q := q) (n := n) k hk hkn
      have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
            (StrictSpider.mkHom (.gen (.tagDownL k hk hkn)))) =
          Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n) :=
        (spider_whiskerRight_unit_11 (K := K) (q := q) (Spider.tagDownL K q n k hk hkn)).symm
      have hstep : (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
          Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom ≫
          Spider.tagDownL K q n k hk hkn ≫
          (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom =
          ((-1 : K) ^ (k * (n - k))) • 𝟙 (Spider.strandObj K q n (n - k) .up) := by
        rw [hsw]
        simp only [Linear.smul_comp, Linear.comp_smul]
        congr 1
        have htagR : (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom ≫ Spider.tagDownR K q n k hk hkn =
            Spider.tagDownR K q n (n - (n - k)) (by omega) (by omega) ≫
            (eqToIso (spider_up_eq_of_eq (Nat.sub_sub_self (by omega : n - k ≤ n))
              (by omega) (by omega) (by omega) (by omega))).hom := by
          have h := Spider.tagDownR_eq_of_eq (K := K) (q := q) (n := n)
            (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn
          rw [h]; simp only [Category.assoc, eqToIso_hom_comp, eqToIso_refl, Iso.refl_hom,
            Category.comp_id]
        rw [← Category.assoc (eqToIso _).hom (Spider.tagDownR _ _ _ _ _ _),
          htagR, ← Category.assoc (Spider.tagUpL _ _ _ _ _ _)
            (Spider.tagDownR _ _ _ _ _ _ ≫ (eqToIso _).hom),
          hc, Category.id_comp, eqToIso_hom_comp, eqToIso_refl, Iso.refl_hom]
      have hwh := congrArg (· ▷ 𝟙_ (Spider K q n)) hstep
      simp only [MonoidalCategory.comp_whiskerRight, MonoidalLinear.smul_whiskerRight,
        MonoidalCategory.id_whiskerRight] at hwh
      have hgen_t : ∀ (f : (toSpider K q n).obj (FreeSpider.ofList K n [Strand.down k hk hkn]) ⟶
            (toSpider K q n).obj (FreeSpider.ofList K n
              [Strand.up (n - k) (by omega) (by omega)])),
          f = Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n) →
          (spiderUpIso hq [Strand.down k hk hkn]).inv ≫ f ≫
            (spiderUpIso hq [Strand.up (n - k) (by omega) (by omega)]).hom =
          ((-1 : K) ^ (k * (n - k))) •
            (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := fun f hf ↦ by
        rw [hf, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
        change (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
            Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
          (Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
          ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) = _
        have hgoal : (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
            Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
            (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
              hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
          (Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
          ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
            𝟙 (𝟙_ (Spider K q n))) =
          ((-1 : K) ^ (k * (n - k))) •
            𝟙 (Spider.strandObj K q n (n - k) .up ⊗ 𝟙_ (Spider K q n)) := by
          simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
            Category.assoc] using hwh
        exact hgoal
      exact hgen_t _ hstrict
    rw [h1]
    have hid := (IsLadderable.id (K := K) (q := q) (n := n)
      (upWeight_le [Strand.down k hk hkn])).smul ((-1 : K) ^ (k * (n - k)))
    simpa [Linear.smul_comp] using isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
      (fun _ ↦ rfl) (fun i ↦ congrFun hw_eq i) hid
  | ev s => exact isLadderable_ev hq s
  | coev s => exact isLadderable_coev hq s

end LadderableGen

end Papers.arxiv_1210_6437

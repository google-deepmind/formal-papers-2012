/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaFunctor
public import Papers.arxiv_1210_6437.PsiFunctor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutativity of $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ (Proposition 5.2.2 `prop:commutes`)

Formalizes the second half of §5.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe
duality* (`arXiv:1210.6437v4`):

1. **`gammaSpiderUpTensorIso`**, **`gamma_map_spiderTensorRungF`** and
   **`gamma_map_spiderTensorRungE`**: the canonical isomorphism identifying
   `((gammaFunctor hq n).obj (spiderUpTensor K q n k)).obj` with `fundTensorObj`, under which
   `gammaFunctor` carries the multi-strand rungs `spiderTensorRungF` and `spiderTensorRungE`
   to the rungs `repTensorRungF` and `repTensorRungE`.
2. **`psiCompGammaIsoPhi`** (**Proposition 5.2.2 `prop:commutes`**): the natural isomorphism
   $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ on `DotUqGlNBounded K q m n`
   (the right square of diagram (5.6) `diag:main2`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Action of $\Gamma_n$ on Ladder Webs -/

section GammaOnLadders

variable {K : Type u} [Field K] {q : K}

/-- Wrapper around `strandIso` typed directly on `gammaFunctor` so all compositions stay
type-correct at `implicit` transparency. -/
@[expose]
def gammaStrandIso (hq : IsGenericQuantumParameter q) (n k : ℕ) (hk : k ≤ n) :
    ((gammaFunctor hq n).obj (Spider.strandObj K q n k)).obj ≅
      fundObj K q n k :=
  strandIso q n k hk


private theorem comp_assoc_mid3 {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    (a ≫ b) ≫ c ≫ d ≫ e = a ≫ (b ≫ c ≫ d) ≫ e := by
  simp only [Category.assoc]

private theorem comp_assoc_mid3_right {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    a ≫ (b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

private theorem comp_assoc_sandwich5 {C : Type*} [Category* C] {A B D E F G H I : C}
    (l : A ⟶ B) (a : B ⟶ D) (b : D ⟶ E) (c : E ⟶ F) (d : F ⟶ G) (e : G ⟶ H) (r : H ⟶ I) :
    (l ≫ a ≫ b) ≫ c ≫ (d ≫ e ≫ r) = l ≫ (a ≫ b ≫ c ≫ d ≫ e) ≫ r := by
  simp only [Category.assoc]

private theorem tensorHom_comp_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' B B' B'' : C} (f : A ⟶ A') (g : B ⟶ B') (h : B' ⟶ B'') :
    f ⊗ₘ (g ≫ h) = (f ⊗ₘ g) ≫ (A' ◁ h) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

private theorem whiskerLeft_comp_tensorHom {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' B B' B'' : C} (f : A ⟶ A') (g : B ⟶ B') (h : B' ⟶ B'') :
    f ⊗ₘ (g ≫ h) = (A ◁ g) ≫ (f ⊗ₘ h) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

private theorem tensor_conj_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' B B' C₁ C₂ : C} (eA : A ≅ A') (eB : B ≅ B') (eC : C₁ ≅ C₂) (f : B ⟶ C₁) :
    (eA.inv ⊗ₘ eB.inv) ≫ (A ◁ f) ≫ (eA.hom ⊗ₘ eC.hom) =
      𝟙 A' ⊗ₘ (eB.inv ≫ f ≫ eC.hom) := by
  rw [← MonoidalCategory.id_tensorHom, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, Iso.inv_hom_id, Category.assoc]

private theorem tensor_conj_assoc {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' B B' T T' A₁ A₁' B₁ B₁' : C}
    (eA : A ≅ A') (eB : B ≅ B') (eT : T ≅ T') (eA₁ : A₁ ≅ A₁') (eB₁ : B₁ ≅ B₁')
    (f : A ⊗ B ⟶ A₁ ⊗ B₁) (g : A' ⊗ B' ⟶ A₁' ⊗ B₁')
    (hfg : (eA.inv ⊗ₘ eB.inv) ≫ f ≫ (eA₁.hom ⊗ₘ eB₁.hom) = g) :
    (eA.inv ⊗ₘ (eB.inv ⊗ₘ eT.inv)) ≫
      ((α_ A B T).inv ≫ (f ▷ T) ≫ (α_ A₁ B₁ T).hom) ≫
      (eA₁.hom ⊗ₘ (eB₁.hom ⊗ₘ eT.hom)) =
    (α_ A' B' T').inv ≫ (g ▷ T') ≫ (α_ A₁' B₁' T').hom := by
  rw [← Category.assoc, ← Category.assoc, associator_inv_naturality,
    Category.assoc, Category.assoc, Category.assoc, ← associator_naturality,
    ← Category.assoc ((eA.inv ⊗ₘ eB.inv) ⊗ₘ eT.inv),
    ← Category.assoc _ ((eA₁.hom ⊗ₘ eB₁.hom) ⊗ₘ eT.hom),
    ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Iso.inv_hom_id,
    Category.assoc, MonoidalCategory.tensorHom_id, hfg]

/-- Canonical isomorphism identifying `((gammaFunctor hq n).obj (spiderUpTensor K q n k)).obj`
with `fundTensorObj K q n k`. -/
@[expose]
def gammaSpiderUpTensorIso (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n),
      ((gammaFunctor hq n).obj (spiderUpTensor K q n k)).obj ≅
        fundTensorObj K q n k
  | 0, _, _ =>
    ((repSLnProp K q n).ι.mapIso (εIso (gammaFunctor hq n)).symm)
  | _ + 1, k, hk =>
    ((repSLnProp K q n).ι.mapIso
      (μIso (gammaFunctor hq n) (Spider.strandObj K q n (k 0))
        (spiderUpTensor K q n (fun j ↦ k j.succ))).symm) ≪≫
    (gammaStrandIso hq n (k 0) (hk 0) ⊗ᵢ
      gammaSpiderUpTensorIso hq n (fun j ↦ k j.succ) (fun j ↦ hk j.succ))

private theorem gammaSpiderUpTensorIso_cons_inv (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a t j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a t) hk).inv =
      ((gammaStrandIso hq n a (hk 0)).inv ⊗ₘ
        (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ)).inv) ≫
      (μ (gammaFunctor hq n) (Spider.strandObj K q n a)
        (spiderUpTensor K q n t)).hom := rfl

private theorem gammaSpiderUpTensorIso_cons_hom (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a t j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a t) hk).hom =
      (δ (gammaFunctor hq n) (Spider.strandObj K q n a)
        (spiderUpTensor K q n t)).hom ≫
      ((gammaStrandIso hq n a (hk 0)).hom ⊗ₘ
        (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ)).hom) := rfl

private theorem gammaSpiderUpTensorIso_cons2_inv (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a (finCons b t) j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a (finCons b t)) hk).inv =
      ((gammaStrandIso hq n a (hk 0)).inv ⊗ₘ
        ((gammaStrandIso hq n b (hk 1)).inv ⊗ₘ
          (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ.succ)).inv)) ≫
      ((gammaFunctor hq n).obj (Spider.strandObj K q n a)).obj ◁
        (μ (gammaFunctor hq n) (Spider.strandObj K q n b) (spiderUpTensor K q n t)).hom ≫
      (μ (gammaFunctor hq n) (Spider.strandObj K q n a)
        (Spider.strandObj K q n b ⊗ spiderUpTensor K q n t)).hom :=
  (congrArg (· ≫ _) (tensorHom_comp_whiskerLeft _ _ _)).trans (Category.assoc _ _ _)

private theorem gammaSpiderUpTensorIso_cons2_hom (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a (finCons b t) j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a (finCons b t)) hk).hom =
      (δ (gammaFunctor hq n) (Spider.strandObj K q n a)
        (Spider.strandObj K q n b ⊗ spiderUpTensor K q n t)).hom ≫
      ((gammaFunctor hq n).obj (Spider.strandObj K q n a)).obj ◁
        (δ (gammaFunctor hq n) (Spider.strandObj K q n b)
          (spiderUpTensor K q n t)).hom ≫
      ((gammaStrandIso hq n a (hk 0)).hom ⊗ₘ
        ((gammaStrandIso hq n b (hk 1)).hom ⊗ₘ
          (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ.succ)).hom)) :=
  congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _)

private theorem repSLn_hom_comp {n : ℕ}
    {A B C : RepSLn K q n} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private theorem repSLn_hom_whiskerLeft {n : ℕ}
    (A : RepSLn K q n) {B C : RepSLn K q n} (f : B ⟶ C) :
    (A ◁ f).hom = A.obj ◁ f.hom := rfl

private theorem repSLn_hom_whiskerRight {n : ℕ}
    {A B : RepSLn K q n} (f : A ⟶ B) (C : RepSLn K q n) :
    (f ▷ C).hom = f.hom ▷ C.obj := rfl

private theorem repSLn_hom_associator_hom {n : ℕ}
    (A B C : RepSLn K q n) :
    (α_ A B C).hom.hom = (α_ A.obj B.obj C.obj).hom := rfl

private theorem repSLn_hom_associator_inv {n : ℕ}
    (A B C : RepSLn K q n) :
    (α_ A B C).inv.hom = (α_ A.obj B.obj C.obj).inv := rfl

private theorem gamma_monoidal_assoc_conj (hq : IsGenericQuantumParameter q) (n : ℕ)
    {A B A' B' T : Spider K q n} (f : A ⊗ B ⟶ A' ⊗ B') :
    let F := gammaFunctor hq n
    (F.obj A ◁ μ F B T) ≫ μ F A (B ⊗ T) ≫
      F.map ((α_ A B T).inv ≫ (f ▷ T) ≫ (α_ A' B' T).hom) ≫
      δ F A' (B' ⊗ T) ≫ (F.obj A' ◁ δ F B' T) =
    (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫
      ((μ F A B ≫ F.map f ≫ δ F A' B') ▷ F.obj T) ≫
      (α_ (F.obj A') (F.obj B') (F.obj T)).hom := by
  intro F
  have h1 : (F.obj A ◁ μ F B T) ≫ μ F A (B ⊗ T) ≫ F.map (α_ A B T).inv =
      (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫ (μ F A B ▷ F.obj T) ≫ μ F (A ⊗ B) T := by
    have ha := Functor.LaxMonoidal.associativity F A B T
    have ha' := congrArg (fun g ↦ (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫ g ≫
      F.map (α_ A B T).inv) ha
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id] at ha'
    exact ha'.symm
  have h2 : μ F (A' ⊗ B') T ≫ F.map (α_ A' B' T).hom ≫ δ F A' (B' ⊗ T) ≫
      (F.obj A' ◁ δ F B' T) =
      (δ F A' B' ▷ F.obj T) ≫ (α_ (F.obj A') (F.obj B') (F.obj T)).hom := by
    have ha := Functor.LaxMonoidal.associativity F A' B' T
    have ha' := congrArg (fun g ↦ (δ F A' B' ▷ F.obj T) ≫ g ≫
      δ F A' (B' ⊗ T) ≫ (F.obj A' ◁ δ F B' T)) ha
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Functor.Monoidal.δ_μ, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.comp_id] at ha'
    exact ha'
  calc
    (F.obj A ◁ μ F B T) ≫ μ F A (B ⊗ T) ≫
        F.map ((α_ A B T).inv ≫ (f ▷ T) ≫ (α_ A' B' T).hom) ≫
        δ F A' (B' ⊗ T) ≫ (F.obj A' ◁ δ F B' T)
      = ((F.obj A ◁ μ F B T) ≫ μ F A (B ⊗ T) ≫ F.map (α_ A B T).inv) ≫
          F.map (f ▷ T) ≫ F.map (α_ A' B' T).hom ≫ δ F A' (B' ⊗ T) ≫ (F.obj A' ◁ δ F B' T) := by
          simp only [F.map_comp, Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫ (μ F A B ▷ F.obj T) ≫
          (μ F (A ⊗ B) T ≫ F.map (f ▷ T)) ≫
          F.map (α_ A' B' T).hom ≫ δ F A' (B' ⊗ T) ≫ (F.obj A' ◁ δ F B' T) := by
          rw [h1]; simp only [Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫ (μ F A B ▷ F.obj T) ≫
          (F.map f ▷ F.obj T) ≫
          (μ F (A' ⊗ B') T ≫ F.map (α_ A' B' T).hom ≫ δ F A' (B' ⊗ T) ≫
            (F.obj A' ◁ δ F B' T)) := by
          rw [← Functor.LaxMonoidal.μ_natural_left F f T]; simp only [Category.assoc]
    _ = (α_ (F.obj A) (F.obj B) (F.obj T)).inv ≫
          ((μ F A B ≫ F.map f ≫ δ F A' B') ▷ F.obj T) ≫
          (α_ (F.obj A') (F.obj B') (F.obj T)).hom := by
          rw [h2]; simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]

private theorem gamma_monoidal_whiskerLeft_conj (hq : IsGenericQuantumParameter q) (n : ℕ)
    {A B B' : Spider K q n} (f : B ⟶ B') :
    let F := gammaFunctor hq n
    μ F A B ≫ F.map (A ◁ f) ≫ δ F A B' = F.obj A ◁ F.map f := by
  intro F
  rw [← Category.assoc, ← Functor.LaxMonoidal.μ_natural_right F A f, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

/-! #### $\Gamma_n$ on multi-strand rungs -/

/-- Under `gammaSpiderUpTensorIso`, the functor $\Gamma_n$ carries a web on the first two strands
to the corresponding morphism on the first two tensor factors. -/
private theorem gammaSpiderUpTensorIso_conj_assoc (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} {a b a' b' : ℕ} (t : Fin m → ℕ) (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n)
    (hb' : b' ≤ n) (hk : ∀ j, finCons a (finCons b t) j ≤ n)
    (hl : ∀ j, finCons a' (finCons b' t) j ≤ n)
    (f : Spider.strandObj K q n a ⊗ Spider.strandObj K q n b ⟶
      Spider.strandObj K q n a' ⊗ Spider.strandObj K q n b')
    (g : fundObj K q n a ⊗ fundObj K q n b ⟶
      fundObj K q n a' ⊗ fundObj K q n b')
    (hfg : ((gammaStrandIso hq n a ha).inv ⊗ₘ (gammaStrandIso hq n b hb).inv) ≫
        ((μ (gammaFunctor hq n) (Spider.strandObj K q n a) (Spider.strandObj K q n b)).hom ≫
          ((gammaFunctor hq n).map f).hom ≫
          (δ (gammaFunctor hq n) (Spider.strandObj K q n a')
            (Spider.strandObj K q n b')).hom) ≫
        ((gammaStrandIso hq n a' ha').hom ⊗ₘ (gammaStrandIso hq n b' hb').hom) = g) :
    (gammaSpiderUpTensorIso hq n (finCons a (finCons b t)) hk).inv ≫
        ((gammaFunctor hq n).map
          ((α_ _ _ _).inv ≫ f ▷ spiderUpTensor K q n t ≫ (α_ _ _ _).hom)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons a' (finCons b' t)) hl).hom =
      (α_ _ _ _).inv ≫ g ▷ fundTensorObj K q n t ≫ (α_ _ _ _).hom := by
  let F := gammaFunctor hq n
  let T : Spider K q n := spiderUpTensor K q n t
  let eT := gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ.succ)
  have hassoc := congrArg (fun g ↦ g.hom) (gamma_monoidal_assoc_conj hq n (T := T) f)
  simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft, repSLn_hom_whiskerRight,
    repSLn_hom_associator_hom, repSLn_hom_associator_inv] at hassoc
  have hmid :
      (F.obj (Spider.strandObj K q n a)).obj ◁ (μ F (Spider.strandObj K q n b) T).hom ≫
        (μ F (Spider.strandObj K q n a) (Spider.strandObj K q n b ⊗ T)).hom ≫
        (F.map ((α_ _ _ _).inv ≫ f ▷ T ≫ (α_ _ _ _).hom)).hom ≫
        (δ F (Spider.strandObj K q n a') (Spider.strandObj K q n b' ⊗ T)).hom ≫
        (F.obj (Spider.strandObj K q n a')).obj ◁ (δ F (Spider.strandObj K q n b') T).hom =
      (α_ _ _ _).inv ≫
        (((μ F _ _).hom ≫ (F.map f).hom ≫ (δ F _ _).hom) ▷ (F.obj T).obj) ≫
        (α_ _ _ _).hom := hassoc
  have hstep := (congrArg (fun x ↦
    ((gammaStrandIso hq n a ha).inv ⊗ₘ ((gammaStrandIso hq n b hb).inv ⊗ₘ eT.inv)) ≫ x ≫
      ((gammaStrandIso hq n a' ha').hom ⊗ₘ
        ((gammaStrandIso hq n b' hb').hom ⊗ₘ eT.hom))) hmid).trans
    (tensor_conj_assoc (gammaStrandIso hq n a ha) (gammaStrandIso hq n b hb) eT
      (gammaStrandIso hq n a' ha') (gammaStrandIso hq n b' hb') _ _ hfg)
  exact (congrArg (· ≫ _) (gammaSpiderUpTensorIso_cons2_inv hq n a b t hk)).trans
    ((congrArg (_ ≫ _ ≫ ·) (gammaSpiderUpTensorIso_cons2_hom hq n a' b' t hl)).trans
      ((comp_assoc_sandwich5 _ _ _ _ _ _ _).trans hstep))

/-- Under `gammaSpiderUpTensorIso`, the functor $\Gamma_n$ carries a web on all strands but the
first to the corresponding morphism on all tensor factors but the first. -/
private theorem gammaSpiderUpTensorIso_conj_whiskerLeft (hq : IsGenericQuantumParameter q)
    (n : ℕ) {m : ℕ} (a : ℕ) (t t' : Fin m → ℕ) (hk : ∀ j, finCons a t j ≤ n)
    (hl : ∀ j, finCons a t' j ≤ n)
    (f : spiderUpTensor K q n t ⟶ spiderUpTensor K q n t') :
    (gammaSpiderUpTensorIso hq n (finCons a t) hk).inv ≫
        ((gammaFunctor hq n).map (Spider.strandObj K q n a ◁ f)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons a t') hl).hom =
      fundObj K q n a ◁
        ((gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ)).inv ≫
          ((gammaFunctor hq n).map f).hom ≫
          (gammaSpiderUpTensorIso hq n t' (fun j ↦ hl j.succ)).hom) := by
  let F := gammaFunctor hq n
  have hwl := congrArg (fun g ↦ g.hom) (gamma_monoidal_whiskerLeft_conj hq n
    (A := Spider.strandObj K q n a) f)
  simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft] at hwl
  rw [gammaSpiderUpTensorIso_cons_inv, gammaSpiderUpTensorIso_cons_hom]
  exact (comp_assoc_mid3 _ _ _ _ _).trans ((congrArg (fun x ↦
    ((gammaStrandIso hq n a (hk 0)).inv ⊗ₘ
        (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ)).inv) ≫ x ≫
      ((gammaStrandIso hq n a (hl 0)).hom ⊗ₘ
        (gammaSpiderUpTensorIso hq n t' (fun j ↦ hl j.succ)).hom)) hwl).trans
    ((tensor_conj_whiskerLeft (gammaStrandIso hq n a (hk 0))
      (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ))
      (gammaSpiderUpTensorIso hq n t' (fun j ↦ hl j.succ)) _).trans
      (MonoidalCategory.id_tensorHom _ _)))

/-- Under `gammaStrandIso`, the functor $\Gamma_n$ carries the rung $F^{(r)}$ of the spider to
the rung `qExtRungF` of the quantum exterior algebra. -/
private theorem gammaStrandIso_conj_rungF (hq : IsGenericQuantumParameter q) {n r a b a' b' : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n) :
    ((gammaStrandIso hq n a ha).inv ⊗ₘ (gammaStrandIso hq n b hb).inv) ≫
        ((μ (gammaFunctor hq n) (Spider.strandObj K q n a) (Spider.strandObj K q n b)).hom ≫
          ((gammaFunctor hq n).map (Spider.rungF K q n r a b a' b')).hom ≫
          (δ (gammaFunctor hq n) (Spider.strandObj K q n a')
            (Spider.strandObj K q n b')).hom) ≫
        ((gammaStrandIso hq n a' ha').hom ⊗ₘ (gammaStrandIso hq n b' hb').hom) =
      qExtRungF q n r a b a' b' := by
  have h := gammaFree_map_rungF hq.sub_inv_ne_zero (K := K) (r := r) ha hb ha' hb'
  have h' : (strandTensorIso q n a b ha hb).inv ≫
      ((gammaFree K q n).map (FreeSpider.rungF K n r a b a' b')).hom ≫
      (strandTensorIso q n a' b' ha' hb').hom =
      qExtRungF q n r a b a' b' := by
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [show (gammaFunctor hq n).map (Spider.rungF K q n r a b a' b') =
    (gammaFree K q n).map (FreeSpider.rungF K n r a b a' b') from
    gammaFunctor_map_toSpider hq n _]
  simp only [strandTensorIso, Category.assoc] at h'
  exact (comp_assoc_mid3_right _ _ _ _ _).trans h'

/-- Under `gammaStrandIso`, the functor $\Gamma_n$ carries the rung $E^{(s)}$ of the spider to
the rung `qExtRungE` of the quantum exterior algebra. -/
private theorem gammaStrandIso_conj_rungE (hq : IsGenericQuantumParameter q) {n s a b a' b' : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n) :
    ((gammaStrandIso hq n a ha).inv ⊗ₘ (gammaStrandIso hq n b hb).inv) ≫
        ((μ (gammaFunctor hq n) (Spider.strandObj K q n a) (Spider.strandObj K q n b)).hom ≫
          ((gammaFunctor hq n).map (Spider.rungE K q n s a b a' b')).hom ≫
          (δ (gammaFunctor hq n) (Spider.strandObj K q n a')
            (Spider.strandObj K q n b')).hom) ≫
        ((gammaStrandIso hq n a' ha').hom ⊗ₘ (gammaStrandIso hq n b' hb').hom) =
      qExtRungE q n s a b a' b' := by
  have h := gammaFree_map_rungE hq.sub_inv_ne_zero (K := K) (s := s) ha hb ha' hb'
  have h' : (strandTensorIso q n a b ha hb).inv ≫
      ((gammaFree K q n).map (FreeSpider.rungE K n s a b a' b')).hom ≫
      (strandTensorIso q n a' b' ha' hb').hom =
      qExtRungE q n s a b a' b' := by
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  rw [show (gammaFunctor hq n).map (Spider.rungE K q n s a b a' b') =
    (gammaFree K q n).map (FreeSpider.rungE K n s a b a' b') from
    gammaFunctor_map_toSpider hq n _]
  simp only [strandTensorIso, Category.assoc] at h'
  exact (comp_assoc_mid3_right _ _ _ _ _).trans h'

private theorem gammaSpiderUpTensorIso_conj_zero (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (k l : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (hl : ∀ j, l j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv ≫
        ((gammaFunctor hq n).map (0 : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l)).hom ≫
        (gammaSpiderUpTensorIso hq n l hl).hom = 0 := by
  rw [Functor.map_zero]
  exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-- Under `gammaSpiderUpTensorIso`, the functor $\Gamma_n$ carries a family of morphisms between
tensor products of strands of the spider, built from a two-strand family `f` by acting on the
strands $p$ and $p + 1$, to the family built in the same way from a two-strand family `g` of
morphisms between fundamental representations, provided $\Gamma_n$ carries `f` to `g`. -/
private theorem gamma_map_tensorRung (hq : IsGenericQuantumParameter q) (n : ℕ)
    (f : ∀ a b a' b' : ℕ, Spider.strandObj K q n a ⊗ Spider.strandObj K q n b ⟶
      Spider.strandObj K q n a' ⊗ Spider.strandObj K q n b')
    (g : ∀ a b a' b' : ℕ, fundObj K q n a ⊗ fundObj K q n b ⟶
      fundObj K q n a' ⊗ fundObj K q n b')
    (hfg : ∀ {a b a' b' : ℕ} (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n),
      ((gammaStrandIso hq n a ha).inv ⊗ₘ (gammaStrandIso hq n b hb).inv) ≫
        ((μ (gammaFunctor hq n) (Spider.strandObj K q n a) (Spider.strandObj K q n b)).hom ≫
          ((gammaFunctor hq n).map (f a b a' b')).hom ≫
          (δ (gammaFunctor hq n) (Spider.strandObj K q n a')
            (Spider.strandObj K q n b')).hom) ≫
        ((gammaStrandIso hq n a' ha').hom ⊗ₘ (gammaStrandIso hq n b' hb').hom) = g a b a' b')
    (F : ∀ {m : ℕ} (_ : Fin (m - 1)) (k l : Fin m → ℕ),
      spiderUpTensor K q n k ⟶ spiderUpTensor K q n l)
    (G : ∀ {m : ℕ} (_ : Fin (m - 1)) (k l : Fin m → ℕ),
      fundTensorObj K q n k ⟶ fundTensorObj K q n l)
    (hF₀ : ∀ {m : ℕ} (h : 0 < m + 2 - 1) (a b a' b' : ℕ) (t t' : Fin m → ℕ),
      F ⟨0, h⟩ (finCons a (finCons b t)) (finCons a' (finCons b' t')) =
        (α_ _ _ _).inv ≫ (f a b a' b' ⊗ₘ idOrZero (spiderUpTensor K q n) t t') ≫ (α_ _ _ _).hom)
    (hF₁ : ∀ {m : ℕ} (i : ℕ) (h : i + 1 < m + 2 - 1) (a a' : ℕ) (t t' : Fin (m + 1) → ℕ),
      F ⟨i + 1, h⟩ (finCons a t) (finCons a' t') =
        idOrZero (fun c ↦ Spider.strandObj K q n c) a a' ⊗ₘ F ⟨i, by omega⟩ t t')
    (hG₀ : ∀ {m : ℕ} (h : 0 < m + 2 - 1) (a b a' b' : ℕ) (t t' : Fin m → ℕ),
      G ⟨0, h⟩ (finCons a (finCons b t)) (finCons a' (finCons b' t')) =
        (α_ _ _ _).inv ≫ (g a b a' b' ⊗ₘ fundTensorId q n t t') ≫
          (α_ _ _ _).hom)
    (hG₁ : ∀ {m : ℕ} (i : ℕ) (h : i + 1 < m + 2 - 1) (a a' : ℕ) (t t' : Fin (m + 1) → ℕ),
      G ⟨i + 1, h⟩ (finCons a t) (finCons a' t') =
        fundStrandId q n a a' ⊗ₘ G ⟨i, by omega⟩ t t') :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k l : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (hl : ∀ j, l j ≤ n),
      (gammaSpiderUpTensorIso hq n k hk).inv ≫ ((gammaFunctor hq n).map (F p k l)).hom ≫
          (gammaSpiderUpTensorIso hq n l hl).hom = G p k l
  | 0, p, _, _, _, _ => p.elim0
  | 1, p, _, _, _, _ => p.elim0
  | m + 2, ⟨0, hp⟩, k, l, hk, hl => by
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    obtain ⟨a', l, rfl⟩ := exists_eq_finCons l
    obtain ⟨b', t', rfl⟩ := exists_eq_finCons l
    rw [hF₀, hG₀]
    by_cases ht : t = t'
    · subst ht
      rw [idOrZero_self, fundTensorId_self, tensorHom_id, tensorHom_id]
      exact gammaSpiderUpTensorIso_conj_assoc hq n t (hk 0) (hk 1) (hl 0) (hl 1) hk hl _ _
        (hfg (hk 0) (hk 1) (hl 0) (hl 1))
    · rw [idOrZero_of_ne _ ht, fundTensorId_eq_zero n ht]
      simp only [MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero]
      exact gammaSpiderUpTensorIso_conj_zero hq n _ _ hk hl
  | m + 2, ⟨i + 1, hi⟩, k, l, hk, hl => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    obtain ⟨a', t', rfl⟩ := exists_eq_finCons l
    rw [hF₁, hG₁]
    by_cases ha : a = a'
    · subst ha
      rw [idOrZero_self, fundStrandId_self, id_tensorHom, id_tensorHom]
      exact (gammaSpiderUpTensorIso_conj_whiskerLeft hq n a t t' hk hl _).trans
        (congrArg (fundObj K q n a ◁ ·)
          (gamma_map_tensorRung hq n f g hfg F G hF₀ hF₁ hG₀ hG₁ ⟨i, by omega⟩ t t'
            (fun j ↦ hk j.succ) (fun j ↦ hl j.succ)))
    · rw [idOrZero_of_ne _ ha, fundStrandId_eq_zero ha]
      rw [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.zero_tensor]
      exact gammaSpiderUpTensorIso_conj_zero hq n _ _ hk hl

/-- Under `gammaSpiderUpTensorIso`, the functor $\Gamma_n$ carries the multi-strand rung
$F_p^{(r)} : \underline{k} \to \underline{l}$ of the spider to the rung `repTensorRungF` on tensor
products of fundamental representations, for all tuples of labels in $[0, n]$. -/
theorem gamma_map_spiderTensorRungF (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (hl : ∀ j, l j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv ≫
        ((gammaFunctor hq n).map (spiderTensorRungF K q n p r k l)).hom ≫
        (gammaSpiderUpTensorIso hq n l hl).hom =
      repTensorRungF q n p r k l :=
  gamma_map_tensorRung hq n (fun a b a' b' ↦ Spider.rungF K q n r a b a' b')
    (fun a b a' b' ↦ qExtRungF q n r a b a' b')
    (fun ha hb ha' hb' ↦ gammaStrandIso_conj_rungF hq ha hb ha' hb')
    (fun p k l ↦ spiderTensorRungF K q n p r k l)
    (fun p k l ↦ repTensorRungF q n p r k l)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun h _ _ _ _ _ _ ↦ repTensorRungF_head n h r _ _)
    (fun _ h _ _ _ _ ↦ repTensorRungF_tail n h r _ _) p k l hk hl

/-- Under `gammaSpiderUpTensorIso`, the functor $\Gamma_n$ carries the multi-strand rung
$E_p^{(r)} : \underline{k} \to \underline{l}$ of the spider to the rung `repTensorRungE` on tensor
products of fundamental representations, for all tuples of labels in $[0, n]$. -/
theorem gamma_map_spiderTensorRungE (hq : IsGenericQuantumParameter q) (n : ℕ) {m : ℕ}
    (p : Fin (m - 1)) (r : ℕ) (k l : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (hl : ∀ j, l j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv ≫
        ((gammaFunctor hq n).map (spiderTensorRungE K q n p r k l)).hom ≫
        (gammaSpiderUpTensorIso hq n l hl).hom =
      repTensorRungE q n p r k l :=
  gamma_map_tensorRung hq n (fun a b a' b' ↦ Spider.rungE K q n r a b a' b')
    (fun a b a' b' ↦ qExtRungE q n r a b a' b')
    (fun ha hb ha' hb' ↦ gammaStrandIso_conj_rungE hq ha hb ha' hb')
    (fun p k l ↦ spiderTensorRungE K q n p r k l)
    (fun p k l ↦ repTensorRungE q n p r k l)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun h _ _ _ _ _ _ ↦ repTensorRungE_head n h r _ _)
    (fun _ h _ _ _ _ ↦ repTensorRungE_tail n h r _ _) p k l hk hl

end GammaOnLadders

/-! ### 2. Commutativity $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ (Proposition 5.2.2) -/

section PropCommutes

variable {K : Type u} [Field K]

/-- On an $n$-bounded weight the strand labels `weightLabel n k` used by $\Phi_m^n$ agree with the
labels `fun j ↦ (k j).toNat` used by $\Psi_m^n$. -/
private theorem phiObj_of_isNBounded {q : K} {m n : ℕ} {k : GlWeight m}
    (hk : IsNBounded n k) :
    phiObj K q m n k = fundTensorObj K q n (fun j ↦ (k j).toNat) := by
  rw [phiObj, weightLabel_of_isNBounded hk]

/-- The component at $\underline{k}$ of the natural isomorphism of Proposition 5.2.2 of
`arXiv:1210.6437v4`: the canonical identification of $\Gamma_n(\Psi_m^n(\underline{k}))$ with
the tensor product $\Phi_m^n(\underline{k}) = \bigwedge_q^{k_1} \mathbb{C}_q^n \otimes \cdots
\otimes \bigwedge_q^{k_m} \mathbb{C}_q^n$ of fundamental representations, for an $n$-bounded
weight $\underline{k}$. It is the image under $\Gamma_n$ of the identification
`psiFunctorObjIso` of $\Psi_m^n(\underline{k})$ with $k_1^+ \otimes \cdots \otimes k_m^+$,
followed by the tensorator `gammaSpiderUpTensorIso` of $\Gamma_n$ on tensor products of upward
strands. -/
def psiGammaObjIsoPhiObj {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (X : DotUqGlNBounded K q m n) :
    ((psiFunctor K q m n ⋙ gammaFunctor hq n ⋙ (repSLnProp K q n).ι).obj X) ≅
      ((dotNBoundedIncl K q m n ⋙ phiTruncFunctor hq m n).obj X) :=
  ((gammaFunctor hq n ⋙ (repSLnProp K q n).ι).mapIso
      (psiFunctorObjIso X)) ≪≫
    gammaSpiderUpTensorIso hq n (fun j ↦ (X.weight j).toNat)
      (toNat_le_of_isNBounded X.isNBounded_weight) ≪≫
    (eqToIso (phiObj_of_isNBounded X.isNBounded_weight)).symm

/-- The components of `psiCompGammaIsoPhi` are natural with respect to a morphism `f` of the
ladder category whose images under $\Gamma_n \circ \Psi_m^n$ and under $\Phi_m^n$ are both given
by one family `g` of morphisms between tensor products of fundamental representations. -/
private theorem psiGammaObjIsoPhiObj_naturality {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} {X Y : LadderCat K m n} (f : X ⟶ Y)
    (g : ∀ a b : Fin m → ℕ,
      fundTensorObj K q n a ⟶ fundTensorObj K q n b)
    (hγ : (gammaSpiderUpTensorIso hq n X.labels X.labels_le).inv ≫
        ((gammaFunctor hq n).map ((ladderToSpider K q m n).map f)).hom ≫
        (gammaSpiderUpTensorIso hq n Y.labels Y.labels_le).hom = g X.labels Y.labels)
    (hφ : (phiTruncFunctor hq m n).map ((dotNBoundedIncl K q m n).map
        ((ladderToDotNBounded K q m n).map f)) =
      g (weightLabel n X.weight) (weightLabel n Y.weight)) :
    (ladderToDotNBounded K q m n ⋙ psiFunctor K q m n ⋙ gammaFunctor hq n ⋙
        (repSLnProp K q n).ι).map f ≫
      (psiGammaObjIsoPhiObj hq m n ((ladderToDotNBounded K q m n).obj Y)).hom =
    (psiGammaObjIsoPhiObj hq m n ((ladderToDotNBounded K q m n).obj X)).hom ≫
      (ladderToDotNBounded K q m n ⋙ dotNBoundedIncl K q m n ⋙
        phiTruncFunctor hq m n).map f := by
  obtain ⟨⟨k, hk⟩⟩ := X
  obtain ⟨⟨l, hl⟩⟩ := Y
  let hq' := hq.sub_inv_ne_zero
  let G := gammaFunctor hq n ⋙ (repSLnProp K q n).ι
  let kn : Fin m → ℕ := fun j ↦ (k j).toNat
  let ln : Fin m → ℕ := fun j ↦ (l j).toNat
  let eX : (psiFunctor K q m n).obj (DotUqGlNBounded.ofWeight k hk) ≅
      spiderUpTensor K q n kn := psiFunctorObjIso (DotUqGlNBounded.ofWeight k hk)
  let eY : (psiFunctor K q m n).obj (DotUqGlNBounded.ofWeight l hl) ≅
      spiderUpTensor K q n ln := psiFunctorObjIso (DotUqGlNBounded.ofWeight l hl)
  let φ : (DotUqGlNBounded.ofWeight k hk : DotUqGlNBounded K q m n) ⟶
      DotUqGlNBounded.ofWeight l hl := (ladderToDotNBounded K q m n).map f
  let s : spiderUpTensor K q n kn ⟶ spiderUpTensor K q n ln :=
    (ladderToSpider K q m n).map f
  have e1 : (psiFunctor K q m n).map φ ≫ eY.hom = eX.hom ≫ s :=
    (Iso.inv_comp_eq _).mp (psiFunctor_map_ladderToDot f)
  have e2 : G.map s ≫ (gammaSpiderUpTensorIso hq n ln (toNat_le_of_isNBounded hl)).hom =
      (gammaSpiderUpTensorIso hq n kn (toNat_le_of_isNBounded hk)).hom ≫ g kn ln :=
    (Iso.inv_comp_eq _).mp hγ
  have e3 : ∀ {a a' b b' : Fin m → ℕ} (ha : a' = a) (hb : b' = b)
      (h₁ : fundTensorObj K q n b' = fundTensorObj K q n b)
      (h₂ : fundTensorObj K q n a' = fundTensorObj K q n a),
      g a b ≫ (eqToIso h₁).inv = (eqToIso h₂).inv ≫ g a' b' := by
    intro a a' b b' ha hb h₁ h₂
    subst ha hb
    simp
  have hfinal : G.map ((psiFunctor K q m n).map φ) ≫ (G.map eY.hom ≫
        (gammaSpiderUpTensorIso hq n ln (toNat_le_of_isNBounded hl)).hom ≫
        (eqToIso (phiObj_of_isNBounded hl)).inv) =
      (G.map eX.hom ≫ (gammaSpiderUpTensorIso hq n kn (toNat_le_of_isNBounded hk)).hom ≫
        (eqToIso (phiObj_of_isNBounded hk)).inv) ≫ g (weightLabel n k) (weightLabel n l) := by
    rw [← Category.assoc, ← G.map_comp, e1, G.map_comp, Category.assoc,
      ← Category.assoc (G.map s), e2]
    simp only [Category.assoc]
    rw [e3 (weightLabel_of_isNBounded hk) (weightLabel_of_isNBounded hl)]
  exact hfinal.trans (congrArg _ hφ.symm)

/-- **Proposition 5.2.2 (`prop:commutes`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
the right square of diagram (5.6) commutes up to a canonical natural isomorphism
$$\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$$
on the full subcategory `DotUqGlNBounded K q m n` of $n$-bounded weights. -/
def psiCompGammaIsoPhi {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (psiFunctor K q m n ⋙ gammaFunctor hq n ⋙ (repSLnProp K q n).ι) ≅
      (dotNBoundedIncl K q m n ⋙ phiTruncFunctor hq m n) :=
  NatIso.ofComponents (psiGammaObjIsoPhiObj hq m n) fun {X Y} f ↦ by
    induction X using DotUqGlNBounded.ind with | _ kX hkX
    induction Y using DotUqGlNBounded.ind with | _ kY hkY
    have : (ladderToDotNBounded K q m n).Full := ladderToDotNBounded_full K q m n
    obtain ⟨g, hg⟩ := (ladderToDotNBounded K q m n).map_surjective
      (X := LadderCat.ofWeight kX hkX) (Y := LadderCat.ofWeight kY hkY) f
    rw [← hg]
    exact LadderCat.naturality_of_generators
      (F := ladderToDotNBounded K q m n ⋙ psiFunctor K q m n ⋙ gammaFunctor hq n ⋙
        (repSLnProp K q n).ι)
      (G := ladderToDotNBounded K q m n ⋙ dotNBoundedIncl K q m n ⋙
        phiTruncFunctor hq m n)
      (fun X ↦ (psiGammaObjIsoPhiObj hq m n ((ladderToDotNBounded K q m n).obj X)).hom)
      (fun i r X Y ↦ psiGammaObjIsoPhiObj_naturality hq _ (repTensorRungF q n i r)
        (by rw [ladderToSpider_map_ladderF]
            exact gamma_map_spiderTensorRungF hq n i r _ _ X.labels_le Y.labels_le)
        (by rw [ladderToDotNBounded_map_ladderF]
            exact phiTruncFunctor_map_divE hq i r X.weight Y.weight))
      (fun i r X Y ↦ psiGammaObjIsoPhiObj_naturality hq _ (repTensorRungE q n i r)
        (by rw [ladderToSpider_map_ladderE]
            exact gamma_map_spiderTensorRungE hq n i r _ _ X.labels_le Y.labels_le)
        (by rw [ladderToDotNBounded_map_ladderE]
            exact phiTruncFunctor_map_divF hq i r X.weight Y.weight)) g

/-- The components of the natural isomorphism $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ of
Proposition 5.2.2 are the identifications `psiGammaObjIsoPhiObj`. -/
@[simp]
theorem psiCompGammaIsoPhi_hom_app {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (X : DotUqGlNBounded K q m n) :
    (psiCompGammaIsoPhi hq m n).hom.app X = (psiGammaObjIsoPhiObj hq m n X).hom :=
  by
  rfl

/-- The components of the inverse of the natural isomorphism $\Gamma_n \circ \Psi_m^n \cong
\Phi_m^n$ of Proposition 5.2.2 are the inverses of the identifications
`psiGammaObjIsoPhiObj`. -/
@[simp]
theorem psiCompGammaIsoPhi_inv_app {q : K} (hq : IsGenericQuantumParameter q) (m n : ℕ)
    (X : DotUqGlNBounded K q m n) :
    (psiCompGammaIsoPhi hq m n).inv.app X = (psiGammaObjIsoPhiObj hq m n X).inv :=
  by
  rfl

end PropCommutes

end Papers.arxiv_1210_6437

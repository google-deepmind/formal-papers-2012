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

1. **`gammaSpiderUpTensorIso`**, **`gamma_map_spiderTensorLadderF_one`**, and
   **`gamma_map_spiderTensorLadderE_one`**: constructs the canonical isomorphism identifying
   `((gammaFunctor hq n).obj (spiderUpTensor K q n k)).obj` with `fundTensorObj` and shows
   that `gammaFunctor` transports `spiderTensorLadderF/E ... 1` to `repTensorLadderF/E`.
2. **`psiCompGammaIsoPhi`** (**Proposition 5.2.2 `prop:commutes`**): constructs the natural
   isomorphism $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ on `DotUqGlNBounded K (u : K) m n`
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
    ((gammaFunctor hq n).obj (Spider.strandObj K q n k .up)).obj ≅
      fundObj hq.sub_inv_ne_zero n k :=
  strandIso hq.sub_inv_ne_zero n k hk

private theorem comp_assoc_mid3 {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    (a ≫ b) ≫ c ≫ d ≫ e = a ≫ (b ≫ c ≫ d) ≫ e := by
  simp only [Category.assoc]

private theorem comp_assoc_mid3_right {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    a ≫ (b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

private theorem comp_assoc3_right {C : Type*} [Category* C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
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
with `fundTensorObj hq.sub_inv_ne_zero n k`. -/
@[expose]
def gammaSpiderUpTensorIso (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n),
      ((gammaFunctor hq n).obj (spiderUpTensor K q n k)).obj ≅
        fundTensorObj hq.sub_inv_ne_zero n k
  | 0, _, _ =>
    ((repSLnProp hq.sub_inv_ne_zero n).ι.mapIso (εIso (gammaFunctor hq n)).symm)
  | _ + 1, k, hk =>
    ((repSLnProp hq.sub_inv_ne_zero n).ι.mapIso
      (μIso (gammaFunctor hq n) (Spider.strandObj K q n (k 0) .up)
        (spiderUpTensor K q n (fun j ↦ k j.succ))).symm) ≪≫
    (gammaStrandIso hq n (k 0) (hk 0) ⊗ᵢ
      gammaSpiderUpTensorIso hq n (fun j ↦ k j.succ) (fun j ↦ hk j.succ))

private theorem gammaSpiderUpTensorIso_succ_hom (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (hk : ∀ j, k j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).hom =
      (δ (gammaFunctor hq n) (Spider.strandObj K q n (k 0) .up)
        (spiderUpTensor K q n (fun j ↦ k j.succ))).hom ≫
      ((gammaStrandIso hq n (k 0) (hk 0)).hom ⊗ₘ
        (gammaSpiderUpTensorIso hq n (fun j ↦ k j.succ) (fun j ↦ hk j.succ)).hom) := rfl

private theorem gammaSpiderUpTensorIso_succ_inv (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (hk : ∀ j, k j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv =
      ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
        (gammaSpiderUpTensorIso hq n (fun j ↦ k j.succ) (fun j ↦ hk j.succ)).inv) ≫
      (μ (gammaFunctor hq n) (Spider.strandObj K q n (k 0) .up)
        (spiderUpTensor K q n (fun j ↦ k j.succ))).hom := rfl

private theorem gammaSpiderUpTensorIso_cons_hom (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a t j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a t) hk).hom =
      (δ (gammaFunctor hq n) (Spider.strandObj K q n a .up)
        (spiderUpTensor K q n t)).hom ≫
      ((gammaStrandIso hq n a (hk 0)).hom ⊗ₘ
        (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ)).hom) := rfl

private theorem gammaSpiderUpTensorIso_succ2_inv (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (k : Fin (m + 2) → ℕ) (hk : ∀ j, k j ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv =
      ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
        ((gammaStrandIso hq n (k 1) (hk 1)).inv ⊗ₘ
          (gammaSpiderUpTensorIso hq n (fun j ↦ k j.succ.succ) (fun j ↦ hk j.succ.succ)).inv)) ≫
      ((gammaFunctor hq n).obj (Spider.strandObj K q n (k 0) .up)).obj ◁
        (μ (gammaFunctor hq n) (Spider.strandObj K q n (k 1) .up)
          (spiderUpTensor K q n (fun j ↦ k j.succ.succ))).hom ≫
      (μ (gammaFunctor hq n) (Spider.strandObj K q n (k 0) .up)
        (Spider.strandObj K q n (k 1) .up ⊗
          spiderUpTensor K q n (fun j ↦ k j.succ.succ))).hom :=
  (congrArg (· ≫ _) (tensorHom_comp_whiskerLeft _ _ _)).trans (Category.assoc _ _ _)

private theorem gammaSpiderUpTensorIso_cons2_hom (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) (hk : ∀ j, finCons a (finCons b t) j ≤ n) :
    (gammaSpiderUpTensorIso hq n (finCons a (finCons b t)) hk).hom =
      (δ (gammaFunctor hq n) (Spider.strandObj K q n a .up)
        (Spider.strandObj K q n b .up ⊗ spiderUpTensor K q n t)).hom ≫
      ((gammaFunctor hq n).obj (Spider.strandObj K q n a .up)).obj ◁
        (δ (gammaFunctor hq n) (Spider.strandObj K q n b .up)
          (spiderUpTensor K q n t)).hom ≫
      ((gammaStrandIso hq n a (hk 0)).hom ⊗ₘ
        ((gammaStrandIso hq n b (hk 1)).hom ⊗ₘ
          (gammaSpiderUpTensorIso hq n t (fun j ↦ hk j.succ.succ)).hom)) :=
  congrArg (_ ≫ ·) (whiskerLeft_comp_tensorHom _ _ _)

private theorem repSLn_hom_comp {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {A B C : RepSLn hq n} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private theorem repSLn_hom_whiskerLeft {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    (A : RepSLn hq n) {B C : RepSLn hq n} (f : B ⟶ C) :
    (A ◁ f).hom = A.obj ◁ f.hom := rfl

private theorem repSLn_hom_whiskerRight {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {A B : RepSLn hq n} (f : A ⟶ B) (C : RepSLn hq n) :
    (f ▷ C).hom = f.hom ▷ C.obj := rfl

private theorem repSLn_hom_associator_hom {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    (A B C : RepSLn hq n) :
    (α_ A B C).hom.hom = (α_ A.obj B.obj C.obj).hom := rfl

private theorem repSLn_hom_associator_inv {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    (A B C : RepSLn hq n) :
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

/-- Decompose `eqToIso` on a one-step tensor product `fundObj ⊗ fundTensorObj`. -/
theorem eqToIso_fundTensorObj_cons {hq : q - q⁻¹ ≠ 0} {n m : ℕ} {a₁ a₂ : ℕ}
    {t₁ t₂ : Fin m → ℕ} (ha : a₁ = a₂) (ht : t₁ = t₂) :
    (eqToIso (show fundObj hq n a₁ ⊗ fundTensorObj hq n t₁ =
      fundObj hq n a₂ ⊗ fundTensorObj hq n t₂ by rw [ha, ht])).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq n) ht)).hom := by
  subst ha ht; simp

/-- Decompose `eqToIso` on a two-step tensor product `fundObj ⊗ (fundObj ⊗ fundTensorObj)`. -/
theorem eqToIso_fundTensorObj_cons2 {hq : q - q⁻¹ ≠ 0} {n m : ℕ} {a₁ a₂ b₁ b₂ : ℕ}
    {t₁ t₂ : Fin m → ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    (eqToIso (show fundObj hq n a₁ ⊗ (fundObj hq n b₁ ⊗ fundTensorObj hq n t₁) =
      fundObj hq n a₂ ⊗ (fundObj hq n b₂ ⊗ fundTensorObj hq n t₂) by rw [ha, hb, ht])).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) hb)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n) ht)).hom) := by
  subst ha hb ht; simp

private theorem cancel_two_eqToIso {C : Type*} [Category* C] {A B D E : C}
    (f : A ⟶ B) (h1 : B = D) (h2 : D = E) :
    (f ≫ (eqToIso h1).hom ≫ (eqToIso h2).hom) ≫ (eqToIso h2).inv ≫ (eqToIso h1).inv = f := by
  subst h1 h2; simp

private theorem eqToIso_hom_inv_eq {C : Type*} [Category* C] {A B D : C}
    (h1 : A = B) (h2 : D = B) (h3 : A = D) :
    (eqToIso h1).hom ≫ (eqToIso h2).inv = (eqToIso h3).hom := by
  subst h1 h2; simp

/-- `gammaSpiderUpTensorIso` conjugates `gammaFunctor (spiderTensorLadderF ... 1)` to
`repTensorLadderF`. -/
theorem gamma_map_spiderTensorLadderF_one (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (p : Fin (m - 1))
      (h1 : 1 ≤ k ⟨p.val + 1, by omega⟩) (h2 : k ⟨p.val, by omega⟩ + 1 ≤ n),
      (gammaSpiderUpTensorIso hq n k hk).inv ≫
        ((gammaFunctor hq n).map (spiderTensorLadderF K q n k p 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (natWeightAddR k p 1) (by
          intro j; rw [natWeightAddR_apply]
          have := hk j; have := hk ⟨p.val + 1, by omega⟩
          split_ifs with c1 c2 <;> omega)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
          (natWeightAddR_one k p))).hom =
        repTensorLadderF hq.sub_inv_ne_zero n k p
  | 0, _, _, p, _, _ => Fin.elim0 p
  | 1, _, _, p, _, _ => Fin.elim0 p
  | m + 2, k, hk, ⟨0, _⟩, h1, h2 => by
    let hq' := hq.sub_inv_ne_zero
    let F := gammaFunctor hq n
    let tail : Fin m → ℕ := fun j ↦ k j.succ.succ
    have htail : ∀ j, tail j ≤ n := fun j ↦ hk j.succ.succ
    let T : Spider K q n := spiderUpTensor K q n tail
    let eT := gammaSpiderUpTensorIso hq n tail htail
    have hassoc := congrArg (fun g ↦ g.hom) (gamma_monoidal_assoc_conj hq n
      (T := T) (Spider.ladderF K q n (k 0) (k 1) 1))
    simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft, repSLn_hom_whiskerRight,
      repSLn_hom_associator_hom, repSLn_hom_associator_inv] at hassoc
    have hstep :
        ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
          ((gammaStrandIso hq n (k 1) (hk 1)).inv ⊗ₘ eT.inv)) ≫
        ((F.obj (Spider.strandObj K q n (k 0) .up)).obj ◁
          (μ F (Spider.strandObj K q n (k 1) .up) T).hom ≫
        (μ F (Spider.strandObj K q n (k 0) .up)
          (Spider.strandObj K q n (k 1) .up ⊗ T)).hom ≫
        (F.map (spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
        (δ F (Spider.strandObj K q n (k 0 + 1) .up)
          (Spider.strandObj K q n (k 1 - 1) .up ⊗ T)).hom ≫
        (F.obj (Spider.strandObj K q n (k 0 + 1) .up)).obj ◁
          (δ F (Spider.strandObj K q n (k 1 - 1) .up) T).hom) ≫
        ((gammaStrandIso hq n (k 0 + 1) h2).hom ⊗ₘ
          ((gammaStrandIso hq n (k 1 - 1) (by have := hk 1; omega)).hom ⊗ₘ eT.hom)) =
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) (fundTensorObj hq' n tail)).inv ≫
        (repLadderF hq' n (k 0) (k 1) 1 ▷ fundTensorObj hq' n tail) ≫
        (α_ (fundObj hq' n (k 0 + 1)) (fundObj hq' n (k 1 - 1))
          (fundTensorObj hq' n tail)).hom := by
      have hmid :
          (F.obj (Spider.strandObj K q n (k 0) .up)).obj ◁
            (μ F (Spider.strandObj K q n (k 1) .up) T).hom ≫
          (μ F (Spider.strandObj K q n (k 0) .up)
            (Spider.strandObj K q n (k 1) .up ⊗ T)).hom ≫
          (F.map (spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
          (δ F (Spider.strandObj K q n (k 0 + 1) .up)
            (Spider.strandObj K q n (k 1 - 1) .up ⊗ T)).hom ≫
          (F.obj (Spider.strandObj K q n (k 0 + 1) .up)).obj ◁
            (δ F (Spider.strandObj K q n (k 1 - 1) .up) T).hom =
          (α_ _ _ _).inv ≫
            (((μ F _ _).hom ≫ (F.map (Spider.ladderF K q n (k 0) (k 1) 1)).hom ≫
              (δ F _ _).hom) ▷ (F.obj T).obj) ≫
            (α_ _ _ _).hom := hassoc
      refine (congrArg (fun x ↦
        ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
          ((gammaStrandIso hq n (k 1) (hk 1)).inv ⊗ₘ eT.inv)) ≫ x ≫
        ((gammaStrandIso hq n (k 0 + 1) h2).hom ⊗ₘ
          ((gammaStrandIso hq n (k 1 - 1) (by have := hk 1; omega)).hom ⊗ₘ eT.hom))) hmid).trans ?_
      refine tensor_conj_assoc (gammaStrandIso hq n (k 0) (hk 0))
        (gammaStrandIso hq n (k 1) (hk 1)) eT
        (gammaStrandIso hq n (k 0 + 1) h2)
        (gammaStrandIso hq n (k 1 - 1) (by have := hk 1; omega)) _ _ ?_
      have hgf := gammaFree_map_ladderF hq' (hk 0) (hk 1) h1 h2
      have hgm : (F.map (Spider.ladderF K q n (k 0) (k 1) 1)).hom =
          ((gammaFree hq' n).map (FreeSpider.ladderF K n (k 0) (k 1) 1)).hom :=
        congrArg (fun g ↦ g.hom)
          (gammaFunctor_map_toSpider hq n (FreeSpider.ladderF K n (k 0) (k 1) 1))
      have hgf' : ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
            (gammaStrandIso hq n (k 1) (hk 1)).inv) ≫
          ((μ F (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)).hom ≫
            ((gammaFree hq' n).map (FreeSpider.ladderF K n (k 0) (k 1) 1)).hom ≫
            (δ F (Spider.strandObj K q n (k 0 + 1) .up)
              (Spider.strandObj K q n (k 1 - 1) .up)).hom) ≫
          ((gammaStrandIso hq n (k 0 + 1) h2).hom ⊗ₘ
            (gammaStrandIso hq n (k 1 - 1) (by have := hk 1; omega)).hom) =
          repLadderF hq' n (k 0) (k 1) 1 :=
        (comp_assoc_mid3_right _ _ _ _ _).trans hgf
      exact (congrArg (fun x ↦
        ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ (gammaStrandIso hq n (k 1) (hk 1)).inv) ≫
          ((μ F _ _).hom ≫ x ≫ (δ F _ _).hom) ≫
        ((gammaStrandIso hq n (k 0 + 1) h2).hom ⊗ₘ
          (gammaStrandIso hq n (k 1 - 1) (by have := hk 1; omega)).hom)) hgm).trans hgf'
    rw [repTensorLadderF_zero hq' k ⟨0, Nat.succ_pos _⟩ rfl]
    -- Fold `F`/`hq'`, unfold `natWeightAddR`, and expand `eqToIso` for `cons2` lemma
    change (gammaSpiderUpTensorIso hq n k hk).inv ≫
      (F.map (spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
      (gammaSpiderUpTensorIso hq n (finCons (k 0 + 1) (finCons (k 1 - 1) tail)) _).hom ≫
      (eqToIso (show fundObj hq' n (k 0 + 1) ⊗
          (fundObj hq' n (k 1 - 1) ⊗ fundTensorObj hq' n tail) =
        fundObj hq' n (natWeightAdd k ⟨0, Nat.succ_pos _⟩ 0) ⊗
          (fundObj hq' n (natWeightAdd k ⟨0, Nat.succ_pos _⟩ 1) ⊗
            fundTensorObj hq' n (fun j ↦ natWeightAdd k ⟨0, Nat.succ_pos _⟩ j.succ.succ)) by
        rw [natWeightAdd_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl,
          natWeightAdd_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl,
          natWeightAdd_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl])).hom = _
    rw [eqToIso_fundTensorObj_cons2
      (natWeightAdd_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightAdd_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightAdd_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl).symm]
    have hpre : (gammaSpiderUpTensorIso hq n k hk).inv ≫
        (F.map (spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons (k 0 + 1) (finCons (k 1 - 1) tail))
          (Fin.cases h2 (Fin.cases (by simp only [finCons_zero, finCons_succ]; have := hk 1; omega)
            htail))).hom =
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) (fundTensorObj hq' n tail)).inv ≫
        (repLadderF hq' n (k 0) (k 1) 1 ▷ fundTensorObj hq' n tail) ≫
        (α_ (fundObj hq' n (k 0 + 1)) (fundObj hq' n (k 1 - 1))
          (fundTensorObj hq' n tail)).hom := by
      have hinv := gammaSpiderUpTensorIso_succ2_inv hq n k hk
      have hhom := gammaSpiderUpTensorIso_cons2_hom hq n (k 0 + 1) (k 1 - 1) tail
        (Fin.cases h2 (Fin.cases (by simp only [finCons_zero, finCons_succ]; have := hk 1; omega)
          htail))
      exact (congrArg (· ≫ _) hinv).trans
        ((congrArg (_ ≫ _ ≫ ·) hhom).trans ((comp_assoc_sandwich5 _ _ _ _ _ _ _).trans hstep))
    exact (comp_assoc3_right _ _ _ _).trans
      ((congrArg (· ≫ _) hpre).trans (comp_assoc3_right _ _ _ _).symm)
  | m + 2, k, hk, ⟨i + 1, hi⟩, h1, h2 => by
    let hq' := hq.sub_inv_ne_zero
    let F := gammaFunctor hq n
    let p : Fin (m + 1) := ⟨i + 1, hi⟩
    let pi : Fin m := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    let tail : Fin (m + 1) → ℕ := fun j ↦ k j.succ
    have htail : ∀ j, tail j ≤ n := fun j ↦ hk j.succ
    have ih := gamma_map_spiderTensorLadderF_one hq n tail htail pi h1 h2
    have hwl := congrArg (fun g ↦ g.hom) (gamma_monoidal_whiskerLeft_conj hq n
      (A := Spider.strandObj K q n (k 0) .up) (spiderTensorLadderF K q n tail pi 1))
    simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft] at hwl
    have hhp : p.val ≠ 0 := Nat.succ_ne_zero i
    rw [repTensorLadderF_succ hq' k p hhp]
    -- Fold `F`/`hq'`, unfold `spiderTensorLadderF`/`natWeightAddR`, and expand `eqToIso`
    change (gammaSpiderUpTensorIso hq n k hk).inv ≫
      (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderF K q n tail pi 1)).hom ≫
      (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightAddR tail pi 1)) _).hom ≫
      (eqToIso (show fundObj hq' n (k 0) ⊗ fundTensorObj hq' n (natWeightAddR tail pi 1) =
        fundObj hq' n (natWeightAdd k p 0) ⊗
          fundTensorObj hq' n (fun j ↦ natWeightAdd k p j.succ) by
        rw [natWeightAdd_head_ne k p hhp, natWeightAdd_tail k p hhp,
          natWeightAddR_one tail pi]; rfl)).hom = _
    rw [eqToIso_fundTensorObj_cons
      (natWeightAdd_head_ne k p hhp).symm
      ((natWeightAddR_one tail pi).trans (natWeightAdd_tail k p hhp).symm)]
    have hfin : ∀ j, finCons (k 0) (natWeightAddR tail pi 1) j ≤ n := fun j ↦ by
      refine Fin.cases (hk 0) (fun j' ↦ ?_) j
      rw [finCons_succ, natWeightAddR_apply]
      have hj := htail j'
      split_ifs with c1 c2
      · subst c1; exact Nat.le_trans (Nat.sub_le _ _) hj
      · subst c2; exact h2
      · exact hj
    have hstep :
        (gammaSpiderUpTensorIso hq n k hk).inv ≫
        (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderF K q n tail pi 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightAddR tail pi 1)) hfin).hom =
        𝟙 (fundObj hq' n (k 0)) ⊗ₘ
          ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderF K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) := by
      have hmid_eq :
          ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
              (gammaSpiderUpTensorIso hq n tail htail).inv) ≫
            ((μ F (Spider.strandObj K q n (k 0) .up) (spiderUpTensor K q n tail)).hom ≫
              (F.map (Spider.strandObj K q n (k 0) .up ◁
                spiderTensorLadderF K q n tail pi 1)).hom ≫
              (δ F (Spider.strandObj K q n (k 0) .up)
                (spiderUpTensor K q n (natWeightAddR tail pi 1))).hom) ≫
            ((gammaStrandIso hq n (k 0) (hk 0)).hom ⊗ₘ
              (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
                (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) =
          𝟙 (fundObj hq' n (k 0)) ⊗ₘ
            ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
              (F.map (spiderTensorLadderF K q n tail pi 1)).hom ≫
              (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
                (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) :=
        (congrArg (fun x ↦
          ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
              (gammaSpiderUpTensorIso hq n tail htail).inv) ≫
            x ≫
          ((gammaStrandIso hq n (k 0) (hk 0)).hom ⊗ₘ
            (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom)) hwl).trans
          (tensor_conj_whiskerLeft (gammaStrandIso hq n (k 0) (hk 0))
            (gammaSpiderUpTensorIso hq n tail htail)
            (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)) _)
      rw [gammaSpiderUpTensorIso_succ_inv, gammaSpiderUpTensorIso_cons_hom]
      exact (comp_assoc_mid3 _ _ _ _ _).trans hmid_eq
    have hstep_post := congrArg (· ≫
      ((eqToIso (congrArg (fundObj hq' n) (natWeightAdd_head_ne k p hhp).symm)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq' n)
          ((natWeightAddR_one tail pi).trans (natWeightAdd_tail k p hhp).symm))).hom)) hstep
    have hgoal_L :
        (gammaSpiderUpTensorIso hq n k hk).inv ≫
        (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderF K q n tail pi 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightAddR tail pi 1)) hfin).hom ≫
        ((eqToIso (congrArg (fundObj hq' n) (natWeightAdd_head_ne k p hhp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq' n)
            ((natWeightAddR_one tail pi).trans (natWeightAdd_tail k p hhp).symm))).hom) =
        (𝟙 (fundObj hq' n (k 0)) ⊗ₘ
          ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderF K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom)) ≫
        ((eqToIso (congrArg (fundObj hq' n) (natWeightAdd_head_ne k p hhp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq' n)
            ((natWeightAddR_one tail pi).trans (natWeightAdd_tail k p hhp).symm))).hom) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans hstep_post)
    refine hgoal_L.trans ?_
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      ← eqToIso_hom_comp_hom (congrArg (fundTensorObj hq' n) (natWeightAddR_one tail pi))
        (congrArg (fundTensorObj hq' n) (natWeightAdd_tail k p hhp).symm)]
    have hright :
        ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderF K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightAddR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) ≫
          ((eqToIso (congrArg (fundTensorObj hq' n) (natWeightAddR_one tail pi))).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_tail k p hhp).symm)).hom) =
        repTensorLadderF hq' n tail pi ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAdd_tail k p hhp).symm)).hom := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (eqToIso _).hom]
      exact congrArg (· ≫ _) ih
    exact congrArg (_ ⊗ₘ ·) hright

/-- Base (`p = 0`) case of `gamma_map_spiderTensorLadderE_one`. -/
private theorem gamma_map_spiderTensorLadderE_one_zero (hq : IsGenericQuantumParameter q) (n : ℕ)
    {m : ℕ} (k : Fin (m + 2) → ℕ) (hk : ∀ j, k j ≤ n)
    (h1 : 1 ≤ k ⟨0, by omega⟩) (h2 : k ⟨1, by omega⟩ + 1 ≤ n) :
    (gammaSpiderUpTensorIso hq n k hk).inv ≫
      ((gammaFunctor hq n).map (spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
      (gammaSpiderUpTensorIso hq n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ 1) (by
        intro j; rw [natWeightSubR_apply]
        split_ifs with c1 c2
        · exact h2
        · exact Nat.le_trans (Nat.sub_le _ _) (hk _)
        · exact hk j)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
        (natWeightSubR_one k ⟨0, Nat.succ_pos _⟩))).hom =
      repTensorLadderE hq.sub_inv_ne_zero n k ⟨0, Nat.succ_pos _⟩ := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFunctor hq n
  let tail : Fin m → ℕ := fun j ↦ k j.succ.succ
  have htail : ∀ j, tail j ≤ n := fun j ↦ hk j.succ.succ
  let T : Spider K q n := spiderUpTensor K q n tail
  let eT := gammaSpiderUpTensorIso hq n tail htail
  have hassoc := congrArg (fun g ↦ g.hom) (gamma_monoidal_assoc_conj hq n
    (T := T) (Spider.ladderE K q n (k 0) (k 1) 1))
  simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft, repSLn_hom_whiskerRight,
    repSLn_hom_associator_hom, repSLn_hom_associator_inv] at hassoc
  have hstep :
      ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
        ((gammaStrandIso hq n (k 1) (hk 1)).inv ⊗ₘ eT.inv)) ≫
      ((F.obj (Spider.strandObj K q n (k 0) .up)).obj ◁
        (μ F (Spider.strandObj K q n (k 1) .up) T).hom ≫
      (μ F (Spider.strandObj K q n (k 0) .up)
        (Spider.strandObj K q n (k 1) .up ⊗ T)).hom ≫
      (F.map (spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
      (δ F (Spider.strandObj K q n (k 0 - 1) .up)
        (Spider.strandObj K q n (k 1 + 1) .up ⊗ T)).hom ≫
      (F.obj (Spider.strandObj K q n (k 0 - 1) .up)).obj ◁
        (δ F (Spider.strandObj K q n (k 1 + 1) .up) T).hom) ≫
      ((gammaStrandIso hq n (k 0 - 1) (by have := hk 0; omega)).hom ⊗ₘ
        ((gammaStrandIso hq n (k 1 + 1) h2).hom ⊗ₘ eT.hom)) =
      (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) (fundTensorObj hq' n tail)).inv ≫
      (repLadderE hq' n (k 0) (k 1) 1 ▷ fundTensorObj hq' n tail) ≫
      (α_ (fundObj hq' n (k 0 - 1)) (fundObj hq' n (k 1 + 1))
        (fundTensorObj hq' n tail)).hom := by
    have hmid :
        (F.obj (Spider.strandObj K q n (k 0) .up)).obj ◁
          (μ F (Spider.strandObj K q n (k 1) .up) T).hom ≫
        (μ F (Spider.strandObj K q n (k 0) .up)
          (Spider.strandObj K q n (k 1) .up ⊗ T)).hom ≫
        (F.map (spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
        (δ F (Spider.strandObj K q n (k 0 - 1) .up)
          (Spider.strandObj K q n (k 1 + 1) .up ⊗ T)).hom ≫
        (F.obj (Spider.strandObj K q n (k 0 - 1) .up)).obj ◁
          (δ F (Spider.strandObj K q n (k 1 + 1) .up) T).hom =
        (α_ _ _ _).inv ≫
          (((μ F _ _).hom ≫ (F.map (Spider.ladderE K q n (k 0) (k 1) 1)).hom ≫
            (δ F _ _).hom) ▷ (F.obj T).obj) ≫
          (α_ _ _ _).hom := hassoc
    refine (congrArg (fun x ↦
      ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
        ((gammaStrandIso hq n (k 1) (hk 1)).inv ⊗ₘ eT.inv)) ≫ x ≫
      ((gammaStrandIso hq n (k 0 - 1) (by have := hk 0; omega)).hom ⊗ₘ
        ((gammaStrandIso hq n (k 1 + 1) h2).hom ⊗ₘ eT.hom))) hmid).trans ?_
    refine tensor_conj_assoc (gammaStrandIso hq n (k 0) (hk 0))
      (gammaStrandIso hq n (k 1) (hk 1)) eT
      (gammaStrandIso hq n (k 0 - 1) (by have := hk 0; omega))
      (gammaStrandIso hq n (k 1 + 1) h2) _ _ ?_
    have hge := gammaFree_map_ladderE hq' (hk 0) (hk 1) h1 h2
    have hgm : (F.map (Spider.ladderE K q n (k 0) (k 1) 1)).hom =
        ((gammaFree hq' n).map (FreeSpider.ladderE K n (k 0) (k 1) 1)).hom :=
      congrArg (fun g ↦ g.hom)
        (gammaFunctor_map_toSpider hq n (FreeSpider.ladderE K n (k 0) (k 1) 1))
    have hge' : ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
          (gammaStrandIso hq n (k 1) (hk 1)).inv) ≫
        ((μ F (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)).hom ≫
          ((gammaFree hq' n).map (FreeSpider.ladderE K n (k 0) (k 1) 1)).hom ≫
          (δ F (Spider.strandObj K q n (k 0 - 1) .up)
            (Spider.strandObj K q n (k 1 + 1) .up)).hom) ≫
        ((gammaStrandIso hq n (k 0 - 1) (by have := hk 0; omega)).hom ⊗ₘ
          (gammaStrandIso hq n (k 1 + 1) h2).hom) =
        repLadderE hq' n (k 0) (k 1) 1 :=
      (comp_assoc_mid3_right _ _ _ _ _).trans hge
    exact (congrArg (fun x ↦
      ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ (gammaStrandIso hq n (k 1) (hk 1)).inv) ≫
        ((μ F _ _).hom ≫ x ≫ (δ F _ _).hom) ≫
      ((gammaStrandIso hq n (k 0 - 1) (by have := hk 0; omega)).hom ⊗ₘ
        (gammaStrandIso hq n (k 1 + 1) h2).hom)) hgm).trans hge'
  rw [repTensorLadderE_zero hq' k ⟨0, Nat.succ_pos _⟩ rfl]
  -- Fold `F`/`hq'`, unfold `natWeightSubR`, and expand `eqToIso` for `eqToIso_fundTensorObj_cons2`
  change (gammaSpiderUpTensorIso hq n k hk).inv ≫
    (F.map (spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
    (gammaSpiderUpTensorIso hq n (finCons (k 0 - 1) (finCons (k 1 + 1) tail)) _).hom ≫
    (eqToIso (show fundObj hq' n (k 0 - 1) ⊗
        (fundObj hq' n (k 1 + 1) ⊗ fundTensorObj hq' n tail) =
      fundObj hq' n (natWeightSub k ⟨0, Nat.succ_pos _⟩ 0) ⊗
        (fundObj hq' n (natWeightSub k ⟨0, Nat.succ_pos _⟩ 1) ⊗
          fundTensorObj hq' n (fun j ↦ natWeightSub k ⟨0, Nat.succ_pos _⟩ j.succ.succ)) by
      rw [natWeightSub_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl,
        natWeightSub_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl,
        natWeightSub_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl])).hom = _
  rw [eqToIso_fundTensorObj_cons2
    (natWeightSub_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl).symm
    (natWeightSub_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl).symm
    (natWeightSub_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl).symm]
  have hpre : (gammaSpiderUpTensorIso hq n k hk).inv ≫
      (F.map (spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1)).hom ≫
      (gammaSpiderUpTensorIso hq n (finCons (k 0 - 1) (finCons (k 1 + 1) tail))
        (Fin.cases (by simp only [finCons_zero]; have := hk 0; omega)
          (Fin.cases h2 htail))).hom =
      (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) (fundTensorObj hq' n tail)).inv ≫
      (repLadderE hq' n (k 0) (k 1) 1 ▷ fundTensorObj hq' n tail) ≫
      (α_ (fundObj hq' n (k 0 - 1)) (fundObj hq' n (k 1 + 1))
        (fundTensorObj hq' n tail)).hom := by
    have hinv := gammaSpiderUpTensorIso_succ2_inv hq n k hk
    have hhom := gammaSpiderUpTensorIso_cons2_hom hq n (k 0 - 1) (k 1 + 1) tail
      (Fin.cases (by simp only [finCons_zero]; have := hk 0; omega) (Fin.cases h2 htail))
    exact (congrArg (· ≫ _) hinv).trans
      ((congrArg (_ ≫ _ ≫ ·) hhom).trans ((comp_assoc_sandwich5 _ _ _ _ _ _ _).trans hstep))
  exact (comp_assoc3_right _ _ _ _).trans
    ((congrArg (· ≫ _) hpre).trans (comp_assoc3_right _ _ _ _).symm)

/-- `gammaSpiderUpTensorIso` conjugates `gammaFunctor (spiderTensorLadderE ... 1)` to
`repTensorLadderE`. -/
theorem gamma_map_spiderTensorLadderE_one (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (hk : ∀ j, k j ≤ n) (p : Fin (m - 1))
      (h1 : 1 ≤ k ⟨p.val, by omega⟩) (h2 : k ⟨p.val + 1, by omega⟩ + 1 ≤ n),
      (gammaSpiderUpTensorIso hq n k hk).inv ≫
        ((gammaFunctor hq n).map (spiderTensorLadderE K q n k p 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (natWeightSubR k p 1) (by
          intro j; rw [natWeightSubR_apply]
          have := hk j; have := hk ⟨p.val, by omega⟩
          split_ifs with c1 c2 <;> omega)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
          (natWeightSubR_one k p))).hom =
        repTensorLadderE hq.sub_inv_ne_zero n k p
  | 0, _, _, p, _, _ => Fin.elim0 p
  | 1, _, _, p, _, _ => Fin.elim0 p
  | _ + 2, k, hk, ⟨0, _⟩, h1, h2 =>
    gamma_map_spiderTensorLadderE_one_zero hq n k hk h1 h2
  | m + 2, k, hk, ⟨i + 1, hi⟩, h1, h2 => by
    let hq' := hq.sub_inv_ne_zero
    let F := gammaFunctor hq n
    let p : Fin (m + 1) := ⟨i + 1, hi⟩
    let pi : Fin m := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    let tail : Fin (m + 1) → ℕ := fun j ↦ k j.succ
    have htail : ∀ j, tail j ≤ n := fun j ↦ hk j.succ
    have ih := gamma_map_spiderTensorLadderE_one hq n tail htail pi h1 h2
    have hwl := congrArg (fun g ↦ g.hom) (gamma_monoidal_whiskerLeft_conj hq n
      (A := Spider.strandObj K q n (k 0) .up) (spiderTensorLadderE K q n tail pi 1))
    simp only [repSLn_hom_comp, repSLn_hom_whiskerLeft] at hwl
    have hhp : p.val ≠ 0 := Nat.succ_ne_zero i
    rw [repTensorLadderE_succ hq' k p hhp]
    -- Fold `F`/`hq'`, unfold `spiderTensorLadderE`/`natWeightSubR`, and expand `eqToIso`
    change (gammaSpiderUpTensorIso hq n k hk).inv ≫
      (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderE K q n tail pi 1)).hom ≫
      (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightSubR tail pi 1)) _).hom ≫
      (eqToIso (show fundObj hq' n (k 0) ⊗ fundTensorObj hq' n (natWeightSubR tail pi 1) =
        fundObj hq' n (natWeightSub k p 0) ⊗
          fundTensorObj hq' n (fun j ↦ natWeightSub k p j.succ) by
        rw [natWeightSub_head_ne k p hhp, natWeightSub_tail k p hhp,
          natWeightSubR_one tail pi]; rfl)).hom = _
    rw [eqToIso_fundTensorObj_cons
      (natWeightSub_head_ne k p hhp).symm
      ((natWeightSubR_one tail pi).trans (natWeightSub_tail k p hhp).symm)]
    have hfin : ∀ j, finCons (k 0) (natWeightSubR tail pi 1) j ≤ n := fun j ↦ by
      refine Fin.cases (hk 0) (fun j' ↦ ?_) j
      rw [finCons_succ, natWeightSubR_apply]
      have hj := htail j'
      split_ifs with c1 c2
      · subst c1; exact h2
      · subst c2; exact Nat.le_trans (Nat.sub_le _ _) hj
      · exact hj
    have hstep :
        (gammaSpiderUpTensorIso hq n k hk).inv ≫
        (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderE K q n tail pi 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightSubR tail pi 1)) hfin).hom =
        𝟙 (fundObj hq' n (k 0)) ⊗ₘ
          ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderE K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) := by
      have hmid_eq :
          ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
              (gammaSpiderUpTensorIso hq n tail htail).inv) ≫
            ((μ F (Spider.strandObj K q n (k 0) .up) (spiderUpTensor K q n tail)).hom ≫
              (F.map (Spider.strandObj K q n (k 0) .up ◁
                spiderTensorLadderE K q n tail pi 1)).hom ≫
              (δ F (Spider.strandObj K q n (k 0) .up)
                (spiderUpTensor K q n (natWeightSubR tail pi 1))).hom) ≫
            ((gammaStrandIso hq n (k 0) (hk 0)).hom ⊗ₘ
              (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
                (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) =
          𝟙 (fundObj hq' n (k 0)) ⊗ₘ
            ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
              (F.map (spiderTensorLadderE K q n tail pi 1)).hom ≫
              (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
                (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) :=
        (congrArg (fun x ↦
          ((gammaStrandIso hq n (k 0) (hk 0)).inv ⊗ₘ
              (gammaSpiderUpTensorIso hq n tail htail).inv) ≫
            x ≫
          ((gammaStrandIso hq n (k 0) (hk 0)).hom ⊗ₘ
            (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom)) hwl).trans
          (tensor_conj_whiskerLeft (gammaStrandIso hq n (k 0) (hk 0))
            (gammaSpiderUpTensorIso hq n tail htail)
            (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)) _)
      rw [gammaSpiderUpTensorIso_succ_inv, gammaSpiderUpTensorIso_cons_hom]
      exact (comp_assoc_mid3 _ _ _ _ _).trans hmid_eq
    have hstep_post := congrArg (· ≫
      ((eqToIso (congrArg (fundObj hq' n) (natWeightSub_head_ne k p hhp).symm)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq' n)
          ((natWeightSubR_one tail pi).trans (natWeightSub_tail k p hhp).symm))).hom)) hstep
    have hgoal_L :
        (gammaSpiderUpTensorIso hq n k hk).inv ≫
        (F.map (Spider.strandObj K q n (k 0) .up ◁ spiderTensorLadderE K q n tail pi 1)).hom ≫
        (gammaSpiderUpTensorIso hq n (finCons (k 0) (natWeightSubR tail pi 1)) hfin).hom ≫
        ((eqToIso (congrArg (fundObj hq' n) (natWeightSub_head_ne k p hhp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq' n)
            ((natWeightSubR_one tail pi).trans (natWeightSub_tail k p hhp).symm))).hom) =
        (𝟙 (fundObj hq' n (k 0)) ⊗ₘ
          ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderE K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom)) ≫
        ((eqToIso (congrArg (fundObj hq' n) (natWeightSub_head_ne k p hhp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq' n)
            ((natWeightSubR_one tail pi).trans (natWeightSub_tail k p hhp).symm))).hom) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans hstep_post)
    refine hgoal_L.trans ?_
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      ← eqToIso_hom_comp_hom (congrArg (fundTensorObj hq' n) (natWeightSubR_one tail pi))
        (congrArg (fundTensorObj hq' n) (natWeightSub_tail k p hhp).symm)]
    have hright :
        ((gammaSpiderUpTensorIso hq n tail htail).inv ≫
            (F.map (spiderTensorLadderE K q n tail pi 1)).hom ≫
            (gammaSpiderUpTensorIso hq n (natWeightSubR tail pi 1)
              (fun j' ↦ by simpa [finCons_succ] using hfin j'.succ)).hom) ≫
          ((eqToIso (congrArg (fundTensorObj hq' n) (natWeightSubR_one tail pi))).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_tail k p hhp).symm)).hom) =
        repTensorLadderE hq' n tail pi ≫
          (eqToIso (congrArg (fundTensorObj hq' n) (natWeightSub_tail k p hhp).symm)).hom := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (eqToIso _).hom]
      exact congrArg (· ≫ _) ih
    exact congrArg (_ ⊗ₘ ·) hright

end GammaOnLadders

/-! ### 2. Commutativity $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ (Proposition 5.2.2) -/

section PropCommutes

variable {K : Type u} [Field K]

private def psiGammaIsoPhiComp {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ)
    (X : DotUqGlNBounded K (u : K) m n) :
    ((psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι).obj X) ≅
      ((dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n).obj X) :=
  ((gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι).mapIso
      (psiFunctorObjIso hq X)) ≪≫
    gammaSpiderUpTensorIso hq n (fun j ↦ (dotTruncWeight X.obj j).toNat)
      (toNat_le_of_isNBounded X.property) ≪≫
    (eqToIso (phiObj_of_isNBounded hq.sub_inv_ne_zero X.property)).symm

private theorem gammaSpiderUpTensorIso_eqToHom {q : K} (hq : IsGenericQuantumParameter q)
    {m n : ℕ} {k₁ k₂ : Fin m → ℕ} (h : k₁ = k₂) (hk₁ : ∀ j, k₁ j ≤ n) (hk₂ : ∀ j, k₂ j ≤ n) :
    ((gammaFunctor hq n).map (eqToIso (congrArg (spiderUpTensor K q n) h)).hom).hom ≫
      (gammaSpiderUpTensorIso hq n k₂ hk₂).hom =
      (gammaSpiderUpTensorIso hq n k₁ hk₁).hom ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom := by
  subst h; simp

private theorem ladderToDotNBounded_map_eqToHom {q : K} {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (ladderToDotNBounded K q m n).map (eqToHom (ladder_ofWeight_eq h hk hl)) =
      eqToHom (dotNBounded_ofWeight_eq K q h hk hl) := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl

private theorem psiGammaIsoPhiComp_eqToHom {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    ((psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι).map
        (eqToHom (dotNBounded_ofWeight_eq K (u : K) h hk hl))) ≫
      (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight l hl)).hom =
    (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight k hk)).hom ≫
      ((dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n).map
        (eqToHom (dotNBounded_ofWeight_eq K (u : K) h hk hl))) := by
  subst h; simp

private theorem psiGammaIsoPhiComp_eDiv_natural {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (i : Fin (m - 1)) :
    ∀ (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)),
      ((psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι).map
          (DotUqGlNBounded.eDiv i r k hk hl)) ≫
        (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight (k + r • simpleRoot i) hl)).hom =
      (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight k hk)).hom ≫
        ((dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n).map
          (DotUqGlNBounded.eDiv i r k hk hl))
  | 0, k, hk, hl => by
    have heq : k + 0 • simpleRoot i = k := by simp
    have hrel := LadderRelPred.rungF_zero (K := K) (q := (u : K)) i k hk
    have hdot : DotUqGlNBounded.eDiv i 0 k hk hl =
        eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hk hl) := by
      have h0 := ladderToDotNBounded_vanishes (u : K) m n hrel
      rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id,
        ladderToDotNBounded_map_eqToHom heq] at h0
      have h1 : DotUqGlNBounded.eDiv (q := (u : K)) i 0 k hk hl ≫
          eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl hk) = 𝟙 _ := by
        simp only [ladderToDotNBounded, LadderCat.lift_map_rungF] at h0
        exact h0
      have h2 := congrArg (· ≫ eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hk hl)) h1
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp] using h2
    rw [hdot]
    exact psiGammaIsoPhiComp_eqToHom hq heq.symm hk hl
  | 1, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    let G := gammaFunctor hq n ⋙ (repSLnProp hq' n).ι
    have ⟨h1, h2⟩ := (isNBounded_add_nsmul_iff hk i 1).mp hl
    have hgamma := gamma_map_spiderTensorLadderF_one hq n (fun j ↦ (k j).toNat)
      (toNat_le_of_isNBounded hk) i h1 h2
    have hphi := phiTruncFunctor_map_eDiv_one hq k i hk hl
    have hpsi := congrArg G.map (psiFunctor_map_eDiv hq i 1 k hk hl)
    have hpsi' : G.map ((psiFunctor hq m n).map (DotUqGlNBounded.eDiv i 1 k hk hl)) ≫
        (G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight (k + 1 • simpleRoot i) hl))).hom =
        (G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫
        (G.map (spiderTensorLadderF K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
        G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
          (toNat_add_nsmul_simpleRoot hk hl).symm)).hom) := by
      have := congrArg (G.map (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk)).hom ≫ ·) hpsi
      rw [← G.map_comp, Iso.hom_inv_id_assoc, G.map_comp] at this
      exact this.trans (congrArg _ (G.map_comp _ _))
    have hcomb := hgamma.trans hphi.symm
    have hmid :
        (G.map (spiderTensorLadderF K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
          G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
            (toNat_add_nsmul_simpleRoot hk hl).symm)).hom) ≫
        (gammaSpiderUpTensorIso hq n (fun j ↦ ((k + 1 • simpleRoot i) j).toNat)
          (toNat_le_of_isNBounded hl)).hom ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).inv =
        (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv i 1 k)) := by
      have hle_add : ∀ j, natWeightAddR (fun j ↦ (k j).toNat) i 1 j ≤ n := fun j ↦ by
        rw [congrFun (toNat_add_nsmul_simpleRoot hk hl).symm j]
        exact toNat_le_of_isNBounded hl j
      have heq_iso : G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
            (toNat_add_nsmul_simpleRoot hk hl).symm)).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ ((k + 1 • simpleRoot i) j).toNat)
            (toNat_le_of_isNBounded hl)).hom =
          (gammaSpiderUpTensorIso hq n (natWeightAddR (fun j ↦ (k j).toNat) i 1) hle_add).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hk hl).symm)).hom :=
        gammaSpiderUpTensorIso_eqToHom hq (toNat_add_nsmul_simpleRoot hk hl).symm hle_add _
      rw [Category.assoc, ← Category.assoc (G.map (eqToIso _).hom), heq_iso, Category.assoc]
      have hstep := congrArg (fun g ↦
        (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫ g ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hk hl))).inv ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).inv) hcomb
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hstep
      have hR_simp := cancel_two_eqToIso
        ((phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv i 1 k)))
        (phiObj_of_isNBounded hq' hl)
        (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hk hl))
      have hL_simp :
          (eqToIso (congrArg (fundTensorObj hq' n)
              (natWeightAddR_one (fun j ↦ (k j).toNat) i))).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hk hl))).inv =
          (eqToIso (congrArg (fundTensorObj hq' n)
            (toNat_add_nsmul_simpleRoot hk hl).symm)).hom :=
        eqToIso_hom_inv_eq _ _ _
      exact (congrArg (fun x ↦
          G.map (spiderTensorLadderF K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
            (gammaSpiderUpTensorIso hq n (natWeightAddR (fun j ↦ (k j).toNat) i 1) hle_add).hom ≫
            x) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hL_simp))).symm.trans
        (hstep.trans (congrArg (fun x ↦
          (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
            (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫ x) hR_simp))
    have hL := congrArg (· ≫
      (gammaSpiderUpTensorIso hq n (fun j ↦ ((k + 1 • simpleRoot i) j).toNat)
        (toNat_le_of_isNBounded hl)).hom ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).inv) hpsi'
    have hR := congrArg
      ((G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫ ·) hmid
    have hfinal :
        G.map ((psiFunctor hq m n).map (DotUqGlNBounded.eDiv i 1 k hk hl)) ≫
          ((G.mapIso (psiFunctorObjIso hq
            (DotUqGlNBounded.ofWeight (k + 1 • simpleRoot i) hl))).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ ((k + 1 • simpleRoot i) j).toNat)
            (toNat_le_of_isNBounded hl)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hl)).inv) =
        ((G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hk)).inv) ≫
        (phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv i 1 k)) :=
      (Category.assoc _ _ _).symm.trans (hL.trans ((Category.assoc _ _ _).trans (hR.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)))
    exact hfinal
  | r + 2, k, hk, hl => by
    have ⟨h1, h2⟩ := (isNBounded_add_nsmul_iff hk i (r + 2)).mp hl
    have hm : IsNBounded n (k + (r + 1) • simpleRoot i) :=
      (isNBounded_add_nsmul_iff hk i (r + 1)).mpr ⟨by omega, by omega⟩
    have heq : k + (r + 1) • simpleRoot i + 1 • simpleRoot i = k + (r + 2) • simpleRoot i := by
      ext x; simp only [add_nsmul_simpleRoot_apply]; split_ifs <;> push_cast <;> ring
    have hl' : IsNBounded n (k + (r + 1) • simpleRoot i + 1 • simpleRoot i) := heq.symm ▸ hl
    have hrel := LadderRelPred.rel_div_F (K := K) (q := (u : K)) i (r + 1) 1 k hk hl'
    have h0 := ladderToDotNBounded_vanishes (u : K) m n hrel
    rw [Functor.map_sub, sub_eq_zero, dite_eq_left_of_eq_true (eq_true hm),
      Functor.map_comp, Functor.map_smul, Functor.map_comp,
      ladderToDotNBounded_map_eqToHom heq.symm] at h0
    let c : K := qBinom (u : K) (((r + 1) + 1 : ℕ) : ℤ) (r + 1)
    have hc : c ≠ 0 := by
      dsimp only [c]
      rw [← qBinom_symm hq (show r + 1 ≤ (r + 1) + 1 by omega),
        Nat.add_sub_cancel_left (r + 1) 1, qBinom_one_right hq.sub_inv_ne_zero]
      exact quantumInteger_ne_zero hq (by omega)
    let L := psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι
    let R := dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n
    have hrel_dot : c • DotUqGlNBounded.eDiv (q := (u : K)) i (r + 2) k hk hl =
        DotUqGlNBounded.eDiv i (r + 1) k hk hm ≫
        DotUqGlNBounded.eDiv i 1 (k + (r + 1) • simpleRoot i) hm hl' ≫
        eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl' hl) := by
      have h0' : DotUqGlNBounded.eDiv (q := (u : K)) i (r + 1) k hk hm ≫
          DotUqGlNBounded.eDiv i 1 (k + (r + 1) • simpleRoot i) hm hl' =
          c • (DotUqGlNBounded.eDiv i (r + 2) k hk hl ≫
            eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hl hl')) := by
        simp only [ladderToDotNBounded, LadderCat.lift_map_rungF] at h0
        exact h0
      have h0'' := congrArg (· ≫ eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl' hl)) h0'
      simpa only [Linear.smul_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using h0''.symm
    have hnat_c : c • (L.map (DotUqGlNBounded.eDiv i (r + 2) k hk hl) ≫
        (psiGammaIsoPhiComp hq m n
          (DotUqGlNBounded.ofWeight (k + (r + 2) • simpleRoot i) hl)).hom) =
        c • ((psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight k hk)).hom ≫
          R.map (DotUqGlNBounded.eDiv i (r + 2) k hk hl)) := by
      have ih1 := psiGammaIsoPhiComp_eDiv_natural hq i 1 (k + (r + 1) • simpleRoot i) hm hl'
      have ihr := psiGammaIsoPhiComp_eDiv_natural hq i (r + 1) k hk hm
      rw [← Linear.smul_comp, ← Linear.comp_smul, ← L.map_smul, ← R.map_smul, hrel_dot,
        L.map_comp, L.map_comp, R.map_comp, R.map_comp, Category.assoc, Category.assoc,
        psiGammaIsoPhiComp_eqToHom hq heq hl' hl,
        ← Category.assoc (L.map (DotUqGlNBounded.eDiv i 1 _ hm hl')), ih1,
        ← Category.assoc (L.map (DotUqGlNBounded.eDiv i (r + 1) k hk hm)),
        ← Category.assoc (L.map (DotUqGlNBounded.eDiv i (r + 1) k hk hm)), ihr]
      simp only [Category.assoc]; rfl
    have := congrArg (c⁻¹ • ·) hnat_c
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using this

private theorem psiGammaIsoPhiComp_fDiv_natural {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (i : Fin (m - 1)) :
    ∀ (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)),
      ((psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι).map
          (DotUqGlNBounded.fDiv i r k hk hl)) ≫
        (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight (k - r • simpleRoot i) hl)).hom =
      (psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight k hk)).hom ≫
        ((dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n).map
          (DotUqGlNBounded.fDiv i r k hk hl))
  | 0, k, hk, hl => by
    have heq : k - 0 • simpleRoot i = k := by simp
    have hrel := LadderRelPred.rungE_zero (K := K) (q := (u : K)) i k hk
    have hdot : DotUqGlNBounded.fDiv i 0 k hk hl =
        eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hk hl) := by
      have h0 := ladderToDotNBounded_vanishes (u : K) m n hrel
      rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id,
        ladderToDotNBounded_map_eqToHom heq] at h0
      have h1 : DotUqGlNBounded.fDiv (q := (u : K)) i 0 k hk hl ≫
          eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl hk) = 𝟙 _ := by
        simp only [ladderToDotNBounded, LadderCat.lift_map_rungE] at h0
        exact h0
      have h2 := congrArg (· ≫ eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hk hl)) h1
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp] using h2
    rw [hdot]
    exact psiGammaIsoPhiComp_eqToHom hq heq.symm hk hl
  | 1, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    let G := gammaFunctor hq n ⋙ (repSLnProp hq' n).ι
    have ⟨h1, h2⟩ := (isNBounded_sub_nsmul_iff hk i 1).mp hl
    have hgamma := gamma_map_spiderTensorLadderE_one hq n (fun j ↦ (k j).toNat)
      (toNat_le_of_isNBounded hk) i h1 h2
    have hphi := phiTruncFunctor_map_fDiv_one hq k i hk hl
    have hpsi := congrArg G.map (psiFunctor_map_fDiv hq i 1 k hk hl)
    have hpsi' : G.map ((psiFunctor hq m n).map (DotUqGlNBounded.fDiv i 1 k hk hl)) ≫
        (G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight (k - 1 • simpleRoot i) hl))).hom =
        (G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫
        (G.map (spiderTensorLadderE K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
        G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
          (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom) := by
      have := congrArg (G.map (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk)).hom ≫ ·) hpsi
      rw [← G.map_comp, Iso.hom_inv_id_assoc, G.map_comp] at this
      exact this.trans (congrArg _ (G.map_comp _ _))
    have hcomb := hgamma.trans hphi.symm
    have hmid :
        (G.map (spiderTensorLadderE K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
          G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
            (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom) ≫
        (gammaSpiderUpTensorIso hq n (fun j ↦ ((k - 1 • simpleRoot i) j).toNat)
          (toNat_le_of_isNBounded hl)).hom ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).inv =
        (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv i 1 k)) := by
      have hle_sub : ∀ j, natWeightSubR (fun j ↦ (k j).toNat) i 1 j ≤ n := fun j ↦ by
        rw [congrFun (toNat_sub_nsmul_simpleRoot hk hl).symm j]
        exact toNat_le_of_isNBounded hl j
      have heq_iso : G.map (eqToIso (congrArg (spiderUpTensor K (u : K) n)
            (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ ((k - 1 • simpleRoot i) j).toNat)
            (toNat_le_of_isNBounded hl)).hom =
          (gammaSpiderUpTensorIso hq n (natWeightSubR (fun j ↦ (k j).toNat) i 1) hle_sub).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom :=
        gammaSpiderUpTensorIso_eqToHom hq (toNat_sub_nsmul_simpleRoot hk hl).symm hle_sub _
      rw [Category.assoc, ← Category.assoc (G.map (eqToIso _).hom), heq_iso, Category.assoc]
      have hstep := congrArg (fun g ↦
        (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫ g ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hk hl))).inv ≫
        (eqToIso (phiObj_of_isNBounded hq' hl)).inv) hcomb
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hstep
      have hR_simp := cancel_two_eqToIso
        ((phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv i 1 k)))
        (phiObj_of_isNBounded hq' hl)
        (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hk hl))
      have hL_simp :
          (eqToIso (congrArg (fundTensorObj hq' n)
              (natWeightSubR_one (fun j ↦ (k j).toNat) i))).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hk hl))).inv =
          (eqToIso (congrArg (fundTensorObj hq' n)
            (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom :=
        eqToIso_hom_inv_eq _ _ _
      exact (congrArg (fun x ↦
          G.map (spiderTensorLadderE K (u : K) n (fun j ↦ (k j).toNat) i 1) ≫
            (gammaSpiderUpTensorIso hq n (natWeightSubR (fun j ↦ (k j).toNat) i 1) hle_sub).hom ≫
            x) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hL_simp))).symm.trans
        (hstep.trans (congrArg (fun x ↦
          (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
            (eqToIso (phiObj_of_isNBounded hq' hk)).inv ≫ x) hR_simp))
    have hL := congrArg (· ≫
      (gammaSpiderUpTensorIso hq n (fun j ↦ ((k - 1 • simpleRoot i) j).toNat)
        (toNat_le_of_isNBounded hl)).hom ≫
      (eqToIso (phiObj_of_isNBounded hq' hl)).inv) hpsi'
    have hR := congrArg
      ((G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫ ·) hmid
    have hfinal :
        G.map ((psiFunctor hq m n).map (DotUqGlNBounded.fDiv i 1 k hk hl)) ≫
          ((G.mapIso (psiFunctorObjIso hq
            (DotUqGlNBounded.ofWeight (k - 1 • simpleRoot i) hl))).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ ((k - 1 • simpleRoot i) j).toNat)
            (toNat_le_of_isNBounded hl)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hl)).inv) =
        ((G.mapIso (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk))).hom ≫
          (gammaSpiderUpTensorIso hq n (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk)).hom ≫
          (eqToIso (phiObj_of_isNBounded hq' hk)).inv) ≫
        (phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv i 1 k)) :=
      (Category.assoc _ _ _).symm.trans (hL.trans ((Category.assoc _ _ _).trans (hR.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)))
    exact hfinal
  | r + 2, k, hk, hl => by
    have ⟨h1, h2⟩ := (isNBounded_sub_nsmul_iff hk i (r + 2)).mp hl
    have hm : IsNBounded n (k - (r + 1) • simpleRoot i) :=
      (isNBounded_sub_nsmul_iff hk i (r + 1)).mpr ⟨by omega, by omega⟩
    have heq : k - (r + 1) • simpleRoot i - 1 • simpleRoot i = k - (r + 2) • simpleRoot i := by
      ext x; simp only [sub_nsmul_simpleRoot_apply]; split_ifs <;> push_cast <;> ring
    have hl' : IsNBounded n (k - (r + 1) • simpleRoot i - 1 • simpleRoot i) := heq.symm ▸ hl
    have hrel := LadderRelPred.rel_div_E (K := K) (q := (u : K)) i (r + 1) 1 k hk hl'
    have h0 := ladderToDotNBounded_vanishes (u : K) m n hrel
    rw [Functor.map_sub, sub_eq_zero, dite_eq_left_of_eq_true (eq_true hm),
      Functor.map_comp, Functor.map_smul, Functor.map_comp,
      ladderToDotNBounded_map_eqToHom heq.symm] at h0
    let c : K := qBinom (u : K) (((r + 1) + 1 : ℕ) : ℤ) (r + 1)
    have hc : c ≠ 0 := by
      dsimp only [c]
      rw [← qBinom_symm hq (show r + 1 ≤ (r + 1) + 1 by omega),
        Nat.add_sub_cancel_left (r + 1) 1, qBinom_one_right hq.sub_inv_ne_zero]
      exact quantumInteger_ne_zero hq (by omega)
    let L := psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι
    let R := dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n
    have hrel_dot : c • DotUqGlNBounded.fDiv (q := (u : K)) i (r + 2) k hk hl =
        DotUqGlNBounded.fDiv i (r + 1) k hk hm ≫
        DotUqGlNBounded.fDiv i 1 (k - (r + 1) • simpleRoot i) hm hl' ≫
        eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl' hl) := by
      have h0' : DotUqGlNBounded.fDiv (q := (u : K)) i (r + 1) k hk hm ≫
          DotUqGlNBounded.fDiv i 1 (k - (r + 1) • simpleRoot i) hm hl' =
          c • (DotUqGlNBounded.fDiv i (r + 2) k hk hl ≫
            eqToHom (dotNBounded_ofWeight_eq K (u : K) heq.symm hl hl')) := by
        simp only [ladderToDotNBounded, LadderCat.lift_map_rungE] at h0
        exact h0
      have h0'' := congrArg (· ≫ eqToHom (dotNBounded_ofWeight_eq K (u : K) heq hl' hl)) h0'
      simpa only [Linear.smul_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using h0''.symm
    have hnat_c : c • (L.map (DotUqGlNBounded.fDiv i (r + 2) k hk hl) ≫
        (psiGammaIsoPhiComp hq m n
          (DotUqGlNBounded.ofWeight (k - (r + 2) • simpleRoot i) hl)).hom) =
        c • ((psiGammaIsoPhiComp hq m n (DotUqGlNBounded.ofWeight k hk)).hom ≫
          R.map (DotUqGlNBounded.fDiv i (r + 2) k hk hl)) := by
      have ih1 := psiGammaIsoPhiComp_fDiv_natural hq i 1 (k - (r + 1) • simpleRoot i) hm hl'
      have ihr := psiGammaIsoPhiComp_fDiv_natural hq i (r + 1) k hk hm
      rw [← Linear.smul_comp, ← Linear.comp_smul, ← L.map_smul, ← R.map_smul, hrel_dot,
        L.map_comp, L.map_comp, R.map_comp, R.map_comp, Category.assoc, Category.assoc,
        psiGammaIsoPhiComp_eqToHom hq heq hl' hl,
        ← Category.assoc (L.map (DotUqGlNBounded.fDiv i 1 _ hm hl')), ih1,
        ← Category.assoc (L.map (DotUqGlNBounded.fDiv i (r + 1) k hk hm)),
        ← Category.assoc (L.map (DotUqGlNBounded.fDiv i (r + 1) k hk hm)), ihr]
      simp only [Category.assoc]; rfl
    have := congrArg (c⁻¹ • ·) hnat_c
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using this

private theorem psiCompGamma_nat_of_ladder {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (m n : ℕ) (X Y : LadderCat K m n) (g : X ⟶ Y) :
    let L := psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι
    let R := dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n
    L.map ((ladderToDotNBounded K (u : K) m n).map g) ≫
      (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj Y)).hom =
    (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj X)).hom ≫
      R.map ((ladderToDotNBounded K (u : K) m n).map g) := by
  intro L R
  rcases X with ⟨⟨kX, hkX⟩⟩; rcases Y with ⟨⟨kY, hkY⟩⟩
  let toH : (Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kY, hkY⟩ →₀ K) →
      ((⟨⟨kX, hkX⟩⟩ : LadderCat K m n) ⟶ ⟨⟨kY, hkY⟩⟩) := fun h ↦ h
  suffices hs : ∀ h, L.map ((ladderToDotNBounded K (u : K) m n).map (toH h)) ≫
      (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj ⟨⟨kY, hkY⟩⟩)).hom =
      (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj ⟨⟨kX, hkX⟩⟩)).hom ≫
      R.map ((ladderToDotNBounded K (u : K) m n).map (toH h)) from hs g
  clear g
  intro h
  induction h using Finsupp.induction_linear with
  | zero =>
    have hz : toH 0 = 0 := rfl
    rw [hz, Functor.map_zero, Functor.map_zero, Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  | add f₁ f₂ h1 h2 =>
    have hadd : toH (f₁ + f₂) = toH f₁ + toH f₂ := rfl
    rw [hadd, Functor.map_add, Functor.map_add, Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  | single p c =>
    have hsc : toH (Finsupp.single p c) = c • LadderCat.ofPath p := by
      -- Unfold `toH`, `LadderCat.ofPath`, and scalar multiplication on `LadderCat` morphisms
      change Finsupp.single p c = c • Finsupp.single p (1 : K)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    clear c hsc toH
    have hp_all : ∀ (Z : LadderVertex m n)
        (q' : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) Z),
        L.map ((ladderToDotNBounded K (u : K) m n).map (LadderCat.ofPath q')) ≫
          (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj ⟨Z⟩)).hom =
        (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj ⟨⟨kX, hkX⟩⟩)).hom ≫
          R.map ((ladderToDotNBounded K (u : K) m n).map (LadderCat.ofPath q')) := by
      intro Z q'
      induction q' with
      | nil =>
        have h1 : LadderCat.ofPath (K := K)
            (Quiver.Path.nil : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kX, hkX⟩) =
            𝟙 _ := rfl
        rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      | cons q' a ih =>
        have hcomp : LadderCat.ofPath (K := K) (q'.cons a) =
            LadderCat.ofPath (K := K) q' ≫ LadderCat.ofPath (K := K) (Quiver.Hom.toPath a) := by
          -- Unfold `LadderCat.ofPath` and morphism composition in `LadderCat`
          change Finsupp.single (q'.cons a) 1 = ladderPathComp (Finsupp.single q' 1)
            (Finsupp.single (Quiver.Hom.toPath a) 1)
          rw [ladderPathComp_single, one_mul]; rfl
        rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
        have ha : L.map ((ladderToDotNBounded K (u : K) m n).map
            (LadderCat.ofPath (Quiver.Hom.toPath a))) ≫
            (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj _)).hom =
            (psiGammaIsoPhiComp hq m n ((ladderToDotNBounded K (u : K) m n).obj _)).hom ≫
            R.map ((ladderToDotNBounded K (u : K) m n).map
              (LadderCat.ofPath (Quiver.Hom.toPath a))) := by
          cases a with
          | rungF i r k hk hl =>
            have he := psiGammaIsoPhiComp_eDiv_natural hq i r k hk hl
            have hm : (ladderToDotNBounded K (u : K) m n).map (LadderCat.rungF i r k hk hl) =
                DotUqGlNBounded.eDiv i r k hk hl :=
              LadderCat.lift_map_rungF _ i r k hk hl
            exact hm.symm ▸ he
          | rungE i r k hk hl =>
            have hf := psiGammaIsoPhiComp_fDiv_natural hq i r k hk hl
            have hm : (ladderToDotNBounded K (u : K) m n).map (LadderCat.rungE i r k hk hl) =
                DotUqGlNBounded.fDiv i r k hk hl :=
              LadderCat.lift_map_rungE _ i r k hk hl
            exact hm.symm ▸ hf
        rw [ha, ← Category.assoc, ih, Category.assoc]
    exact hp_all ⟨kY, hkY⟩ p

/-- **Proposition 5.2.2 (`prop:commutes`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
the right square of diagram (5.6) commutes up to a canonical natural isomorphism
$$\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$$
on the full subcategory `DotUqGlNBounded K (u : K) m n` of $n$-bounded weights. -/
def psiCompGammaIsoPhi {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (m n : ℕ) :
    (psiFunctor hq m n ⋙ gammaFunctor hq n ⋙ (repSLnProp hq.sub_inv_ne_zero n).ι) ≅
      (dotNBoundedIncl K (u : K) m n ⋙ phiTruncFunctor hq m n) :=
  NatIso.ofComponents (psiGammaIsoPhiComp hq m n) fun {X Y} f ↦ by
    rcases X with ⟨⟨⟨⟨⟨kX⟩⟩⟩⟩, hkX⟩
    rcases Y with ⟨⟨⟨⟨⟨kY⟩⟩⟩⟩, hkY⟩
    dsimp only [isNBoundedObjProp, dotTruncWeight] at hkX hkY
    have : (ladderToDotNBounded K (u : K) m n).Full := ladderToDotNBounded_full K (u : K) m n
    obtain ⟨g, hg⟩ := (ladderToDotNBounded K (u : K) m n).map_surjective
      (X := LadderCat.ofWeight kX hkX) (Y := LadderCat.ofWeight kY hkY) f
    rw [← hg]
    exact psiCompGamma_nat_of_ladder hq m n
      (LadderCat.ofWeight kX hkX) (LadderCat.ofWeight kY hkY) g

end PropCommutes

end Papers.arxiv_1210_6437

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.GammaRelations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Spider Relation (2.6) and Universal `merge0n`/`split0n` Evaluation

Continues `GammaRelations.lean` by proving:
1. Universal conjugation of `FreeSpider.merge0n` and `FreeSpider.split0n` under `gammaFree` via
   `strandIso` for all $0 \le k, l$ with $k + l \le n$ (handling $0$- and $n$-strands uniformly);
2. Associativity of `qExtMul`, coassociativity of `qExtComul`, and Relation (2.6) (`assoc_merge`,
   `coassoc_split`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section MergeSplit0n

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-! ### 1. `strandIso` helpers and universal evaluation of `merge0n` and `split0n` -/

/-- Transport `eqToIso` under `gammaFree` to the underlying `FiniteHopfModuleCat` morphism. -/
theorem eqToIso_hom_obj_hom {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X Y : FreeSpider K n} (h : X = Y) :
    ((gammaFree hq n).map (eqToIso h).hom).hom =
      (eqToIso (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) h)).hom := by
  subst h; rfl

/-- Extensionality on `M ⊗ N ⟶ P` in `FiniteHopfModuleCat` via `BialgebraModule.tmul`. -/
theorem tensor_hom_ext_tmul {n : ℕ}
    {M N P : FiniteHopfModuleCat K (UqSl K q n)} {f g : M ⊗ N ⟶ P}
    (h : ∀ (v : M) (w : N), f.hom.hom (BialgebraModule.tmul K (UqSl K q n) v w) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n) v w)) : f = g := by
  apply FiniteHopfModuleCat.hom_ext
  ext x
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) M N
  have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
  rw [hx]
  refine TensorProduct.inductionOn (motive := fun y ↦
    f.hom.hom (e.symm y) = g.hom.hom (e.symm y)) (e x) ?_ ?_
  · intro v w
    have htm : e.symm (v ⊗ₜ[K] w) = BialgebraModule.tmul K (UqSl K q n) v w := by
      apply e.injective; rw [e.apply_symm_apply, BialgebraModule.tensorEquiv_tmul]
    rw [htm]; exact h v w
  · intro y₁ y₂ h₁ h₂; simp [map_add, h₁, h₂]

private theorem fundObjEquiv_symm_basisVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    (fundObjEquiv hq n k).symm (QExtMod.basisVec S) = fundVec (hq := hq) S := by
  apply (fundObjEquiv hq n k).injective
  rw [LinearEquiv.apply_symm_apply, fundObjEquiv_fundVec]

/-- Action of `eqToIso (congrArg (fundObj hq n) h)` on a basis vector `fundVec U`. -/
theorem eqToIso_fundObj_apply {hq : q - q⁻¹ ≠ 0} {n a b : ℕ} (h : a = b)
    (U : SubsetCard n a) :
    (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec (hq := hq) U) =
      fundVec (hq := hq) ⟨U.val, U.property.trans h⟩ := by
  subst h; rfl

private theorem hom_hom_smul_map {n : ℕ} {X Y : FiniteHopfModuleCat K (UqSl K q n)}
    (c : K) (f : X ⟶ Y) (v : X) : (c • f).hom.hom v = c • f.hom.hom v := rfl

private theorem gammaFree_obj_strandObj_zero {hq : q - q⁻¹ ≠ 0} (n : ℕ) :
    ((gammaFree hq n).obj (FreeSpider.strandObj K n 0 .up)).obj =
      𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := by
  rw [FreeSpider.strandObj_zero]; rfl

private theorem gammaFree_obj_strandObj_mid {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.strandObj K n k .up)).obj =
      fundObj hq n k ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := by
  rw [FreeSpider.strandObj_up_eq k hk hkn]; rfl

private theorem gammaFree_obj_strandObj_top {hq : q - q⁻¹ ≠ 0} (n : ℕ) :
    ((gammaFree hq n).obj (FreeSpider.strandObj K n n .up)).obj =
      𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := by
  rw [FreeSpider.strandObj_top]; rfl

private theorem gammaFree_obj_strandObj_top_of_eq {hq : q - q⁻¹ ≠ 0} {n m : ℕ} (hm : m = n) :
    ((gammaFree hq n).obj (FreeSpider.strandObj K n m .up)).obj =
      𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := by
  subst hm; exact gammaFree_obj_strandObj_top m

private theorem strandIso_zero_hom {hq : q - q⁻¹ ≠ 0} (n : ℕ) :
    (strandIso hq n 0 (Nat.zero_le n)).hom =
      (eqToIso (gammaFree_obj_strandObj_zero (hq := hq) n)).hom ≫
      (fundObjZeroIso hq n).inv := by
  rw [strandIso_zero_eq]; rfl

private theorem strandIso_mid_hom {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (strandIso hq n k hkn.le).hom =
      (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hk hkn)).hom ≫
      (ρ_ (fundObj hq n k)).hom := by
  rw [strandIso_mid_eq hk hkn]; rfl

private theorem strandIso_mid_inv {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (strandIso hq n k hkn.le).inv =
      (ρ_ (fundObj hq n k)).inv ≫
      (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hk hkn)).inv := by
  rw [strandIso_mid_eq hk hkn]; rfl

private theorem strandIso_top_hom {hq : q - q⁻¹ ≠ 0} {n : ℕ} (hn : 0 < n) :
    (strandIso hq n n le_rfl).hom =
      (eqToIso (gammaFree_obj_strandObj_top (hq := hq) n)).hom ≫
      (fundObjTopIso hq n).inv := by
  rw [strandIso_top_eq hn]; rfl

private theorem gammaFree_μ_natural_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₁ Y₁ X₂ Y₂ : FreeSpider K n} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (p₁ : ((gammaFree hq n).obj X₁).obj = ((gammaFree hq n).obj Y₁).obj)
    (p₂ : ((gammaFree hq n).obj X₂).obj = ((gammaFree hq n).obj Y₂).obj) :
    (μ (gammaFree hq n) X₁ X₂).hom ≫
      ((gammaFree hq n).map ((eqToIso h₁).hom ⊗ₘ (eqToIso h₂).hom)).hom =
      ((eqToIso p₁).hom ⊗ₘ (eqToIso p₂).hom) ≫ (μ (gammaFree hq n) Y₁ Y₂).hom := by
  subst h₁ h₂; simp [CategoryTheory.Functor.map_id]

private theorem gammaFree_δ_natural_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₁ Y₁ X₂ Y₂ : FreeSpider K n} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂)
    (p₁ : ((gammaFree hq n).obj X₁).obj = ((gammaFree hq n).obj Y₁).obj)
    (p₂ : ((gammaFree hq n).obj X₂).obj = ((gammaFree hq n).obj Y₂).obj) :
    ((gammaFree hq n).map ((eqToIso h₁.symm).hom ⊗ₘ (eqToIso h₂.symm).hom)).hom ≫
      (δ (gammaFree hq n) X₁ X₂).hom =
      (δ (gammaFree hq n) Y₁ Y₂).hom ≫ ((eqToIso p₁).inv ⊗ₘ (eqToIso p₂).inv) := by
  subst h₁ h₂; simp [CategoryTheory.Functor.map_id]

private theorem gammaFree_obj_unit {hq : q - q⁻¹ ≠ 0} (n : ℕ) :
    ((gammaFree hq n).obj (𝟙_ (FreeSpider K n))).obj =
      𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := rfl

private theorem eqToIso_up_hom_comp {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (hk : 0 < k) (hkn : k < n) {W : FiniteHopfModuleCat K (UqSl K q n)}
    (f : fundObj hq n k ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) ⟶ W) :
    (eqToIso (gammaFree_obj_up hq hk hkn)).hom ≫ f = f := by
  have h : eqToHom (gammaFree_obj_up hq hk hkn) =
      𝟙 (fundObj hq n k ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) := eqToHom_refl _ _
  exact (congrArg (· ≫ f) h).trans (Category.id_comp f)

private theorem gammaFree_map_merge_up {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hlt : k + l < n) :
    (μ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom ≫
      ((gammaFree hq n).map (FreeSpider.merge k l hk hl hlt)).hom ≫
      (eqToIso (gammaFree_obj_up hq (k := k + l) (by omega) hlt)).hom ≫
      (ρ_ (fundObj hq n (k + l))).hom =
      (((eqToIso (gammaFree_obj_up hq hk (by omega))).hom ≫
          (ρ_ (fundObj hq n k)).hom) ⊗ₘ
        ((eqToIso (gammaFree_obj_up hq hl (by omega))).hom ≫
          (ρ_ (fundObj hq n l)).hom)) ≫
        qExtMul hq n k l := by
  have h1 := congrArg (· ≫ (ρ_ (fundObj hq n (k + l))).hom) (gammaFree_map_merge hq hk hl hlt)
  have h2 : (((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
      qExtMul hq n k l ≫ (ρ_ (fundObj hq n (k + l))).inv) ≫
      (ρ_ (fundObj hq n (k + l))).hom =
      ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫ qExtMul hq n k l := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h1.trans h2

private theorem gammaFree_map_split_up {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hlt : k + l < n) :
    (ρ_ (fundObj hq n (k + l))).inv ≫
      (eqToIso (gammaFree_obj_up hq (k := k + l) (by omega) hlt)).inv ≫
      ((gammaFree hq n).map (FreeSpider.split k l hk hl hlt)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom ≫
      (((eqToIso (gammaFree_obj_up hq hk (by omega))).hom ≫
          (ρ_ (fundObj hq n k)).hom) ⊗ₘ
        ((eqToIso (gammaFree_obj_up hq hl (by omega))).hom ≫
          (ρ_ (fundObj hq n l)).hom)) =
      qExtComul hq n k l := by
  have h := congrArg (fun g ↦ (ρ_ (fundObj hq n (k + l))).inv ≫ g ≫
      ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom))
    (gammaFree_map_split hq hk hl hlt)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.inv_hom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id,
    Category.comp_id] at h
  exact h

private theorem gammaFree_μ_natural_mid {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    (hk : 0 < k) (hkn : k < n) (hl : 0 < l) (hln : l < n) :
    (μ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
        (FreeSpider.strandObj K n l .up)).hom ≫
      ((gammaFree hq n).map
        ((eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) k hk hkn)).hom ⊗ₘ
          (eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) l hl hln)).hom)).hom =
      (((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hk hkn)).hom ≫
          (eqToIso (gammaFree_obj_up hq hk hkn)).inv) ⊗ₘ
        ((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hl hln)).hom ≫
          (eqToIso (gammaFree_obj_up hq hl hln)).inv)) ≫
      (μ (gammaFree hq n) (FreeSpider.up K n k hk hkn) (FreeSpider.up K n l hl hln)).hom := by
  have h := gammaFree_μ_natural_eq (hq := hq) (FreeSpider.strandObj_up_eq k hk hkn)
    (FreeSpider.strandObj_up_eq l hl hln)
    (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) (FreeSpider.strandObj_up_eq k hk hkn))
    (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) (FreeSpider.strandObj_up_eq l hl hln))
  simpa only [eqToIso.hom, eqToIso.inv, eqToHom_trans] using h

private theorem gammaFree_δ_natural_mid {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    (hk : 0 < k) (hkn : k < n) (hl : 0 < l) (hln : l < n) :
    ((gammaFree hq n).map
        ((eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) k hk hkn).symm).hom ⊗ₘ
          (eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) l hl hln).symm).hom)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
        (FreeSpider.strandObj K n l .up)).hom =
      (δ (gammaFree hq n) (FreeSpider.up K n k hk hkn) (FreeSpider.up K n l hl hln)).hom ≫
      (((eqToIso (gammaFree_obj_up hq hk hkn)).hom ≫
          (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hk hkn)).inv) ⊗ₘ
        ((eqToIso (gammaFree_obj_up hq hl hln)).hom ≫
          (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) hl hln)).inv)) := by
  have h := gammaFree_δ_natural_eq (hq := hq) (FreeSpider.strandObj_up_eq k hk hkn)
    (FreeSpider.strandObj_up_eq l hl hln)
    (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) (FreeSpider.strandObj_up_eq k hk hkn))
    (congrArg (fun Z ↦ ((gammaFree hq n).obj Z).obj) (FreeSpider.strandObj_up_eq l hl hln))
  simpa only [eqToIso.hom, eqToIso.inv, eqToHom_trans] using h

private theorem gammaFree_eqToIso_cancel_hom {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X Y : FreeSpider K n} (h : X = Y) {M : FiniteHopfModuleCat K (UqSl K q n)}
    (pX : ((gammaFree hq n).obj X).obj = M) (pY : ((gammaFree hq n).obj Y).obj = M) :
    ((gammaFree hq n).map (eqToIso h.symm).hom).hom ≫ (eqToIso pX).hom =
      (eqToIso pY).hom := by
  subst h; simp [CategoryTheory.Functor.map_id]

private theorem gammaFree_eqToIso_cancel_inv {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X Y : FreeSpider K n} (h : X = Y) {M : FiniteHopfModuleCat K (UqSl K q n)}
    (pX : ((gammaFree hq n).obj X).obj = M) (pY : ((gammaFree hq n).obj Y).obj = M) :
    (eqToIso pX).inv ≫ ((gammaFree hq n).map (eqToIso h).hom).hom =
      (eqToIso pY).inv := by
  subst h; simp [CategoryTheory.Functor.map_id]

private theorem gammaFree_μ_left_unit_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₀ Y : FreeSpider K n} (h : X₀ = 𝟙_ (FreeSpider K n))
    (p : ((gammaFree hq n).obj X₀).obj = 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) :
    (μ (gammaFree hq n) X₀ Y).hom ≫
      ((gammaFree hq n).map ((eqToIso h).hom ▷ Y)).hom ≫
      ((gammaFree hq n).map (λ_ Y).hom).hom =
      ((eqToIso p).hom ▷ ((gammaFree hq n).obj Y).obj) ≫
      (λ_ ((gammaFree hq n).obj Y).obj).hom := by
  subst h
  have h2 := congrArg (fun g ↦ g.hom) (Functor.LaxMonoidal.left_unitality (gammaFree hq n) Y)
  have hε : (ε (gammaFree hq n) ▷ (gammaFree hq n).obj Y).hom =
      (eqToIso p).inv ▷ ((gammaFree hq n).obj Y).obj := by
    have : (ε (gammaFree hq n)).hom = (eqToIso p).inv := rfl
    exact congrArg (· ▷ ((gammaFree hq n).obj Y).obj) this
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hε] at h2
  have h3 := congrArg (fun g ↦ ((eqToIso p).hom ▷ ((gammaFree hq n).obj Y).obj) ≫ g) h2.symm
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp] at h3
  rw [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  exact h3

private theorem gammaFree_μ_right_unit_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₀ Y : FreeSpider K n} (h : X₀ = 𝟙_ (FreeSpider K n))
    (p : ((gammaFree hq n).obj X₀).obj = 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) :
    (μ (gammaFree hq n) Y X₀).hom ≫
      ((gammaFree hq n).map (Y ◁ (eqToIso h).hom)).hom ≫
      ((gammaFree hq n).map (ρ_ Y).hom).hom =
      (((gammaFree hq n).obj Y).obj ◁ (eqToIso p).hom) ≫
      (ρ_ ((gammaFree hq n).obj Y).obj).hom := by
  subst h
  have h2 := congrArg (fun g ↦ g.hom) (Functor.LaxMonoidal.right_unitality (gammaFree hq n) Y)
  have hε : ((gammaFree hq n).obj Y ◁ ε (gammaFree hq n)).hom =
      ((gammaFree hq n).obj Y).obj ◁ (eqToIso p).inv := by
    have : (ε (gammaFree hq n)).hom = (eqToIso p).inv := rfl
    exact congrArg (((gammaFree hq n).obj Y).obj ◁ ·) this
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hε] at h2
  have h3 := congrArg (fun g ↦ (((gammaFree hq n).obj Y).obj ◁ (eqToIso p).hom) ≫ g) h2.symm
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h3
  rw [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  exact h3

private theorem gammaFree_δ_left_unit_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₀ Y : FreeSpider K n} (h : X₀ = 𝟙_ (FreeSpider K n))
    (p : ((gammaFree hq n).obj X₀).obj = 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) :
    ((gammaFree hq n).map (λ_ Y).inv).hom ≫
      ((gammaFree hq n).map ((eqToIso h.symm).hom ▷ Y)).hom ≫
      (δ (gammaFree hq n) X₀ Y).hom =
      (λ_ ((gammaFree hq n).obj Y).obj).inv ≫
      ((eqToIso p).inv ▷ ((gammaFree hq n).obj Y).obj) := by
  subst h
  have h2 := congrArg (fun g ↦ g.hom) (Functor.OplaxMonoidal.left_unitality (gammaFree hq n) Y)
  have hη : (η (gammaFree hq n) ▷ (gammaFree hq n).obj Y).hom =
      (eqToIso p).hom ▷ ((gammaFree hq n).obj Y).obj := by
    have : (η (gammaFree hq n)).hom = (eqToIso p).hom := rfl
    exact congrArg (· ▷ ((gammaFree hq n).obj Y).obj) this
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hη] at h2
  have h3 := congrArg (· ≫ ((eqToIso p).inv ▷ ((gammaFree hq n).obj Y).obj)) h2.symm
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight] at h3
  rw [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  exact h3

private theorem gammaFree_δ_right_unit_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {X₀ Y : FreeSpider K n} (h : X₀ = 𝟙_ (FreeSpider K n))
    (p : ((gammaFree hq n).obj X₀).obj = 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) :
    ((gammaFree hq n).map (ρ_ Y).inv).hom ≫
      ((gammaFree hq n).map (Y ◁ (eqToIso h.symm).hom)).hom ≫
      (δ (gammaFree hq n) Y X₀).hom =
      (ρ_ ((gammaFree hq n).obj Y).obj).inv ≫
      (((gammaFree hq n).obj Y).obj ◁ (eqToIso p).inv) := by
  subst h
  have h2 := congrArg (fun g ↦ g.hom) (Functor.OplaxMonoidal.right_unitality (gammaFree hq n) Y)
  have hη : ((gammaFree hq n).obj Y ◁ η (gammaFree hq n)).hom =
      ((gammaFree hq n).obj Y).obj ◁ (eqToIso p).hom := by
    have : (η (gammaFree hq n)).hom = (eqToIso p).hom := rfl
    exact congrArg (((gammaFree hq n).obj Y).obj ◁ ·) this
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hη] at h2
  have h3 := congrArg (· ≫ (((gammaFree hq n).obj Y).obj ◁ (eqToIso p).inv)) h2.symm
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id] at h3
  rw [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  exact h3

private theorem strandIso_eq_congr {hq : q - q⁻¹ ≠ 0} {n a b : ℕ} (h : a = b)
    (ha : a ≤ n) (hb : b ≤ n) :
    (eqToIso (congrArg (fun j ↦ ((gammaFree hq n).obj (FreeSpider.strandObj K n j .up)).obj)
        h)).hom ≫ (strandIso hq n b hb).hom =
      (strandIso hq n a ha).hom ≫ (eqToIso (congrArg (fundObj hq n) h)).hom := by
  subst h; simp

/-- Left unitality of `qExtMul` at degree `0` via `fundObjZeroIso`. -/
theorem qExtMul_zero_left {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l)) ≫ qExtMul hq n 0 l =
      (λ_ (fundObj hq n l)).hom ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l).symm)).hom := by
  apply tensor_hom_ext_tmul
  intro a v
  have ha : a = (BialgebraModule.trivialEquiv K (UqSl K q n) a) •
      (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
    apply (BialgebraModule.trivialEquiv K (UqSl K q n)).injective
    simp
  rw [ha]
  erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [fundObj_basis_decomp (hq := hq) v, BialgebraModule.tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [hom_hom_comp_apply, hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.tensorHom_tmul, fundObjZeroIso_inv_apply]
  -- Re-fold `DFunLike.coe` on `qExtMul` and reduce `(𝟙 _).hom.hom (fundVec S)` after `erw`.
  change (qExtMul hq n 0 l).hom.hom (BialgebraModule.tmul K (UqSl K q n)
      ((fundObjEquiv hq n 0).symm (QExtMod.basisVec ⟨∅, card_empty⟩)) (fundVec S)) = _
  rw [fundObjEquiv_symm_basisVec, qExtMul_fundVec]
  simp only [disjoint_empty_left, ↓reduceDIte, invCount_empty_left, pow_zero, one_smul]
  erw [FiniteHopfModuleCat.leftUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, one_smul, eqToIso_fundObj_apply (Nat.zero_add l).symm S]
  congr 1; apply Subtype.ext; simp

/-- Right unitality of `qExtMul` at degree `0` via `fundObjZeroIso`. -/
theorem qExtMul_zero_right {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    (𝟙 (fundObj hq n k) ⊗ₘ (fundObjZeroIso hq n).inv) ≫ qExtMul hq n k 0 =
      (ρ_ (fundObj hq n k)).hom := by
  apply tensor_hom_ext_tmul
  intro v a
  have ha : a = (BialgebraModule.trivialEquiv K (UqSl K q n) a) •
      (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
    apply (BialgebraModule.trivialEquiv K (UqSl K q n)).injective
    simp
  rw [ha]
  erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [fundObj_basis_decomp (hq := hq) v, BialgebraModule.sum_tmul, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.tensorHom_tmul, fundObjZeroIso_inv_apply]
  -- Re-fold `DFunLike.coe` on `qExtMul` and reduce `(𝟙 _).hom.hom (fundVec S)` after `erw`.
  change (qExtMul hq n k 0).hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundVec S)
      ((fundObjEquiv hq n 0).symm (QExtMod.basisVec ⟨∅, card_empty⟩))) = _
  rw [fundObjEquiv_symm_basisVec, qExtMul_fundVec]
  simp only [disjoint_empty_right, ↓reduceDIte, invCount_empty_right, pow_zero, one_smul]
  erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, one_smul]
  congr 1; apply Subtype.ext; simp

private theorem qExtMul_top_eq {hq : q - q⁻¹ ≠ 0} {n k l : ℕ} (hkl : k + l = n) :
    (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
      ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) (show n - k = l by omega))).hom ▷
        fundObj hq n l) ≫
      ε_ (fundObj hq n l) (fundObj hq n l)ᘁ ≫ (fundObjTopIso hq n).inv ≫
      (eqToIso (congrArg (fundObj hq n) hkl.symm)).hom =
      qExtMul hq n k l := by
  apply fundObj_tensor_ext; intro S T
  rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.whiskerRight_tmul,
    FiniteHopfModuleCat.evaluation_tmul]
  have hcast : ∀ (m : ℕ) (hm : m = l)
      (φ : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n m)),
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n l)
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) hm)).hom.hom.hom φ) (fundVec T) =
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n m) φ
        (fundVec ⟨T.val, T.property.trans hm.symm⟩) := by
    intro m hm φ; subst hm; rfl
  rw [hcast (n - k) (by omega) ((qExtDual hq n k (by omega)).hom.hom (fundVec S)),
    qExtDual_fundVec, qExtMul_fundVec]
  by_cases hd : Disjoint S.val T.val
  · simp only [hd, ↓reduceIte, ↓reduceDIte]
    have hsm : (BialgebraModule.trivialEquiv K (UqSl K q n)).symm ((-q) ^ invCount S.val T.val) =
        ((-q) ^ invCount S.val T.val) • (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsm]
    erw [hom_hom_smul, hom_hom_smul, fundObjTopIso_inv_apply]
    congr 1
    rw [fundObjEquiv_symm_basisVec, eqToIso_fundObj_apply hkl.symm]
    congr 1; apply Subtype.ext
    symm
    exact eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_union_of_disjoint hd, S.property, T.property, card_univ, Fintype.card_fin, hkl])
  · simp only [hd, ↓reduceIte, ↓reduceDIte, map_zero]

/-- Left counitality of `qExtComul` at degree `0` via `fundObjZeroIso`. -/
theorem qExtComul_zero_left {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    qExtComul hq n 0 l =
      (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
        (λ_ (fundObj hq n l)).inv ≫
        ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l)) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [zero_mul, pow_zero, one_smul]
  rw [sum_eq_single_of_mem ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩⟩ (mem_attach _ _)]
  · simp only [sdiff_empty, invCount_empty_right, Nat.cast_zero, neg_zero, zpow_zero, one_smul]
    rw [hom_hom_comp_apply, hom_hom_comp_apply, eqToIso_fundObj_apply (Nat.zero_add l) S]
    erw [FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.tensorHom_tmul,
      hom_hom_id_apply]
    -- Unify `⟨∅, _⟩` proof and expose `(fundObjZeroIso hq n).inv` on `trivialEquiv.symm 1`.
    change BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) ⟨∅, card_empty⟩) _ =
      BialgebraModule.tmul K (UqSl K q n)
        ((fundObjZeroIso hq n).inv.hom.hom ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1))
        (fundVec (hq := hq) ⟨S.val, S.property.trans (Nat.zero_add l)⟩)
    rw [fundObjZeroIso_inv_apply, fundObjEquiv_symm_basisVec]
  · intro T _ hne
    exfalso; exact hne (Subtype.ext (card_eq_zero.mp (mem_powersetCard.mp T.property).right))

/-- Right counitality of `qExtComul` at degree `0` via `fundObjZeroIso`. -/
theorem qExtComul_zero_right {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    qExtComul hq n k 0 =
      (ρ_ (fundObj hq n k)).inv ≫ (𝟙 (fundObj hq n k) ⊗ₘ (fundObjZeroIso hq n).inv) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [mul_zero, pow_zero, one_smul]
  rw [sum_eq_single_of_mem
    ⟨S.val, mem_powersetCard.mpr ⟨Subset.rfl, S.property.trans (Nat.add_zero k)⟩⟩
    (mem_attach _ _)]
  · simp only [sdiff_self, Finset.bot_eq_empty, invCount_empty_left, Nat.cast_zero, neg_zero,
      zpow_zero, one_smul]
    rw [hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.rightUnitor_inv_apply, FiniteHopfModuleCat.tensorHom_tmul,
      hom_hom_id_apply]
    rw [fundObjZeroIso_inv_apply, fundObjEquiv_symm_basisVec]; rfl
  · intro T _ hne; exfalso
    have h := mem_powersetCard.mp T.property
    exact hne (Subtype.ext (eq_of_subset_of_card_le h.left (by rw [S.property, h.right]; omega)))

private theorem qExtComul_top_eq {hq : q - q⁻¹ ≠ 0} {n k l : ℕ} (hkl : k + l = n) :
    (eqToIso (congrArg (fundObj hq n) hkl)).hom ≫
      (fundObjTopIso hq n).hom ≫
      η_ (fundObj hq n k) (fundObj hq n k)ᘁ ≫
      (fundObj hq n k ◁
        (((-1 : K) ^ (k * (n - k))) •
          ((eqToIso (congrArg (fun m ↦ (fundObj hq n m)ᘁ)
            (Nat.sub_sub_self (show k ≤ n by omega)).symm)).hom ≫
            (qExtDualIso hq n (n - k) (by omega)).inv ≫
            (eqToIso (congrArg (fundObj hq n) (show n - k = l by omega))).hom))) =
      qExtComul hq n k l := by
  apply fundObj_ext; intro S
  have hSuniv : S.val = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, Fintype.card_fin, S.property, hkl])
  rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, eqToIso_fundObj_apply hkl S]
  have htop_eq : (⟨S.val, S.property.trans hkl⟩ : SubsetCard n n) = ⟨univ, by simp⟩ :=
    Subtype.ext hSuniv
  rw [htop_eq, ← fundObjEquiv_symm_basisVec, fundObjTopIso_hom_apply, coeval_fundObj_apply,
    map_sum]
  rw [qExtComul_fundVec, smul_sum]
  have hpow : (-1 : K) ^ (k * (n - k)) = (-1 : K) ^ (k * l) := by rw [show n - k = l by omega]
  -- Reindex `∑ T : SubsetCard n k` against `∑ T ∈ (powersetCard k S.1).attach`
  refine Finset.sum_equiv
    { toFun := fun T ↦
        ⟨T.val, mem_powersetCard.mpr ⟨by rw [hSuniv]; exact subset_univ _, T.property⟩⟩
      invFun := fun T ↦ ⟨T.val, (mem_powersetCard.mp T.property).right⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) (fun T _ ↦ ?_)
  erw [FiniteHopfModuleCat.whiskerLeft_tmul]
  rw [hom_hom_smul_map, hpow, BialgebraModule.tmul_smul, hom_hom_comp_apply,
    hom_hom_comp_apply]
  have hcast_d : ∀ (a : ℕ) (ha : a = k) (U : SubsetCard n k),
      (eqToIso (congrArg (fun m ↦ (fundObj hq n m)ᘁ) ha.symm)).hom.hom.hom
        (fundDualVec (hq := hq) U) =
      fundDualVec (hq := hq) ⟨U.val, U.property.trans ha.symm⟩ := by
    intro a ha U; subst ha; rfl
  rw [hcast_d (n - (n - k)) (Nat.sub_sub_self (show k ≤ n by omega)) T,
    qExtDualIso_inv_fundDualVec, hom_hom_smul, BialgebraModule.tmul_smul,
    eqToIso_fundObj_apply (show n - k = l by omega)]
  congr 1; congr 1
  · simp [hSuniv]
  · congr 1; congr 1; apply Subtype.ext; simp [hSuniv]

/-- **Universal `merge0n` evaluation**: `strandIso` conjugates `gammaFree (merge0n k l)` to
`qExtMul k l` for ALL $0 \le k, l$ with $k + l \le n$. -/
theorem gammaFree_map_merge0n (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hkl : k + l ≤ n) :
    (μ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
        (FreeSpider.strandObj K n l .up)).hom ≫
      ((gammaFree hq n).map (FreeSpider.merge0n K n k l hkl)).hom ≫
      (strandIso hq n (k + l) hkl).hom =
      ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ≫
        qExtMul hq n k l := by
  let F := gammaFree hq n
  -- Fold `gammaFree hq n` as `F` for rewriting with `F.map_comp`.
  change (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
      (F.map (FreeSpider.merge0n K n k l hkl)).hom ≫ (strandIso hq n (k + l) hkl).hom = _
  unfold FreeSpider.merge0n
  split_ifs with hk hl hlt
  · subst hk
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_zero_hom n, ← Category.comp_id (strandIso hq n l (by omega)).hom,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, qExtMul_zero_left]
    have hμl := gammaFree_μ_left_unit_eq (hq := hq) (n := n)
      (Y := FreeSpider.strandObj K n l .up) (FreeSpider.strandObj_zero .up)
      (gammaFree_obj_strandObj_zero n)
    have hsi : (F.map (eqToIso (by simp)).hom).hom ≫ (strandIso hq n (0 + l) hkl).hom =
        (strandIso hq n l (by omega)).hom ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l).symm)).hom := by
      rw [eqToIso_hom_obj_hom]
      exact strandIso_eq_congr (Nat.zero_add l).symm (by omega) hkl
    rw [reassoc_of% hμl, hsi, MonoidalCategory.tensorHom_def, Category.assoc,
      ← leftUnitor_naturality_assoc]
  · subst hl
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_zero_hom n, ← Category.comp_id (strandIso hq n k (by omega)).hom,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, qExtMul_zero_right]
    have hμr := gammaFree_μ_right_unit_eq (hq := hq) (n := n)
      (Y := FreeSpider.strandObj K n k .up) (FreeSpider.strandObj_zero .up)
      (gammaFree_obj_strandObj_zero n)
    rw [reassoc_of% hμr, eqToIso_hom_obj_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      MonoidalCategory.tensorHom_def', Category.assoc, ← rightUnitor_naturality]
    rfl
  · simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_mid_hom (k := k) (by omega) (by omega),
      strandIso_mid_hom (k := l) (by omega) (by omega),
      strandIso_mid_hom (k := k + l) (by omega) hlt]
    rw [reassoc_of% (gammaFree_μ_natural_mid (hq := hq) (k := k) (l := l)
        (by omega) (by omega) (by omega) (by omega))]
    have heq : (F.map (eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) (k + l) (by omega)
          hlt).symm).hom).hom ≫
        (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := k + l) (by omega) hlt)).hom =
        (eqToIso (gammaFree_obj_up hq (k := k + l) (by omega) hlt)).hom :=
      gammaFree_eqToIso_cancel_hom (FreeSpider.strandObj_up_eq (k + l) (by omega) hlt)
        (gammaFree_obj_strandObj_mid (by omega) hlt) (gammaFree_obj_up hq (by omega) hlt)
    rw [reassoc_of% heq, gammaFree_map_merge_up (by omega) (by omega) hlt,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · have htop : k + l = n := by omega
    have hnk : n - k = l := by omega
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_mid_hom (k := k) (by omega) (by omega),
      strandIso_mid_hom (k := l) (by omega) (by omega)]
    have hst_top : (strandIso hq n (k + l) hkl).hom =
        (eqToIso (gammaFree_obj_strandObj_top_of_eq (hq := hq) htop)).hom ≫
        (fundObjTopIso hq n).inv ≫ (eqToIso (congrArg (fundObj hq n) htop.symm)).hom := by
      have h1 := strandIso_eq_congr (hq := hq) htop hkl le_rfl
      rw [strandIso_top_hom (by omega)] at h1
      have h2 := congrArg (· ≫ (eqToIso (congrArg (fundObj hq n) htop.symm)).hom) h1.symm
      simp only [Category.assoc] at h2
      rw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
      rw [h2, eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToHom_trans_assoc]
      rfl
    rw [hst_top, ← qExtMul_top_eq htop]
    rw [reassoc_of% (gammaFree_μ_natural_mid (hq := hq) (k := k) (l := l)
        (by omega) (by omega) (by omega) (by omega))]
    have hsplit_lhs :
        ((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := k) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n k)).hom) ⊗ₘ
          ((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := l) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n l)).hom) =
        (((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := k) (by omega) (by omega))).hom ≫
            (eqToIso (gammaFree_obj_up hq (k := k) (by omega) (by omega))).inv) ⊗ₘ
          ((eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := l) (by omega) (by omega))).hom ≫
            (eqToIso (gammaFree_obj_up hq (k := l) (by omega) (by omega))).inv)) ≫
        (((eqToIso (gammaFree_obj_up hq (k := k) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n k)).hom) ⊗ₘ
          ((eqToIso (gammaFree_obj_up hq (k := l) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n l)).hom)) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hsplit_lhs, Category.assoc]
    congr 1
    -- Now reduce on `FreeSpider.up k ⊗ FreeSpider.up l`
    let Uk := FreeSpider.up K n k (by omega) (by omega)
    let Ul := FreeSpider.up K n l (by omega) (by omega)
    have hμ1 := congrArg (fun g ↦ g.hom) (Functor.LaxMonoidal.μ_natural_left F
      (FreeSpider.tagUpL (K := K) (n := n) k (by omega) (by omega)) Ul)
    have hμ2 := congrArg (fun g ↦ g.hom) (Functor.LaxMonoidal.μ_natural_left F
      (eqToIso (by
        exact (show FreeSpider.down K n (n - k) (by omega) (by omega) =
            FreeSpider.down K n l (by omega) (by omega) by
            simp [FreeSpider.down, FreeSpider.ofList, Strand.down, hnk]).trans
          (FreeSpider.up_rightDual (K := K) (n := n) l (by omega) (by omega)).symm)).hom Ul)
    have hev := congrArg (fun g ↦ g.hom)
      (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Ul)
    have hη : (η F).hom = (eqToIso (gammaFree_obj_unit (hq := hq) n)).hom := rfl
    simp only [ObjectProperty.FullSubcategory.comp_hom, hη] at hμ1 hμ2 hev
    have htop_cancel : (F.map (eqToIso (by
        rw [htop]; exact (FreeSpider.strandObj_top (K := K) (n := n) .up).symm)).hom).hom ≫
        (eqToIso (gammaFree_obj_strandObj_top_of_eq (hq := hq) htop)).hom =
        (eqToIso (gammaFree_obj_unit (hq := hq) n)).hom :=
      gammaFree_eqToIso_cancel_hom (show FreeSpider.strandObj K n (k + l) .up =
          𝟙_ (FreeSpider K n) by rw [htop]; exact FreeSpider.strandObj_top .up)
        (gammaFree_obj_strandObj_top_of_eq htop) (gammaFree_obj_unit n)
    rw [← reassoc_of% hμ1, ← reassoc_of% hμ2, reassoc_of% htop_cancel, reassoc_of% hev.symm]
    -- Cancel `(ρ_ (fundObj l)ᘁ).inv ≫ (ρ_ (fundObj l)ᘁ).hom` and apply
    -- `rightAdjointMate_comp_evaluation`
    have hnat_rho : ∀ (a : ℕ) (ha : a = l),
        (ρ_ (fundObj hq n a)ᘁ).inv ≫
          (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _) ha)).hom ≫
          (ρ_ (fundObj hq n l)ᘁ).hom =
        (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) ha)).hom := by
      intro a ha; subst ha; simp
    have hstep :
        (((ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k (by omega) ≫
            (ρ_ (fundObj hq n (n - k))ᘁ).inv) ▷ (fundObj hq n l ⊗ 𝟙_ _)) ≫
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _) hnk)).hom ▷
          (fundObj hq n l ⊗ 𝟙_ _)) ≫
        (((ρ_ (fundObj hq n l)ᘁ).hom ≫ ((ρ_ (fundObj hq n l)).hom)ᘁ) ▷
          (fundObj hq n l ⊗ 𝟙_ _)) ≫
        ε_ (fundObj hq n l ⊗ 𝟙_ _) (fundObj hq n l ⊗ 𝟙_ _)ᘁ =
        ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
        (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) hnk)).hom ▷ fundObj hq n l) ≫
        ε_ (fundObj hq n l) (fundObj hq n l)ᘁ := by
      rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc]
      conv_lhs =>
        enter [2, 2]
        rw [← MonoidalCategory.comp_whiskerRight_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, hnat_rho (n - k) hnk]
      rw [rightAdjointMate_comp_evaluation, MonoidalCategory.tensorHom_def, Category.assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc]
    have htag : (F.map (FreeSpider.tagUpL k (by omega) (by omega)) ▷ F.obj Ul).hom =
        ((ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k (by omega) ≫
          (ρ_ (fundObj hq n (n - k))ᘁ).inv) ▷ (fundObj hq n l ⊗ 𝟙_ _) :=
      congrArg (· ▷ (fundObj hq n l ⊗ 𝟙_ _)) (gammaFree_map_tagUpL hq (by omega) (by omega))
    have hmd : ((F.mapRightDualIso Ul).hom ▷ F.obj Ul).hom =
        ((ρ_ (fundObj hq n l)ᘁ).hom ≫ ((ρ_ (fundObj hq n l)).hom)ᘁ) ▷
          (fundObj hq n l ⊗ 𝟙_ _) := by
      have hm := congrArg (fun g : F.obj Ulᘁ ⟶ (F.obj Ul)ᘁ ↦ g.hom)
        (gammaFree_mapRightDualIso_up hq (k := l) (by omega) (by omega))
      rw [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at hm
      exact congrArg (· ▷ (fundObj hq n l ⊗ 𝟙_ _)) hm
    have heq_p : FreeSpider.down K n (n - k) (by omega) (by omega) = Ulᘁ :=
      (show FreeSpider.down K n (n - k) (by omega) (by omega) =
          FreeSpider.down K n l (by omega) (by omega) by
          simp [FreeSpider.down, FreeSpider.ofList, Strand.down, hnk]).trans
        (FreeSpider.up_rightDual (K := K) (n := n) l (by omega) (by omega)).symm
    have heq_d : (F.map (eqToIso heq_p).hom ▷ F.obj Ul).hom =
        (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _) hnk)).hom ▷
          (fundObj hq n l ⊗ 𝟙_ _) :=
      congrArg (· ▷ (fundObj hq n l ⊗ 𝟙_ _)) (eqToIso_hom_obj_hom (hq := hq) heq_p)
    have hcomp :
        (F.map (FreeSpider.tagUpL k (by omega) (by omega)) ▷ F.obj Ul).hom ≫
        (F.map (eqToIso heq_p).hom ▷ F.obj Ul).hom ≫
        ((F.mapRightDualIso Ul).hom ▷ F.obj Ul).hom ≫ (ε_ (F.obj Ul) (F.obj Ul)ᘁ).hom =
        ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
        (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) hnk)).hom ▷ fundObj hq n l) ≫
        ε_ (fundObj hq n l) (fundObj hq n l)ᘁ := by
      calc _ = (((ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k (by omega) ≫
              (ρ_ (fundObj hq n (n - k))ᘁ).inv) ▷ (fundObj hq n l ⊗ 𝟙_ _)) ≫
            ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _) hnk)).hom ▷
              (fundObj hq n l ⊗ 𝟙_ _)) ≫
            (((ρ_ (fundObj hq n l)ᘁ).hom ≫ ((ρ_ (fundObj hq n l)).hom)ᘁ) ▷
              (fundObj hq n l ⊗ 𝟙_ _)) ≫
            ε_ (fundObj hq n l ⊗ 𝟙_ _) (fundObj hq n l ⊗ 𝟙_ _)ᘁ := by
              rw [htag, heq_d, hmd]; rfl
        _ = _ := hstep
    have hcomp2 :
        (F.map (FreeSpider.tagUpL k (by omega) (by omega)) ▷ F.obj Ul).hom ≫
        (F.map (eqToIso heq_p).hom ▷ F.obj Ul).hom ≫
        ((F.mapRightDualIso Ul).hom ▷ F.obj Ul).hom ≫ (ε_ (F.obj Ul) (F.obj Ul)ᘁ).hom ≫
        (fundObjTopIso hq n).inv ≫ (eqToIso (congrArg (fundObj hq n) htop.symm)).hom =
        ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
        (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) hnk)).hom ▷ fundObj hq n l) ≫
        ε_ (fundObj hq n l) (fundObj hq n l)ᘁ ≫ (fundObjTopIso hq n).inv ≫
        (eqToIso (congrArg (fundObj hq n) htop.symm)).hom := by
      have h' := congrArg (· ≫ (fundObjTopIso hq n).inv ≫
        (eqToIso (congrArg (fundObj hq n) htop.symm)).hom) hcomp
      simp only [Category.assoc] at h'
      exact h'
    exact hcomp2.trans (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·)
      (eqToIso_up_hom_comp (by omega) (by omega) (ρ_ (fundObj hq n k)).hom).symm
      (eqToIso_up_hom_comp (by omega) (by omega) (ρ_ (fundObj hq n l)).hom).symm))

/-- **Universal `split0n` evaluation**: `strandIso` conjugates `gammaFree (split0n k l)` to
`qExtComul k l` for ALL $0 \le k, l$ with $k + l \le n$. -/
theorem gammaFree_map_split0n (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hkl : k + l ≤ n) :
    (strandIso hq n (k + l) hkl).inv ≫
      ((gammaFree hq n).map (FreeSpider.split0n K n k l hkl)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
        (FreeSpider.strandObj K n l .up)).hom ≫
      ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) =
      qExtComul hq n k l := by
  let F := gammaFree hq n
  -- Fold `gammaFree hq n` as `F` for rewriting with `F.map_comp`.
  change (strandIso hq n (k + l) hkl).inv ≫
      (F.map (FreeSpider.split0n K n k l hkl)).hom ≫
      (δ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom ≫
      ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) = _
  unfold FreeSpider.split0n
  split_ifs with hk hl hlt
  · subst hk
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [qExtComul_zero_left, strandIso_zero_hom n,
      ← Category.comp_id (strandIso hq n l (by omega)).hom,
      ← MonoidalCategory.tensorHom_comp_tensorHom]
    have hδl := gammaFree_δ_left_unit_eq (hq := hq) (n := n)
      (Y := FreeSpider.strandObj K n l .up) (FreeSpider.strandObj_zero .up)
      (gammaFree_obj_strandObj_zero n)
    have hsi : (strandIso hq n (0 + l) hkl).inv ≫
        (F.map (eqToIso (by simp)).hom).hom =
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
          (strandIso hq n l (by omega)).inv := by
      rw [eqToIso_hom_obj_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact strandIso_eq_congr (hq := hq) (Nat.zero_add l) hkl (by omega)
    rw [reassoc_of% hsi, reassoc_of% hδl,
      MonoidalCategory.tensorHom_def ((eqToIso (gammaFree_obj_strandObj_zero n)).hom),
      Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, ← leftUnitor_inv_naturality_assoc,
      Iso.inv_hom_id_assoc]
  · subst hl
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [qExtComul_zero_right, strandIso_zero_hom n,
      ← Category.comp_id (strandIso hq n k (by omega)).hom,
      ← MonoidalCategory.tensorHom_comp_tensorHom]
    have hδr := gammaFree_δ_right_unit_eq (hq := hq) (n := n)
      (Y := FreeSpider.strandObj K n k .up) (FreeSpider.strandObj_zero .up)
      (gammaFree_obj_strandObj_zero n)
    rw [reassoc_of% hδr, eqToIso_hom_obj_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      MonoidalCategory.tensorHom_def' ((strandIso hq n k (by omega)).hom), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← rightUnitor_inv_naturality_assoc]
    exact congrArg (· ≫ (ρ_ (fundObj hq n k)).inv ≫ _) (Iso.inv_hom_id _) |>.trans
      (Category.id_comp _)
  · simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_mid_hom (k := k) (by omega) (by omega),
      strandIso_mid_hom (k := l) (by omega) (by omega),
      strandIso_mid_inv (k := k + l) (by omega) hlt]
    rw [reassoc_of% (gammaFree_δ_natural_mid (hq := hq) (k := k) (l := l)
        (by omega) (by omega) (by omega) (by omega))]
    have h1 : (eqToIso (gammaFree_obj_strandObj_mid (hq := hq) (k := k + l) (by omega) hlt)).inv ≫
        (F.map (eqToIso (FreeSpider.strandObj_up_eq (K := K) (n := n) (k + l) (by omega)
          hlt)).hom).hom =
        (eqToIso (gammaFree_obj_up hq (k := k + l) (by omega) hlt)).inv :=
      gammaFree_eqToIso_cancel_inv (FreeSpider.strandObj_up_eq (k + l) (by omega) hlt)
        (gammaFree_obj_strandObj_mid (by omega) hlt) (gammaFree_obj_up hq (by omega) hlt)
    rw [Category.assoc, reassoc_of% h1, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact gammaFree_map_split_up (by omega) (by omega) hlt
  · have htop : k + l = n := by omega
    have hnk : n - k = l := by omega
    simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [strandIso_mid_hom (k := k) (by omega) (by omega),
      strandIso_mid_hom (k := l) (by omega) (by omega), ← qExtComul_top_eq htop]
    have hst_top : (strandIso hq n (k + l) hkl).inv =
        (eqToIso (congrArg (fundObj hq n) htop)).hom ≫ (fundObjTopIso hq n).hom ≫
        (eqToIso (gammaFree_obj_strandObj_top_of_eq (hq := hq) htop)).inv := by
      apply (cancel_epi (strandIso hq n (k + l) hkl).hom).mp
      rw [Iso.hom_inv_id]
      have h1 := strandIso_eq_congr (hq := hq) htop hkl le_rfl
      rw [strandIso_top_hom (by omega)] at h1
      rw [← Category.assoc, ← Category.assoc, ← h1, Category.assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id_assoc, eqToIso.hom, eqToIso.hom, eqToIso.inv,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
    rw [hst_top]
    simp only [Category.assoc]
    congr 1; congr 1
    have htop_cancel : (eqToIso (gammaFree_obj_strandObj_top_of_eq (hq := hq) htop)).inv ≫
        (F.map (eqToIso (show FreeSpider.strandObj K n (k + l) .up = 𝟙_ (FreeSpider K n) by
          rw [htop]; exact FreeSpider.strandObj_top .up)).hom).hom =
        (eqToIso (gammaFree_obj_unit (hq := hq) n)).inv :=
      gammaFree_eqToIso_cancel_inv (show FreeSpider.strandObj K n (k + l) .up =
          𝟙_ (FreeSpider K n) by rw [htop]; exact FreeSpider.strandObj_top .up)
        (gammaFree_obj_strandObj_top_of_eq htop) (gammaFree_obj_unit n)
    rw [reassoc_of% htop_cancel,
      reassoc_of% (gammaFree_δ_natural_mid (hq := hq) (k := k) (l := l)
        (by omega) (by omega) (by omega) (by omega)),
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    let Uk := FreeSpider.up K n k (by omega) (by omega)
    let hup_eq : FreeSpider.up K n (n - k) (by omega) (by omega) =
        FreeSpider.up K n l (by omega) (by omega) := by
      simp [FreeSpider.up, FreeSpider.ofList, Strand.up, hnk]
    let tagChain := (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k (by omega)
        (by omega))).hom ≫ FreeSpider.tagDownL k (by omega) (by omega) ≫ (eqToIso hup_eq).hom
    let rhsM : (fundObj hq n k)ᘁ ⟶ fundObj hq n l := ((-1 : K) ^ (k * (n - k))) •
      ((eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
        (Nat.sub_sub_self (show k ≤ n by omega)).symm)).hom ≫
        (qExtDualIso hq n (n - k) (by omega)).inv ≫ (eqToIso (congrArg (fundObj hq n) hnk)).hom)
    have hδR := congrArg (fun g ↦ g.hom) (Functor.OplaxMonoidal.δ_natural_right F Uk tagChain)
    have hcoev := congrArg (fun g ↦ g.hom)
      (Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := F) Uk)
    have hε : (ε F).hom = (eqToIso (gammaFree_obj_unit (hq := hq) n)).inv := rfl
    simp only [ObjectProperty.FullSubcategory.comp_hom, hε] at hδR hcoev
    rw [← reassoc_of% hδR, reassoc_of% hcoev.symm]
    have hinv : ((F.mapRightDualIso Uk).inv).hom =
        ((ρ_ (fundObj hq n k)).inv)ᘁ ≫ (ρ_ (fundObj hq n k)ᘁ).inv := by
      have h1 : (F.mapRightDualIso Uk).inv =
          ((ρ_ (repSLnFund hq n k (by omega) (by omega))).inv)ᘁ ≫
            (ρ_ (repSLnFund hq n k (by omega) (by omega))ᘁ).inv := by
        apply (cancel_epi (F.mapRightDualIso Uk).hom).mp
        have hm := gammaFree_mapRightDualIso_up hq (n := n) (k := k) (by omega) (by omega)
        have h2 : ((ρ_ (repSLnFund hq n k (by omega) (by omega))ᘁ).hom ≫
              ((ρ_ (repSLnFund hq n k (by omega) (by omega))).hom)ᘁ) ≫
              ((ρ_ (repSLnFund hq n k (by omega) (by omega))).inv)ᘁ ≫
              (ρ_ (repSLnFund hq n k (by omega) (by omega))ᘁ).inv = 𝟙 _ := by
          have hrm : ((ρ_ (repSLnFund hq n k (by omega) (by omega))).hom)ᘁ ≫
              ((ρ_ (repSLnFund hq n k (by omega) (by omega))).inv)ᘁ = 𝟙 _ := by
            rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
          rw [Category.assoc, reassoc_of% hrm, Iso.hom_inv_id]
        exact (Iso.hom_inv_id _).trans (h2.symm.trans (congrArg (· ≫ _) hm.symm))
      rw [h1, ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom]
      rfl
    have hnat_rho : ∀ (a : ℕ) (ha : a = l),
        (ρ_ (fundObj hq n a)).inv ≫
          (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) ha)).hom ≫
          (ρ_ (fundObj hq n l)).hom =
        (eqToIso (congrArg (fundObj hq n) ha)).hom := by
      intro a ha; subst ha; simp
    have hinner : ((F.mapRightDualIso Uk).inv).hom ≫ (F.map tagChain).hom ≫
        (ρ_ (fundObj hq n l)).hom = ((ρ_ (fundObj hq n k)).inv)ᘁ ≫ rhsM := by
      have hfm : (F.map tagChain).hom =
          (((-1 : K) ^ (k * (n - k))) • ((ρ_ (fundObj hq n k)ᘁ).hom ≫
            (eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
              (Nat.sub_sub_self (show k ≤ n by omega)).symm)).hom ≫
            (qExtDualIso hq n (n - k) (by omega)).inv ≫ (ρ_ (fundObj hq n (n - k))).inv)) ≫
          (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hnk)).hom := by
        have hcomp : (F.map tagChain).hom =
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k (by omega)
              (by omega))).hom).hom ≫
            (F.map (FreeSpider.tagDownL k (by omega) (by omega))).hom ≫
            (F.map (eqToIso hup_eq).hom).hom := by
          simp [tagChain, F.map_comp]
        have hid_up : (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k (by omega)
            (by omega))).hom).hom = 𝟙 ((fundObj hq n k)ᘁ ⊗ 𝟙_ _) := by
          rw [eqToIso_hom_obj_hom]
          exact eqToHom_refl ((fundObj hq n k)ᘁ ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) rfl
        have heq_f : (F.map (eqToIso hup_eq).hom).hom =
            (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hnk)).hom :=
          eqToIso_hom_obj_hom (hq := hq) hup_eq
        rw [hcomp, hid_up, gammaFree_map_tagDownL, heq_f]
        exact Category.id_comp _
      have hcalc : (((ρ_ (fundObj hq n k)).inv)ᘁ ≫ (ρ_ (fundObj hq n k)ᘁ).inv) ≫
          (((((-1 : K) ^ (k * (n - k))) • ((ρ_ (fundObj hq n k)ᘁ).hom ≫
            (eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
              (Nat.sub_sub_self (show k ≤ n by omega)).symm)).hom ≫
            (qExtDualIso hq n (n - k) (by omega)).inv ≫ (ρ_ (fundObj hq n (n - k))).inv)) ≫
            (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hnk)).hom) ≫
          (ρ_ (fundObj hq n l)).hom) = ((ρ_ (fundObj hq n k)).inv)ᘁ ≫ rhsM := by
        simp only [rhsM, Category.assoc, Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id_assoc]
        rw [hnat_rho (n - k) hnk]
      exact (congrArg₂ (· ≫ ·) hinv (congrArg (· ≫ _) hfm)).trans hcalc
    have hfinal : η_ (fundObj hq n k ⊗ 𝟙_ _) (fundObj hq n k ⊗ 𝟙_ _)ᘁ ≫
        ((fundObj hq n k ⊗ 𝟙_ _) ◁ (((ρ_ (fundObj hq n k)).inv)ᘁ ≫ rhsM)) ≫
        ((ρ_ (fundObj hq n k)).hom ▷ fundObj hq n l) =
        η_ (fundObj hq n k) (fundObj hq n k)ᘁ ≫ (fundObj hq n k ◁ rhsM) := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc, coevaluation_comp_rightAdjointMate_assoc,
        whisker_exchange, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    have htd :
        (((eqToIso (gammaFree_obj_up hq (n := n) (k := k) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n k)).hom) ⊗ₘ
          ((eqToIso (gammaFree_obj_up hq (n := n) (k := l) (by omega) (by omega))).hom ≫
            (ρ_ (fundObj hq n l)).hom)) =
        ((fundObj hq n k ⊗ 𝟙_ _) ◁ (ρ_ (fundObj hq n l)).hom) ≫
          ((ρ_ (fundObj hq n k)).hom ▷ fundObj hq n l) :=
      (congrArg₂ (· ⊗ₘ ·)
        (eqToIso_up_hom_comp (by omega) (by omega) (ρ_ (fundObj hq n k)).hom)
        (eqToIso_up_hom_comp (by omega) (by omega) (ρ_ (fundObj hq n l)).hom)).trans
        (MonoidalCategory.tensorHom_def' _ _)
    have hw :
        ((F.obj Uk ◁ (F.mapRightDualIso Uk).inv).hom ≫ (F.obj Uk ◁ F.map tagChain).hom) ≫
          ((fundObj hq n k ⊗ 𝟙_ _) ◁ (ρ_ (fundObj hq n l)).hom) =
        (fundObj hq n k ⊗ 𝟙_ _) ◁ (((ρ_ (fundObj hq n k)).inv)ᘁ ≫ rhsM) := by
      have h1 : ∀ {A B C D : FiniteHopfModuleCat K (UqSl K q n)}
          (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D),
          ((fundObj hq n k ⊗ 𝟙_ _) ◁ f ≫ (fundObj hq n k ⊗ 𝟙_ _) ◁ g) ≫
            (fundObj hq n k ⊗ 𝟙_ _) ◁ h = (fundObj hq n k ⊗ 𝟙_ _) ◁ (f ≫ g ≫ h) := by
        intros; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact (h1 ((F.mapRightDualIso Uk).inv).hom (F.map tagChain).hom
        (ρ_ (fundObj hq n l)).hom).trans (congrArg ((fundObj hq n k ⊗ 𝟙_ _) ◁ ·) hinner)
    have h4 : ∀ {A B C D E : FiniteHopfModuleCat K (UqSl K q n)}
        (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E),
        a ≫ b ≫ (c ≫ d) = ((a ≫ b) ≫ c) ≫ d := by intros; simp only [Category.assoc]
    have h2 := (congrArg (fun g ↦ (F.obj Uk ◁ (F.mapRightDualIso Uk).inv).hom ≫
      (F.obj Uk ◁ F.map tagChain).hom ≫ g) htd).trans
      ((h4 _ _ _ _).trans (congrArg (· ≫ ((ρ_ (fundObj hq n k)).hom ▷ fundObj hq n l)) hw))
    exact (congrArg ((η_ (F.obj Uk) (F.obj Uk)ᘁ).hom ≫ ·) h2).trans hfinal

end MergeSplit0n

section AssocCoassoc

variable {K : Type u} [Field K] {q : K}

/-! ### 2. Relation (2.6): Associativity and Coassociativity -/

/-- Associativity of `qExtMul` on `fundObj`. -/
theorem qExtMul_assoc (hq : q - q⁻¹ ≠ 0) (n k l m : ℕ) :
    (qExtMul hq n k l ▷ fundObj hq n m) ≫ qExtMul hq n (k + l) m =
      (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).hom ≫
        (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by
  apply tensor_hom_ext_tmul
  intro uv w
  rw [fundObj_basis_decomp (hq := hq) w, BialgebraModule.tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  have huv : ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n k) (fundObj hq n l),
      ((qExtMul hq n k l ▷ fundObj hq n m) ≫ qExtMul hq n (k + l) m).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) x (fundVec U)) =
      ((α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).hom ≫
        (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) x (fundVec U)) := by
    intro x
    let e := BialgebraModule.tensorEquiv K (UqSl K q n) (fundObj hq n k) (fundObj hq n l)
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    refine TensorProduct.inductionOn (motive := fun y ↦
      ((qExtMul hq n k l ▷ fundObj hq n m) ≫ qExtMul hq n (k + l) m).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (e.symm y) (fundVec U)) =
      ((α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).hom ≫
        (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (e.symm y) (fundVec U))) (e x) ?_ ?_
    · intro v₁ v₂
      have htm : e.symm (v₁ ⊗ₜ[K] v₂) = BialgebraModule.tmul K (UqSl K q n) v₁ v₂ := by
        apply e.injective; rw [e.apply_symm_apply, BialgebraModule.tensorEquiv_tmul]
      rw [htm, fundObj_basis_decomp (hq := hq) v₁, fundObj_basis_decomp (hq := hq) v₂]
      rw [BialgebraModule.sum_tmul, BialgebraModule.sum_tmul, map_sum, map_sum]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [BialgebraModule.tmul_sum, BialgebraModule.sum_tmul, map_sum, map_sum]
      refine sum_congr rfl fun T _ ↦ ?_
      erw [← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, ← BialgebraModule.smul_tmul',
        ← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
        hom_hom_tensor_smul, hom_hom_tensor_smul]
      congr 1; congr 1
      rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply]
      erw [FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.associator_hom_tmul,
        FiniteHopfModuleCat.whiskerLeft_tmul]
      rw [qExtMul_fundVec, qExtMul_fundVec]
      by_cases hST : Disjoint S.val T.val <;> by_cases hTU : Disjoint T.val U.val <;>
        by_cases hSU : Disjoint S.val U.val
      · have hSTU : Disjoint (S.val ∪ T.val) U.val := disjoint_union_left.mpr ⟨hSU, hTU⟩
        have hS_TU : Disjoint S.val (T.val ∪ U.val) := disjoint_union_right.mpr ⟨hST, hSU⟩
        simp only [hST, hTU, ↓reduceDIte, ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul,
          hom_hom_tensor_smul, hom_hom_smul, qExtMul_fundVec, hSTU, hS_TU, smul_smul]
        rw [eqToIso_fundObj_apply (Nat.add_assoc k l m).symm]
        congr 1
        · rw [← pow_add, ← pow_add, invCount_union_left hST, invCount_union_right hTU]
          congr 1; omega
        · congr 1; apply Subtype.ext; exact union_assoc S.val T.val U.val
      · have h1 : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦ hSU (disjoint_union_left.mp h).left
        have h2 : ¬ Disjoint S.val (T.val ∪ U.val) := fun h ↦ hSU (disjoint_union_right.mp h).right
        simp [hST, hTU, h1, h2, ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul,
          hom_hom_tensor_smul, qExtMul_fundVec]
      · have h1 : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦ hTU (disjoint_union_left.mp h).right
        simp [hST, hTU, h1, ← BialgebraModule.smul_tmul', BialgebraModule.tmul_zero,
          hom_hom_tensor_smul, qExtMul_fundVec]
      · have h1 : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦ hTU (disjoint_union_left.mp h).right
        simp [hST, hTU, h1, ← BialgebraModule.smul_tmul', BialgebraModule.tmul_zero,
          hom_hom_tensor_smul, qExtMul_fundVec]
      · have h2 : ¬ Disjoint S.val (T.val ∪ U.val) := fun h ↦ hST (disjoint_union_right.mp h).left
        simp [hST, hTU, h2, BialgebraModule.zero_tmul, BialgebraModule.tmul_smul,
          hom_hom_tensor_smul, qExtMul_fundVec]
      · have h2 : ¬ Disjoint S.val (T.val ∪ U.val) := fun h ↦ hST (disjoint_union_right.mp h).left
        simp [hST, hTU, h2, BialgebraModule.zero_tmul, BialgebraModule.tmul_smul,
          hom_hom_tensor_smul, qExtMul_fundVec]
      · simp [hST, hTU, BialgebraModule.zero_tmul, BialgebraModule.tmul_zero]
      · simp [hST, hTU, BialgebraModule.zero_tmul, BialgebraModule.tmul_zero]
    · intro y₁ y₂ h₁ h₂
      simp only [map_add, BialgebraModule.add_tmul, h₁, h₂]
  exact huv uv

/-- **Relation (2.6) (`eq:IH`, associativity)** holds under `gammaFree`. -/
theorem gammaFree_assoc_merge (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (hklm : k + l + m ≤ n) :
    (gammaFree hq n).map
      ((FreeSpider.merge0n K n k l (by omega) ▷ FreeSpider.strandObj K n m .up) ≫
          FreeSpider.merge0n K n (k + l) m hklm -
        (α_ (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)
            (FreeSpider.strandObj K n m .up)).hom ≫
          (FreeSpider.strandObj K n k .up ◁ FreeSpider.merge0n K n l m (by omega)) ≫
          FreeSpider.merge0n K n k (l + m) (by omega) ≫
          (eqToIso (by rw [Nat.add_assoc])).hom) = 0 := by
  let F := gammaFree hq n
  let Xk := FreeSpider.strandObj K n k .up
  let Xl := FreeSpider.strandObj K n l .up
  let Xm := FreeSpider.strandObj K n m .up
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom)).mp
  apply (cancel_mono (strandIso hq n (k + l + m) hklm).hom).mp
  -- Fold `gammaFree` / `strandObj` as `F` / `Xk` / `Xl` / `Xm` and reassociate `≫`.
  change ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom ≫
      (F.map ((FreeSpider.merge0n K n k l (by omega) ▷ Xm) ≫
        FreeSpider.merge0n K n (k + l) m hklm)).hom ≫
      (strandIso hq n (k + l + m) hklm).hom =
      ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom ≫
      (F.map ((α_ Xk Xl Xm).hom ≫ (Xk ◁ FreeSpider.merge0n K n l m (by omega)) ≫
        FreeSpider.merge0n K n k (l + m) (by omega) ≫
        (eqToIso (by rw [Nat.add_assoc])).hom)).hom ≫
      (strandIso hq n (k + l + m) hklm).hom
  simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  -- LHS reduces via `μ_natural_left` + `gammaFree_map_merge0n`
  have hLHS :
      ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom ≫
      (F.map (FreeSpider.merge0n K n k l (by omega) ▷ Xm)).hom ≫
      (F.map (FreeSpider.merge0n K n (k + l) m hklm)).hom ≫
      (strandIso hq n (k + l + m) hklm).hom =
      (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
        (strandIso hq n m (by omega)).hom) ≫
      (qExtMul hq n k l ▷ fundObj hq n m) ≫ qExtMul hq n (k + l) m := by
    have hμL := congrArg (fun g ↦ g.hom)
      (Functor.LaxMonoidal.μ_natural_left F (FreeSpider.merge0n K n k l (by omega)) Xm)
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hμL
    rw [← reassoc_of% hμL, gammaFree_map_merge0n hq hklm]
    have h1 := gammaFree_map_merge0n hq (n := n) (k := k) (l := l) (by omega)
    calc ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
          ((F.map (FreeSpider.merge0n K n k l (by omega))).hom ▷ (F.obj Xm).obj) ≫
          ((strandIso hq n (k + l) (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom) ≫
          qExtMul hq n (k + l) m
        = (((μ F Xk Xl).hom ≫ (F.map (FreeSpider.merge0n K n k l (by omega))).hom ≫
            (strandIso hq n (k + l) (by omega)).hom) ▷ (F.obj Xm).obj) ≫
          (fundObj hq n (k + l) ◁ (strandIso hq n m (by omega)).hom) ≫
          qExtMul hq n (k + l) m := by
            rw [MonoidalCategory.tensorHom_def]
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = ((((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ≫
            qExtMul hq n k l) ▷ (F.obj Xm).obj) ≫
          (fundObj hq n (k + l) ◁ (strandIso hq n m (by omega)).hom) ≫
          qExtMul hq n (k + l) m := by rw [h1]
      _ = (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
            (strandIso hq n m (by omega)).hom) ≫
          (qExtMul hq n k l ▷ fundObj hq n m) ≫ qExtMul hq n (k + l) m := by
            rw [MonoidalCategory.comp_whiskerRight_assoc, ← whisker_exchange_assoc,
              ← MonoidalCategory.tensorHom_def_assoc]
  -- RHS reduces via `associativity` + `μ_natural_right` + `gammaFree_map_merge0n`
  have hRHS :
      ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom ≫
      (F.map (α_ Xk Xl Xm).hom).hom ≫
      (F.map (Xk ◁ FreeSpider.merge0n K n l m (by omega))).hom ≫
      (F.map (FreeSpider.merge0n K n k (l + m) (by omega))).hom ≫
      (F.map (eqToIso (by rw [Nat.add_assoc])).hom).hom ≫
      (strandIso hq n (k + l + m) hklm).hom =
      (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
        (strandIso hq n m (by omega)).hom) ≫
      (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).hom ≫
      (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
      (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by
    have hα : ((μ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫ (μ F (Xk ⊗ Xl) Xm).hom ≫
        (F.map (α_ Xk Xl Xm).hom).hom =
        (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom ≫
          ((F.obj Xk).obj ◁ (μ F Xl Xm).hom) ≫ (μ F Xk (Xl ⊗ Xm)).hom := by
      have h := congrArg (fun g ↦ g.hom) (Functor.LaxMonoidal.associativity F Xk Xl Xm)
      exact h
    have hμR : ((F.obj Xk).obj ◁ (F.map (FreeSpider.merge0n K n l m (by omega))).hom) ≫
        (μ F Xk (FreeSpider.strandObj K n (l + m) .up)).hom =
        (μ F Xk (Xl ⊗ Xm)).hom ≫
          (F.map (Xk ◁ FreeSpider.merge0n K n l m (by omega))).hom := by
      have h := congrArg (fun g ↦ g.hom)
        (Functor.LaxMonoidal.μ_natural_right F Xk (FreeSpider.merge0n K n l m (by omega)))
      exact h
    rw [reassoc_of% hα, ← reassoc_of% hμR, eqToIso_hom_obj_hom,
      strandIso_eq_congr (Nat.add_assoc k l m).symm (by omega) hklm,
      reassoc_of% (gammaFree_map_merge0n hq (n := n) (k := k) (l := l + m) (by omega))]
    have h2 := gammaFree_map_merge0n hq (n := n) (k := l) (l := m) (by omega)
    calc (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom ≫
          ((F.obj Xk).obj ◁ (μ F Xl Xm).hom) ≫
          ((F.obj Xk).obj ◁ (F.map (FreeSpider.merge0n K n l m (by omega))).hom) ≫
          ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n (l + m) (by omega)).hom) ≫
          qExtMul hq n k (l + m) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom
        = (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom ≫
          ((F.obj Xk).obj ◁ ((μ F Xl Xm).hom ≫
            (F.map (FreeSpider.merge0n K n l m (by omega))).hom ≫
            (strandIso hq n (l + m) (by omega)).hom)) ≫
          ((strandIso hq n k (by omega)).hom ▷ fundObj hq n (l + m)) ≫
          qExtMul hq n k (l + m) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by
            rw [MonoidalCategory.tensorHom_def']
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom ≫
          ((F.obj Xk).obj ◁ (((strandIso hq n l (by omega)).hom ⊗ₘ
            (strandIso hq n m (by omega)).hom) ≫ qExtMul hq n l m)) ≫
          ((strandIso hq n k (by omega)).hom ▷ fundObj hq n (l + m)) ≫
          qExtMul hq n k (l + m) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by rw [h2]
      _ = (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom ≫
          ((strandIso hq n k (by omega)).hom ⊗ₘ
            ((strandIso hq n l (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom)) ≫
          (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by
            rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
              ← MonoidalCategory.tensorHom_def'_assoc]
      _ = (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
            (strandIso hq n m (by omega)).hom) ≫
          (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).hom ≫
          (fundObj hq n k ◁ qExtMul hq n l m) ≫ qExtMul hq n k (l + m) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m).symm)).hom := by
            rw [associator_naturality_assoc]
  rw [hLHS, hRHS, qExtMul_assoc]

/-- Coassociativity of `qExtComul` on `fundObj`. -/
theorem qExtComul_coassoc (hq : q - q⁻¹ ≠ 0) (n k l m : ℕ) :
    qExtComul hq n (k + l) m ≫ (qExtComul hq n k l ▷ fundObj hq n m) =
      (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m))).hom ≫
        qExtComul hq n k (l + m) ≫ (fundObj hq n k ◁ qExtComul hq n l m) ≫
        (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv := by
  have hnq : -q ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  apply fundObj_ext; intro W
  rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply,
    eqToIso_fundObj_apply (Nat.add_assoc k l m) W, qExtComul_fundVec, qExtComul_fundVec,
    hom_hom_tensor_smul, hom_hom_tensor_smul]
  erw [hom_hom_tensor_smul]
  rw [map_sum, map_sum, map_sum]
  -- Expand LHS inner sum
  let T3 := BialgebraModule.Tensor K (UqSl K q n)
    (BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n k) (fundObj hq n l)) (fundObj hq n m)
  have hL : (∑ U ∈ (powersetCard (k + l) W.val).attach,
      (qExtComul hq n k l ▷ fundObj hq n m).hom.hom
        (((-q) ^ (-(invCount (W.val \ U.val) U.val : ℤ))) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨U.val, (mem_powersetCard.mp U.property).right⟩)
            (fundVec (hq := hq) ⟨W.val \ U.val, by
              have h := mem_powersetCard.mp U.property
              rw [card_sdiff_of_subset h.left, W.property, h.right]; omega⟩)) : T3) =
      ((-1 : K) ^ (k * l)) •
        ∑ U ∈ (powersetCard (k + l) W.val).attach, ∑ S ∈ (powersetCard k U.val).attach,
          ((-q) ^ (-(invCount (W.val \ U.val) U.val : ℤ) - (invCount (U.val \ S.val) S.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨S.val, (mem_powersetCard.mp S.property).right⟩)
                (fundVec (hq := hq) ⟨U.val \ S.val, by
                  have hU := mem_powersetCard.mp U.property
                  have hS := mem_powersetCard.mp S.property
                  rw [card_sdiff_of_subset hS.left, hU.right, hS.right]; omega⟩))
              (fundVec (hq := hq) ⟨W.val \ U.val, by
                have h := mem_powersetCard.mp U.property
                rw [card_sdiff_of_subset h.left, W.property, h.right]; omega⟩) := by
    rw [smul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [hom_hom_tensor_smul]
    erw [FiniteHopfModuleCat.whiskerRight_tmul]
    rw [qExtComul_fundVec]
    erw [← BialgebraModule.smul_tmul', BialgebraModule.sum_tmul]
    rw [smul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    erw [← BialgebraModule.smul_tmul', smul_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_comm ((-q) ^ _), mul_assoc, ← zpow_add₀ hnq, sub_eq_add_neg]
  -- Expand RHS inner sum
  have hR : (∑ S ∈ (powersetCard k W.val).attach,
      (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv.hom.hom
        ((fundObj hq n k ◁ qExtComul hq n l m).hom.hom
          (((-q) ^ (-(invCount (W.val \ S.val) S.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨S.val, (mem_powersetCard.mp S.property).right⟩)
              (fundVec (hq := hq) ⟨W.val \ S.val, by
                have h := mem_powersetCard.mp S.property
                rw [card_sdiff_of_subset h.left, W.property, h.right]; omega⟩))) : T3) =
      ((-1 : K) ^ (l * m)) •
        ∑ S ∈ (powersetCard k W.val).attach, ∑ T ∈ (powersetCard l (W.val \ S.val)).attach,
          ((-q) ^ (-(invCount (W.val \ S.val) S.val : ℤ) -
              (invCount ((W.val \ S.val) \ T.val) T.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨S.val, (mem_powersetCard.mp S.property).right⟩)
                (fundVec (hq := hq) ⟨T.val, (mem_powersetCard.mp T.property).right⟩))
              (fundVec (hq := hq) ⟨(W.val \ S.val) \ T.val, by
                have hS := mem_powersetCard.mp S.property
                have hT := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset hT.left, card_sdiff_of_subset hS.left,
                  W.property, hS.right, hT.right]; omega⟩) := by
    rw [smul_sum]; refine sum_congr rfl fun S _ ↦ ?_
    rw [hom_hom_tensor_smul]; erw [hom_hom_tensor_smul, FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [qExtComul_fundVec]
    erw [BialgebraModule.tmul_smul, BialgebraModule.tmul_sum, hom_hom_tensor_smul, map_sum]
    rw [smul_sum, smul_sum, smul_sum]; refine sum_congr rfl fun T _ ↦ ?_
    erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, FiniteHopfModuleCat.associator_inv_tmul,
      smul_smul, smul_smul, smul_smul]
    congr 1; rw [mul_comm ((-q) ^ _), mul_assoc, ← zpow_add₀ hnq, sub_eq_add_neg]
  -- Match LHS/RHS inner sums to `hL`/`hR` at carrier type `T3`.
  change ((-1 : K) ^ ((k + l) * m)) •
      (∑ U ∈ (powersetCard (k + l) W.val).attach,
        (qExtComul hq n k l ▷ fundObj hq n m).hom.hom
          (((-q) ^ (-(invCount (W.val \ U.val) U.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨U.val, (mem_powersetCard.mp U.property).right⟩)
              (fundVec (hq := hq) ⟨W.val \ U.val, by
                have h := mem_powersetCard.mp U.property
                rw [card_sdiff_of_subset h.left, W.property, h.right]; omega⟩)) : T3) =
    ((-1 : K) ^ (k * (l + m))) •
      (∑ S ∈ (powersetCard k W.val).attach,
        (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv.hom.hom
          ((fundObj hq n k ◁ qExtComul hq n l m).hom.hom
            (((-q) ^ (-(invCount (W.val \ S.val) S.val : ℤ))) •
              BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨S.val, (mem_powersetCard.mp S.property).right⟩)
                (fundVec (hq := hq) ⟨W.val \ S.val, by
                  have h := mem_powersetCard.mp S.property
                  rw [card_sdiff_of_subset h.left, W.property, h.right]; omega⟩))) : T3)
  rw [hL, hR, smul_smul, smul_smul, ← pow_add, ← pow_add,
    (by ring : (k + l) * m + k * l = k * (l + m) + l * m)]
  congr 1
  rw [sum_sigma', sum_sigma']
  refine Finset.sum_equiv
    { toFun := fun ⟨U, S⟩ ↦
        ⟨⟨S.val, mem_powersetCard.mpr
          ⟨(mem_powersetCard.mp S.property).left.trans (mem_powersetCard.mp U.property).left,
            (mem_powersetCard.mp S.property).right⟩⟩,
         ⟨U.val \ S.val, mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff (mem_powersetCard.mp U.property).left Subset.rfl, by
            have hU := mem_powersetCard.mp U.property
            have hS := mem_powersetCard.mp S.property
            rw [card_sdiff_of_subset hS.left, hU.right, hS.right]; omega⟩⟩⟩
      invFun := fun ⟨S, T⟩ ↦
        ⟨⟨S.val ∪ T.val, mem_powersetCard.mpr
          ⟨union_subset (mem_powersetCard.mp S.property).left
              ((mem_powersetCard.mp T.property).left.trans sdiff_subset), by
            have hS := mem_powersetCard.mp S.property
            have hT := mem_powersetCard.mp T.property
            have hd : Disjoint S.val T.val :=
              disjoint_sdiff_self_right.mono_right hT.left
            rw [card_union_of_disjoint hd, hS.right, hT.right]⟩⟩,
         ⟨S.val, mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp S.property).right⟩⟩⟩
      left_inv := fun ⟨U, S⟩ ↦ by
        refine Sigma.ext
          (Subtype.ext (union_sdiff_of_subset (mem_powersetCard.mp S.property).left)) ?_
        dsimp only
        exact (Subtype.heq_iff_coe_eq (fun x ↦ by
          simp [union_sdiff_of_subset (mem_powersetCard.mp S.property).left])).mpr rfl
      right_inv := fun ⟨S, T⟩ ↦ by
        have hd : Disjoint S.val T.val :=
          disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp T.property).left
        refine Sigma.ext rfl ?_; simp only [heq_eq_eq]
        exact Subtype.ext (union_sdiff_cancel_left hd) }
    (fun _ ↦ by simp) (fun ⟨U, S⟩ _ ↦ ?_)
  have hU := mem_powersetCard.mp U.property; have hS := mem_powersetCard.mp S.property
  have hws : W.val \ S.val = (U.val \ S.val) ∪ (W.val \ U.val) := by
    ext x; simp only [mem_sdiff, mem_union]
    constructor
    · intro ⟨hxW, hxS⟩
      by_cases hxU : x ∈ U.val
      · exact Or.inl ⟨hxU, hxS⟩
      · exact Or.inr ⟨hxW, hxU⟩
    · rintro (⟨hxU, hxS⟩ | ⟨hxW, hxU⟩)
      · exact ⟨hU.left hxU, hxS⟩
      · exact ⟨hxW, fun hxS ↦ hxU (hS.left hxS)⟩
  have hwu : (W.val \ S.val) \ (U.val \ S.val) = W.val \ U.val := by
    ext x; simp only [mem_sdiff]
    constructor
    · intro ⟨⟨hxW, hxS⟩, hnot⟩
      exact ⟨hxW, fun hxU ↦ hnot ⟨hxU, hxS⟩⟩
    · intro ⟨hxW, hxU⟩
      exact ⟨⟨hxW, fun hxS ↦ hxU (hS.left hxS)⟩, fun h ↦ hxU h.left⟩
  have hd1 : Disjoint (U.val \ S.val) (W.val \ U.val) :=
    disjoint_sdiff_self_right.mono_left sdiff_subset
  have hd2 : Disjoint S.val (U.val \ S.val) := disjoint_sdiff_self_right
  have hinvU : invCount (W.val \ U.val) U.val =
      invCount (W.val \ U.val) S.val + invCount (W.val \ U.val) (U.val \ S.val) := by
    rw [← invCount_union_right hd2, union_sdiff_of_subset hS.left]
  have hexp : -(invCount (W.val \ U.val) U.val : ℤ) - (invCount (U.val \ S.val) S.val : ℤ) =
      -(invCount (W.val \ S.val) S.val : ℤ) -
        (invCount ((W.val \ S.val) \ (U.val \ S.val)) (U.val \ S.val) : ℤ) := by
    rw [hwu, hws, invCount_union_left hd1, hinvU]
    push_cast; ring
  refine congrArg₂ (· • ·) (congrArg ((-q) ^ ·) hexp) ?_
  dsimp only
  exact congrArg₂ (BialgebraModule.tmul K (UqSl K q n))
    (congrArg₂ (BialgebraModule.tmul K (UqSl K q n))
      (congrArg (fundVec (hq := hq)) (Subtype.ext rfl))
      (congrArg (fundVec (hq := hq)) (Subtype.ext rfl)))
    (congrArg (fundVec (hq := hq)) (Subtype.ext hwu.symm))

/-- Arrow-reversed **Relation (2.6) (`eq:IH`, coassociativity)** holds under `gammaFree`. -/
theorem gammaFree_coassoc_split (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (hklm : k + l + m ≤ n) :
    (gammaFree hq n).map
      (FreeSpider.split0n K n (k + l) m hklm ≫
          (FreeSpider.split0n K n k l (by omega) ▷ FreeSpider.strandObj K n m .up) -
        (eqToIso (by rw [Nat.add_assoc])).hom ≫
          FreeSpider.split0n K n k (l + m) (by omega) ≫
          (FreeSpider.strandObj K n k .up ◁ FreeSpider.split0n K n l m (by omega)) ≫
          (α_ (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)
            (FreeSpider.strandObj K n m .up)).inv) = 0 := by
  let F := gammaFree hq n
  let Xk := FreeSpider.strandObj K n k .up
  let Xl := FreeSpider.strandObj K n l .up
  let Xm := FreeSpider.strandObj K n m .up
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (strandIso hq n (k + l + m) hklm).inv).mp
  apply (cancel_mono ((δ F (Xk ⊗ Xl) Xm).hom ≫ ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
    (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
      (strandIso hq n m (by omega)).hom))).mp
  simp only [Category.assoc]
  -- Fold `gammaFree` / `strandObj` as `F` / `Xk` / `Xl` / `Xm`.
  change (strandIso hq n (k + l + m) hklm).inv ≫
      (F.map (FreeSpider.split0n K n (k + l) m hklm ≫
        (FreeSpider.split0n K n k l (by omega) ▷ Xm))).hom ≫ _ =
      (strandIso hq n (k + l + m) hklm).inv ≫
      (F.map ((eqToIso (by rw [Nat.add_assoc])).hom ≫
        FreeSpider.split0n K n k (l + m) (by omega) ≫
        (Xk ◁ FreeSpider.split0n K n l m (by omega)) ≫
        (α_ Xk Xl Xm).inv)).hom ≫ _
  simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  -- LHS reduces via `δ_natural_left` + `gammaFree_map_split0n`
  have hLHS :
      (strandIso hq n (k + l + m) hklm).inv ≫
      (F.map (FreeSpider.split0n K n (k + l) m hklm)).hom ≫
      (F.map (FreeSpider.split0n K n k l (by omega) ▷ Xm)).hom ≫
      (δ F (Xk ⊗ Xl) Xm).hom ≫ ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
      (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
        (strandIso hq n m (by omega)).hom) =
      qExtComul hq n (k + l) m ≫ (qExtComul hq n k l ▷ fundObj hq n m) := by
    have hδL : (δ F (FreeSpider.strandObj K n (k + l) .up) Xm).hom ≫
        ((F.map (FreeSpider.split0n K n k l (by omega))).hom ▷ (F.obj Xm).obj) =
        (F.map (FreeSpider.split0n K n k l (by omega) ▷ Xm)).hom ≫
        (δ F (Xk ⊗ Xl) Xm).hom := by
      have h := congrArg (fun g ↦ g.hom)
        (Functor.OplaxMonoidal.δ_natural_left F (FreeSpider.split0n K n k l (by omega)) Xm)
      exact h
    rw [← reassoc_of% hδL]
    have h1 := gammaFree_map_split0n hq (n := n) (k := k + l) (l := m) hklm
    have h2 := gammaFree_map_split0n hq (n := n) (k := k) (l := l) (by omega)
    calc (strandIso hq n (k + l + m) hklm).inv ≫
          (F.map (FreeSpider.split0n K n (k + l) m hklm)).hom ≫
          (δ F (FreeSpider.strandObj K n (k + l) .up) Xm).hom ≫
          ((F.map (FreeSpider.split0n K n k l (by omega))).hom ▷ (F.obj Xm).obj) ≫
          ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
          (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
            (strandIso hq n m (by omega)).hom)
        = (strandIso hq n (k + l + m) hklm).inv ≫
          (F.map (FreeSpider.split0n K n (k + l) m hklm)).hom ≫
          (δ F (FreeSpider.strandObj K n (k + l) .up) Xm).hom ≫
          ((strandIso hq n (k + l) (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom) ≫
          (((strandIso hq n (k + l) (by omega)).inv ≫
            (F.map (FreeSpider.split0n K n k l (by omega))).hom ≫
            (δ F Xk Xl).hom ≫
            ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom)) ▷
            fundObj hq n m) := by
            dsimp only [F, Xk, Xl, Xm]
            rw [MonoidalCategory.tensorHom_def' ((strandIso hq n (k + l) (by omega)).hom),
              MonoidalCategory.tensorHom_def
                ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom)]
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
            have hex1 :
                ((δ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
                    (FreeSpider.strandObj K n l .up)).hom ▷
                  ((gammaFree hq n).obj (FreeSpider.strandObj K n m .up)).obj) ≫
                ((((gammaFree hq n).obj (FreeSpider.strandObj K n k .up)).obj ⊗
                    ((gammaFree hq n).obj (FreeSpider.strandObj K n l .up)).obj) ◁
                  (strandIso hq n m (by omega)).hom) =
                (((gammaFree hq n).obj (FreeSpider.strandObj K n k .up ⊗
                    FreeSpider.strandObj K n l .up)).obj ◁
                  (strandIso hq n m (by omega)).hom) ≫
                ((δ (gammaFree hq n) (FreeSpider.strandObj K n k .up)
                    (FreeSpider.strandObj K n l .up)).hom ▷ fundObj hq n m) :=
              (whisker_exchange _ _).symm
            rw [← whisker_exchange, reassoc_of% hex1, ← whisker_exchange_assoc]
            conv_rhs =>
              rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
                MonoidalCategory.id_whiskerRight, Category.id_comp]
      _ = qExtComul hq n (k + l) m ≫ (qExtComul hq n k l ▷ fundObj hq n m) := by
            rw [reassoc_of% h1, h2]
  -- RHS reduces via `coassociativity` + `δ_natural_right` + `gammaFree_map_split0n`
  have hRHS :
      (strandIso hq n (k + l + m) hklm).inv ≫
      (F.map (eqToIso (by rw [Nat.add_assoc])).hom).hom ≫
      (F.map (FreeSpider.split0n K n k (l + m) (by omega))).hom ≫
      (F.map (Xk ◁ FreeSpider.split0n K n l m (by omega))).hom ≫
      (F.map (α_ Xk Xl Xm).inv).hom ≫
      (δ F (Xk ⊗ Xl) Xm).hom ≫ ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
      (((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n l (by omega)).hom) ⊗ₘ
        (strandIso hq n m (by omega)).hom) =
      (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m))).hom ≫
        qExtComul hq n k (l + m) ≫ (fundObj hq n k ◁ qExtComul hq n l m) ≫
        (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv := by
    have hα : (F.map (α_ Xk Xl Xm).inv).hom ≫ (δ F (Xk ⊗ Xl) Xm).hom ≫
        ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) =
        (δ F Xk (Xl ⊗ Xm)).hom ≫ ((F.obj Xk).obj ◁ (δ F Xl Xm).hom) ≫
        (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).inv := by
      have h : (δ F (Xk ⊗ Xl) Xm).hom ≫ ((δ F Xk Xl).hom ▷ (F.obj Xm).obj) ≫
          (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).hom =
          (F.map (α_ Xk Xl Xm).hom).hom ≫ (δ F Xk (Xl ⊗ Xm)).hom ≫
            ((F.obj Xk).obj ◁ (δ F Xl Xm).hom) := by
        have h' := congrArg (fun g ↦ g.hom) (Functor.OplaxMonoidal.associativity F Xk Xl Xm)
        exact h'
      have h' := congrArg (fun g ↦ (F.map (α_ Xk Xl Xm).inv).hom ≫ g ≫
        (α_ (F.obj Xk).obj (F.obj Xl).obj (F.obj Xm).obj).inv) h
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
      have hF : (F.map (α_ Xk Xl Xm).inv).hom ≫ (F.map (α_ Xk Xl Xm).hom).hom = 𝟙 _ := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, ← F.map_comp, Iso.inv_hom_id, F.map_id]
        rfl
      rw [reassoc_of% hF] at h'
      exact h'
    have hδR : (δ F Xk (FreeSpider.strandObj K n (l + m) .up)).hom ≫
        ((F.obj Xk).obj ◁ (F.map (FreeSpider.split0n K n l m (by omega))).hom) =
        (F.map (Xk ◁ FreeSpider.split0n K n l m (by omega))).hom ≫
        (δ F Xk (Xl ⊗ Xm)).hom := by
      have h := congrArg (fun g ↦ g.hom)
        (Functor.OplaxMonoidal.δ_natural_right F Xk (FreeSpider.split0n K n l m (by omega)))
      exact h
    have hsi : (strandIso hq n (k + l + m) hklm).inv ≫
        (F.map (eqToIso (by rw [Nat.add_assoc])).hom).hom =
        (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc k l m))).hom ≫
        (strandIso hq n (k + (l + m)) (by omega)).inv := by
      rw [eqToIso_hom_obj_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact strandIso_eq_congr (hq := hq) (Nat.add_assoc k l m) hklm (by omega)
    rw [reassoc_of% hsi, reassoc_of% hα, ← reassoc_of% hδR, ← associator_inv_naturality]
    congr 1
    have h1 := gammaFree_map_split0n hq (n := n) (k := k) (l := l + m) (by omega)
    have h2 := gammaFree_map_split0n hq (n := n) (k := l) (l := m) (by omega)
    calc (strandIso hq n (k + (l + m)) (by omega)).inv ≫
          (F.map (FreeSpider.split0n K n k (l + m) (by omega))).hom ≫
          (δ F Xk (FreeSpider.strandObj K n (l + m) .up)).hom ≫
          ((F.obj Xk).obj ◁ (F.map (FreeSpider.split0n K n l m (by omega))).hom) ≫
          ((F.obj Xk).obj ◁ (δ F Xl Xm).hom) ≫
          ((strandIso hq n k (by omega)).hom ⊗ₘ
            ((strandIso hq n l (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom)) ≫
          (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv
        = (strandIso hq n (k + (l + m)) (by omega)).inv ≫
          (F.map (FreeSpider.split0n K n k (l + m) (by omega))).hom ≫
          (δ F Xk (FreeSpider.strandObj K n (l + m) .up)).hom ≫
          ((strandIso hq n k (by omega)).hom ⊗ₘ (strandIso hq n (l + m) (by omega)).hom) ≫
          (fundObj hq n k ◁ ((strandIso hq n (l + m) (by omega)).inv ≫
            (F.map (FreeSpider.split0n K n l m (by omega))).hom ≫
            (δ F Xl Xm).hom ≫
            ((strandIso hq n l (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom))) ≫
          (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv := by
            dsimp only [F, Xk, Xl, Xm]
            rw [MonoidalCategory.tensorHom_def ((strandIso hq n k (by omega)).hom)
                ((strandIso hq n (l + m) (by omega)).hom),
              MonoidalCategory.tensorHom_def' ((strandIso hq n k (by omega)).hom)
                ((strandIso hq n l (by omega)).hom ⊗ₘ (strandIso hq n m (by omega)).hom)]
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
            have hex2 :
                (((gammaFree hq n).obj (FreeSpider.strandObj K n k .up)).obj ◁
                  (δ (gammaFree hq n) (FreeSpider.strandObj K n l .up)
                    (FreeSpider.strandObj K n m .up)).hom) ≫
                ((strandIso hq n k (by omega)).hom ▷
                  (((gammaFree hq n).obj (FreeSpider.strandObj K n l .up)).obj ⊗
                    ((gammaFree hq n).obj (FreeSpider.strandObj K n m .up)).obj)) =
                ((strandIso hq n k (by omega)).hom ▷
                  ((gammaFree hq n).obj (FreeSpider.strandObj K n l .up ⊗
                    FreeSpider.strandObj K n m .up)).obj) ≫
                (fundObj hq n k ◁
                  (δ (gammaFree hq n) (FreeSpider.strandObj K n l .up)
                    (FreeSpider.strandObj K n m .up)).hom) :=
              whisker_exchange _ _
            rw [whisker_exchange_assoc, reassoc_of% hex2, whisker_exchange_assoc]
            conv_rhs =>
              rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
                MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = qExtComul hq n k (l + m) ≫ (fundObj hq n k ◁ qExtComul hq n l m) ≫
          (α_ (fundObj hq n k) (fundObj hq n l) (fundObj hq n m)).inv := by
            rw [reassoc_of% h1, h2]
  rw [hLHS, hRHS, qExtComul_coassoc]

end AssocCoassoc

end Papers.arxiv_1210_6437

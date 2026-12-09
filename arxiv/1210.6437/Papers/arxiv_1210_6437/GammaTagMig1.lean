/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaBigon

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tag Migration Relations (2.7) under $\Gamma_n^{\mathrm{free}}$

Proves Relation (2.7) (`gammaFree_tag_migration1`) and its mirror reflection
(`gammaFree_tag_migration1_mirror`) under `gammaFree`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u
section UpDownIso

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- Opaque object equality for `gammaFree` on `FreeSpider.up`. -/
theorem gammaFree_obj_up_eq (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.up K n k hk0 hkn)).obj = fundObj hq n k ⊗ 𝟙_ _ := rfl

/-- Opaque object equality for `gammaFree` on `FreeSpider.down`. -/
theorem gammaFree_obj_down_eq (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.down K n k hk0 hkn)).obj = (fundObj hq n k)ᘁ ⊗ 𝟙_ _ := rfl

/-- Canonical isomorphism `((gammaFree hq n).obj (up k)).obj ≅ fundObj hq n k`. -/
def upIso (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.up K n k hk0 hkn)).obj ≅ fundObj hq n k :=
  eqToIso (gammaFree_obj_up_eq hq hk0 hkn) ≪≫ ρ_ (fundObj hq n k)

/-- Canonical isomorphism `((gammaFree hq n).obj (down k)).obj ≅ (fundObj hq n k)ᘁ`. -/
def downIso (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.down K n k hk0 hkn)).obj ≅ (fundObj hq n k)ᘁ :=
  eqToIso (gammaFree_obj_down_eq hq hk0 hkn) ≪≫ ρ_ (fundObj hq n k)ᘁ

theorem upIso_comp_merge (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    ((upIso hq hk (by omega)).inv ⊗ₘ (upIso hq hl (by omega)).inv) ≫
      (μ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom ≫
      ((gammaFree hq n).map (FreeSpider.merge k l hk hl hkl)).hom ≫
      (upIso hq (by omega) hkl).hom = qExtMul hq n k l := by
  have hm :
      ((eqToIso (gammaFree_obj_up_eq hq hk (by omega))).inv ⊗ₘ
          (eqToIso (gammaFree_obj_up_eq hq hl (by omega))).inv) ≫
        (μ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
          (FreeSpider.up K n l hl (by omega))).hom ≫
        ((gammaFree hq n).map (FreeSpider.merge k l hk hl hkl)).hom ≫
        (eqToIso (gammaFree_obj_up_eq hq (by omega) hkl)).hom =
      ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
        qExtMul hq n k l ≫ (ρ_ (fundObj hq n (k + l))).inv := by
    have h0 : ∀ {X₁ X₂ Z₁ : FiniteHopfModuleCat K (UqSl K q n)} (f : X₁ ⊗ X₂ ⟶ Z₁),
        ((eqToIso (rfl : X₁ = X₁)).inv ⊗ₘ (eqToIso (rfl : X₂ = X₂)).inv) ≫
          f ≫ (eqToIso (rfl : Z₁ = Z₁)).hom = f := fun f ↦ by simp
    exact (h0 ((μ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
      (FreeSpider.up K n l hl (by omega))).hom ≫
      ((gammaFree hq n).map (FreeSpider.merge k l hk hl hkl)).hom)).trans
      (gammaFree_map_merge hq hk hl hkl)
  unfold upIso
  simp only [Iso.trans_hom, Iso.trans_inv]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc, reassoc_of% hm,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

theorem upIso_comp_split (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (upIso hq (by omega) hkl).inv ≫
      ((gammaFree hq n).map (FreeSpider.split k l hk hl hkl)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom ≫
      ((upIso hq hk (by omega)).hom ⊗ₘ (upIso hq hl (by omega)).hom) = qExtComul hq n k l := by
  have hs :
      (eqToIso (gammaFree_obj_up_eq hq (by omega) hkl)).inv ≫
        ((gammaFree hq n).map (FreeSpider.split k l hk hl hkl)).hom ≫
        (δ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
          (FreeSpider.up K n l hl (by omega))).hom ≫
        ((eqToIso (gammaFree_obj_up_eq hq hk (by omega))).hom ⊗ₘ
          (eqToIso (gammaFree_obj_up_eq hq hl (by omega))).hom) =
      (ρ_ (fundObj hq n (k + l))).hom ≫ qExtComul hq n k l ≫
        ((ρ_ (fundObj hq n k)).inv ⊗ₘ (ρ_ (fundObj hq n l)).inv) := by
    have h0 : ∀ {X₁ M Z₁ Z₂ : FiniteHopfModuleCat K (UqSl K q n)}
        (f : X₁ ⟶ M) (g : M ⟶ Z₁ ⊗ Z₂),
        (eqToIso (rfl : X₁ = X₁)).inv ≫ f ≫ g ≫
          ((eqToIso (rfl : Z₁ = Z₁)).hom ⊗ₘ (eqToIso (rfl : Z₂ = Z₂)).hom) = f ≫ g :=
      fun _ _ ↦ by simp
    exact (h0 ((gammaFree hq n).map (FreeSpider.split k l hk hl hkl)).hom
      (δ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom).trans
      (gammaFree_map_split hq hk hl hkl)
  unfold upIso
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, reassoc_of% hs, Iso.inv_hom_id_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.comp_id]

theorem upIso_comp_tagUpL (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (upIso hq hk hkn).inv ≫
      ((gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom ≫
      (downIso hq (by omega) (by omega)).hom = qExtDual hq n k hkn.le := by
  have ht :
      (eqToIso (gammaFree_obj_up_eq hq hk hkn)).inv ≫
        ((gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom ≫
        (eqToIso (gammaFree_obj_down_eq hq (by omega) (by omega))).hom =
      (ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k hkn.le ≫
        (ρ_ (fundObj hq n (n - k))ᘁ).inv := by
    have h0 : ∀ {X₁ Z₁ : FiniteHopfModuleCat K (UqSl K q n)} (f : X₁ ⟶ Z₁),
        (eqToIso (rfl : X₁ = X₁)).inv ≫ f ≫ (eqToIso (rfl : Z₁ = Z₁)).hom = f := fun f ↦ by simp
    exact (h0 ((gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom).trans
      (gammaFree_map_tagUpL hq hk hkn)
  unfold upIso downIso
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [reassoc_of% ht, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem upIso_comp_tagUpR (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (upIso hq hk hkn).inv ≫
      ((gammaFree hq n).map (FreeSpider.tagUpR k hk hkn)).hom ≫
      (downIso hq (by omega) (by omega)).hom =
      ((-1 : K) ^ (k * (n - k))) • qExtDual hq n k hkn.le := by
  have h1 := congrArg (fun f ↦ f.hom) (gammaFree_map_tagUpR hq hk hkn)
  have hsm : (((-1 : K) ^ (k * (n - k))) •
      (gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom =
      ((-1 : K) ^ (k * (n - k))) •
        ((gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom := rfl
  rw [hsm] at h1
  rw [h1, Linear.smul_comp, Linear.comp_smul, upIso_comp_tagUpL]

theorem downIso_eq_mapRightDualIso (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (hm1 : 0 < m) (hm2 : m < n) :
    ((gammaFree hq n).map (eqToIso (FreeSpider.up_rightDual m hm1 hm2).symm).hom).hom ≫
      ((gammaFree hq n).mapRightDualIso (FreeSpider.up K n m hm1 hm2)).hom.hom ≫
      ((upIso hq hm1 hm2).inv)ᘁ = (downIso hq hm1 hm2).hom := by
  have hmd :
      (eqToIso (gammaFree_obj_down_eq hq hm1 hm2)).inv ≫
        ((gammaFree hq n).map (eqToIso (FreeSpider.up_rightDual m hm1 hm2).symm).hom).hom ≫
        ((gammaFree hq n).mapRightDualIso (FreeSpider.up K n m hm1 hm2)).hom.hom ≫
        ((eqToIso (gammaFree_obj_up_eq hq hm1 hm2)).inv)ᘁ =
      (ρ_ (fundObj hq n m)ᘁ).hom ≫ ((ρ_ (fundObj hq n m)).hom)ᘁ := by
    have h1 := congrArg (fun f ↦ f.hom)
      (gammaFree_mapRightDualIso_up hq (n := n) (k := m) hm1 hm2)
    rw [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at h1
    have hf : ((gammaFree hq n).map (eqToIso (FreeSpider.up_rightDual m hm1 hm2).symm).hom).hom ≫
        ((gammaFree hq n).mapRightDualIso (FreeSpider.up K n m hm1 hm2)).hom.hom =
        (ρ_ (fundObj hq n m)ᘁ).hom ≫ ((ρ_ (fundObj hq n m)).hom)ᘁ := by
      rw [eqToIso_hom_obj_hom]
      have heq : ∀ {X Y : FiniteHopfModuleCat K (UqSl K q n)} (e : X = X) (g : X ⟶ Y),
          eqToHom e ≫ g = g := fun _ _ ↦ by simp
      exact (heq rfl _).trans h1
    have h0 : ∀ {X₁ M Z₁ : FiniteHopfModuleCat K (UqSl K q n)} (f : X₁ ⟶ M) (g : M ⟶ Z₁ᘁ),
        (eqToIso (rfl : X₁ = X₁)).inv ≫ f ≫ g ≫ ((eqToIso (rfl : Z₁ = Z₁)).inv)ᘁ = f ≫ g :=
      fun _ _ ↦ by simp [rightAdjointMate_id]
    exact (h0 ((gammaFree hq n).map (eqToIso (FreeSpider.up_rightDual m hm1 hm2).symm).hom).hom
      ((gammaFree hq n).mapRightDualIso (FreeSpider.up K n m hm1 hm2)).hom.hom).trans hf
  apply (cancel_epi (eqToIso (gammaFree_obj_down_eq hq hm1 hm2)).inv).mp
  unfold upIso downIso
  simp only [Iso.trans_hom, Iso.trans_inv, comp_rightAdjointMate]
  rw [Iso.inv_hom_id_assoc, reassoc_of% hmd, ← comp_rightAdjointMate, Iso.inv_hom_id,
    rightAdjointMate_id, Category.comp_id]

theorem upIso_eqToIso (hq : q - q⁻¹ ≠ 0) {n a b : ℕ} (ha1 : 0 < a) (ha2 : a < n)
    (hb1 : 0 < b) (hb2 : b < n) (hab : a = b)
    (h : FreeSpider.up K n a ha1 ha2 = FreeSpider.up K n b hb1 hb2) :
    (upIso hq ha1 ha2).inv ≫ ((gammaFree hq n).map (eqToIso h).hom).hom ≫ (upIso hq hb1 hb2).hom =
      (eqToIso (congrArg (fundObj hq n) hab)).hom := by
  subst hab
  simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp, Iso.inv_hom_id]

end UpDownIso

section TagMigration

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-! ### 3. Tag migration relations (2.7)–(2.8) and their mirror reflections -/

/-- Evaluating `BialgebraModule.dualEquiv` on the zero dual element yields `0`. -/
theorem dualEquiv_zero_apply {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (v : fundObj hq n k) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
      (0 : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k)) v = 0 := by
  simp

private lemma rightUnitor_tmul_fundDualVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (W U : SubsetCard n k) (t : 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) (hne : W ≠ U) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
      ((ρ_ (fundObj hq n k)ᘁ).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) W) t)) (fundVec U) = 0 := by
  rw [← (BialgebraModule.trivialEquiv K (UqSl K q n)).symm_apply_apply t]
  erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, dualEquiv_smul_left, dualEquiv_fundDualVec_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_zero]

private lemma leftUnitor_tmul_fundDualVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (W U : SubsetCard n k) (t : 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) (hne : W ≠ U) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
      ((λ_ (fundObj hq n k)ᘁ).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) t (fundDualVec (hq := hq) W))) (fundVec U) = 0 := by
  rw [← (BialgebraModule.trivialEquiv K (UqSl K q n)).symm_apply_apply t]
  erw [FiniteHopfModuleCat.leftUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, dualEquiv_smul_left, dualEquiv_fundDualVec_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_zero]

/-- Helper: `qExtMul k l ≫ ((-1)^((k+l)*(n-(k+l))) • qExtDual (k+l))` equals the RHS of Eq. (2.7)
directly on `fundObj`. -/
private theorem tagMig1_rep (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    qExtMul hq n k l ≫ (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le) =
      (fundObj hq n k ◁ (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega))) ≫
      pivLeftAdjFHM hq n (fundObj hq n (n - (k + l)))
        (fundObj hq n k ⊗ (fundObj hq n (n - l))ᘁ)
        ((α_ _ _ _).inv ≫
          ((qExtMul hq n (n - (k + l)) k ≫
            (eqToIso (congrArg (fundObj hq n) (show n - (k + l) + k = n - l by omega))).hom) ▷ _) ≫
          pivEvalFHM hq n (fundObj hq n (n - l))) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply fundObj_tensor_ext; intro S T
  apply fundObj_to_dual_eq; intro U
  unfold pivLeftAdjFHM
  simp only [hom_hom_comp_apply]
  -- Evaluate LHS
  rw [qExtMul_fundVec]
  -- Evaluate RHS
  erw [FiniteHopfModuleCat.whiskerLeft_tmul]
  have hsm : (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)).hom.hom (fundVec T) =
      ((-1 : K) ^ (l * (n - l))) • (qExtDual hq n l (by omega)).hom.hom (fundVec T) := rfl
  rw [hsm]
  erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
    hom_hom_tensor_smul, hom_hom_tensor_smul, dualEquiv_smul_left,
    FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.whiskerRight_tmul]
  have hcoev :
      (pivCoevFHM hq n (fundObj hq n (n - (k + l)))).hom.hom
        ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1) =
      ∑ W : SubsetCard n (n - (k + l)),
        q ^ (((n - (k + l) : ℕ) : ℤ) * ((n : ℤ) - (n - (k + l) : ℕ)) -
            2 * (invCount W.val (univ \ W.val) : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) W) (fundVec W) :=
    pivotalCoeval_fundObj_apply (hq := hq) n (n - (k + l))
  rw [hcoev, BialgebraModule.sum_tmul, map_sum, map_sum, map_sum]
  erw [dualEquiv_smul_left, dualEquiv_sum_left]
  rw [sum_eq_single_of_mem U (mem_univ U)]
  · erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
      hom_hom_tensor_smul, dualEquiv_smul_left, FiniteHopfModuleCat.associator_hom_tmul,
      FiniteHopfModuleCat.whiskerLeft_tmul]
    simp only [hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
    rw [hom_hom_comp_apply, qExtMul_fundVec]
    have hcast : ∀ (a : ℕ) (ha : a = n - l) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    by_cases hST : Disjoint S.val T.val <;> by_cases hUS : Disjoint U.val S.val
    · simp only [hST, hUS, ↓reduceDIte]
      rw [hom_hom_smul, hcast (n - (k + l) + k) (by omega)]
      erw [← BialgebraModule.smul_tmul']
      rw [hom_hom_tensor_smul]
      erw [pivotalEval_fundObj_tmul]
      rw [fundObj_pivotal_smul, LinearMap.map_smul, smul_eq_mul, qExtDual_fundVec]
      by_cases hT_US : Disjoint T.val (U.val ∪ S.val)
      · have hSTU : Disjoint (S.val ∪ T.val) U.val :=
          disjoint_union_left.mpr ⟨hUS.symm, (disjoint_union_right.mp hT_US).left⟩
        simp only [hT_US, ↓reduceIte]
        have hLHS_eq :
            (-1 : K) ^ ((k + l) * (n - (k + l))) *
              ((BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - (k + l))))
                ((qExtDual hq n (k + l) hkl.le).hom.hom
                  (((-q) ^ invCount S.val T.val) • fundVec (hq := hq) ⟨S.val ∪ T.val, by
                    rw [card_union_of_disjoint hST, S.property, T.property]⟩))) (fundVec U) =
            ((-1 : K) ^ ((k + l) * (n - (k + l))) * (-q) ^ invCount S.val T.val) *
              ((-q) ^ invCount (S.val ∪ T.val) U.val) := by
          rw [hom_hom_smul, dualEquiv_smul_left, qExtDual_fundVec,
            ite_eq_left_iff.mpr (fun h ↦ absurd hSTU h)]; ring
        erw [hLHS_eq]
        have htriv : (BialgebraModule.trivialEquiv K (UqSl K q n)).symm
            (q ^ (2 * (invCount (U.val ∪ S.val) (univ \ (U.val ∪ S.val)) : ℤ) -
                ((n - l : ℕ) : ℤ) * ((n : ℤ) - (n - l : ℕ))) *
              (-q) ^ invCount T.val (U.val ∪ S.val)) =
            (q ^ (2 * (invCount (U.val ∪ S.val) (univ \ (U.val ∪ S.val)) : ℤ) -
                ((n - l : ℕ) : ℤ) * ((n : ℤ) - (n - l : ℕ))) *
              (-q) ^ invCount T.val (U.val ∪ S.val)) •
            (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [htriv]
        erw [BialgebraModule.tmul_smul, BialgebraModule.tmul_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, dualEquiv_smul_left, dualEquiv_smul_left,
          FiniteHopfModuleCat.rightUnitor_hom_tmul]
        rw [LinearEquiv.apply_symm_apply, one_smul, dualEquiv_fundDualVec_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        -- Compare the scalars using the partition `S ⊔ T ⊔ U = univ`
        have hTU : Disjoint T.val U.val := (disjoint_union_right.mp hT_US).left
        have huniv_U : univ \ U.val = S.val ∪ T.val := by
          apply eq_of_subset_of_card_le
          · intro x hx
            by_contra hnot
            have h1 : (S.val ∪ T.val ∪ U.val).card = n := by
              rw [card_union_of_disjoint hSTU, card_union_of_disjoint hST, S.property, T.property,
                U.property]; omega
            have h2 : S.val ∪ T.val ∪ U.val = univ :=
              eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, h1])
            have hx2 : x ∈ S.val ∪ T.val ∪ U.val := by rw [h2]; exact mem_univ x
            rcases mem_union.mp hx2 with h | h
            · exact hnot h
            · exact (mem_sdiff.mp hx).right h
          · rw [card_union_of_disjoint hST, card_sdiff_of_subset (subset_univ _), card_univ,
              Fintype.card_fin, S.property, T.property, U.property]; omega
        have huniv_US : univ \ (U.val ∪ S.val) = T.val := by
          apply eq_of_subset_of_card_le
          · intro x hx
            by_contra hnot
            have h1 : (S.val ∪ T.val ∪ U.val).card = n := by
              rw [card_union_of_disjoint hSTU, card_union_of_disjoint hST, S.property, T.property,
                U.property]; omega
            have h2 : S.val ∪ T.val ∪ U.val = univ :=
              eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, h1])
            have hx2 : x ∈ S.val ∪ T.val ∪ U.val := by rw [h2]; exact mem_univ x
            simp only [mem_union, mem_sdiff] at hx hx2
            tauto
          · rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hUS, card_univ,
              Fintype.card_fin, S.property, T.property, U.property]; omega
        rw [huniv_U, huniv_US, invCount_union_left hST, invCount_union_right hST,
          invCount_union_left hUS, invCount_union_right hUS]
        have hswUS : invCount U.val S.val + invCount S.val U.val = (n - (k + l)) * k := by
          have h := invCount_add_swap hUS; rw [U.property, S.property] at h; exact h
        have hswTS : invCount T.val S.val + invCount S.val T.val = l * k := by
          have h := invCount_add_swap hST.symm; rw [T.property, S.property] at h; exact h
        rw [show (-q : K) = (-1 : K) * q by ring, mul_pow, mul_pow, mul_pow, mul_pow]
        have hneg_eq :
            (-1 : K) ^ invCount S.val T.val * (-1 : K) ^ ((k + l) * (n - (k + l))) *
              (-1 : K) ^ (invCount S.val U.val + invCount T.val U.val) =
            (-1 : K) ^ (l * (n - l)) * (-1 : K) ^ invCount U.val S.val *
              (-1 : K) ^ (invCount T.val U.val + invCount T.val S.val) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          have hpar : (invCount S.val T.val + (k + l) * (n - (k + l)) +
                (invCount S.val U.val + invCount T.val U.val)) % 2 =
              (l * (n - l) + invCount U.val S.val +
                (invCount T.val U.val + invCount T.val S.val)) % 2 := by
            have h1 : (k + l) * (n - (k + l)) + l * (n - l) + (n - (k + l)) * k + l * k =
                2 * (k * (n - (k + l)) + l * (n - l)) := by
              zify [show k + l ≤ n by omega, show l ≤ n by omega]; ring
            omega
          rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
        have hq_eq :
            q ^ invCount S.val T.val * q ^ (invCount S.val U.val + invCount T.val U.val) =
            q ^ (((n - (k + l) : ℕ) : ℤ) * ((n : ℤ) - (n - (k + l) : ℕ)) -
                2 * ((invCount U.val S.val + invCount U.val T.val : ℕ) : ℤ)) *
              q ^ invCount U.val S.val *
              q ^ (2 * ((invCount U.val T.val + invCount S.val T.val : ℕ) : ℤ) -
                ((n - l : ℕ) : ℤ) * ((n : ℤ) - (n - l : ℕ))) *
              q ^ (invCount T.val U.val + invCount T.val S.val) := by
          simp only [← zpow_natCast]
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have hswUSZ : (invCount U.val S.val : ℤ) + invCount S.val U.val =
              ((n - (k + l) : ℕ) : ℤ) * k := by exact_mod_cast hswUS
          have hswTSZ : (invCount T.val S.val : ℤ) + invCount S.val T.val = (l : ℤ) * k := by
            exact_mod_cast hswTS
          have h1 : ((n - (k + l) : ℕ) : ℤ) = (n : ℤ) - k - l := by omega
          have h2 : ((n - l : ℕ) : ℤ) = (n : ℤ) - l := by omega
          push_cast; rw [h1] at hswUSZ ⊢; rw [h2]; linarith
        calc (-1 : K) ^ ((k + l) * (n - (k + l))) *
              ((-1 : K) ^ invCount S.val T.val * q ^ invCount S.val T.val) *
              ((-1 : K) ^ (invCount S.val U.val + invCount T.val U.val) *
                q ^ (invCount S.val U.val + invCount T.val U.val))
            = ((-1 : K) ^ invCount S.val T.val * (-1 : K) ^ ((k + l) * (n - (k + l))) *
                (-1 : K) ^ (invCount S.val U.val + invCount T.val U.val)) *
              (q ^ invCount S.val T.val *
                q ^ (invCount S.val U.val + invCount T.val U.val)) := by ring
          _ = ((-1 : K) ^ (l * (n - l)) * (-1 : K) ^ invCount U.val S.val *
                (-1 : K) ^ (invCount T.val U.val + invCount T.val S.val)) *
              (q ^ (((n - (k + l) : ℕ) : ℤ) * ((n : ℤ) - (n - (k + l) : ℕ)) -
                  2 * ((invCount U.val S.val + invCount U.val T.val : ℕ) : ℤ)) *
                q ^ invCount U.val S.val *
                q ^ (2 * ((invCount U.val T.val + invCount S.val T.val : ℕ) : ℤ) -
                  ((n - l : ℕ) : ℤ) * ((n : ℤ) - (n - l : ℕ))) *
                q ^ (invCount T.val U.val + invCount T.val S.val)) := by rw [hneg_eq, hq_eq]
          _ = _ := by ring
      · have hnot : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦
          hT_US (disjoint_union_right.mpr ⟨(disjoint_union_left.mp h).right, hST.symm⟩)
        simp only [hT_US, ↓reduceIte, mul_zero, map_zero, BialgebraModule.tmul_zero,
          smul_zero]
        have hLHS_zero :
            ((BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - (k + l))))
              ((qExtDual hq n (k + l) hkl.le).hom.hom
                (((-q) ^ invCount S.val T.val) • fundVec (hq := hq) ⟨S.val ∪ T.val, by
                  rw [card_union_of_disjoint hST, S.property, T.property]⟩))) (fundVec U) = 0 := by
          rw [hom_hom_smul, dualEquiv_smul_left, qExtDual_fundVec,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
        erw [hLHS_zero, dualEquiv_zero_apply]; ring
    · have hnot : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦
        hUS (disjoint_union_left.mp h).left.symm
      simp only [hST, hUS, ↓reduceDIte, map_zero, BialgebraModule.zero_tmul,
        BialgebraModule.tmul_zero]
      have hLHS_zero :
          ((BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - (k + l))))
            ((qExtDual hq n (k + l) hkl.le).hom.hom
              (((-q) ^ invCount S.val T.val) • fundVec (hq := hq) ⟨S.val ∪ T.val, by
                rw [card_union_of_disjoint hST, S.property, T.property]⟩))) (fundVec U) = 0 := by
        rw [hom_hom_smul, dualEquiv_smul_left, qExtDual_fundVec,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      erw [hLHS_zero, dualEquiv_zero_apply]; ring
    · have hnot : ¬ Disjoint T.val (U.val ∪ S.val) := fun h ↦
        hST (disjoint_union_right.mp h).right.symm
      simp only [hST, hUS, ↓reduceDIte, map_zero]
      rw [hom_hom_smul, hcast (n - (k + l) + k) (by omega)]
      erw [← BialgebraModule.smul_tmul']
      rw [hom_hom_tensor_smul]
      erw [pivotalEval_fundObj_tmul]
      rw [fundObj_pivotal_smul, LinearMap.map_smul, smul_eq_mul, qExtDual_fundVec,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero, map_zero,
        smul_zero, BialgebraModule.tmul_zero, map_zero]
      erw [dualEquiv_zero_apply]; ring
    · simp only [hST, hUS, ↓reduceDIte, map_zero, BialgebraModule.zero_tmul,
        BialgebraModule.tmul_zero]
      erw [dualEquiv_zero_apply]; ring
  · intro W _ hne
    erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
      hom_hom_tensor_smul, dualEquiv_smul_left, FiniteHopfModuleCat.associator_hom_tmul,
      FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [rightUnitor_tmul_fundDualVec W U _ hne, mul_zero]

/-- **Relation (2.7) (`eq:tag-migration`)** holds under `gammaFree`. -/
theorem gammaFree_tag_migration1 (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (gammaFree hq n).map (FreeSpider.tagMig1LHS K n k l hk hl hkl -
      FreeSpider.tagMig1RHS K n k l hk hl hkl) = 0 := by
  let F := gammaFree hq n
  let Uk := FreeSpider.up K n k hk (by omega)
  let Ul := FreeSpider.up K n l hl (by omega)
  let Unkl := FreeSpider.up K n (n - (k + l)) (by omega) (by omega)
  let Unl := FreeSpider.up K n (n - l) (by omega) (by omega)
  let Dnkl := FreeSpider.down K n (n - (k + l)) (by omega) (by omega)
  let Dnl := FreeSpider.down K n (n - l) (by omega) (by omega)
  let eUk := upIso hq (n := n) hk (by omega)
  let eUl := upIso hq (n := n) hl (by omega)
  let eUkl := upIso hq (n := n) (k := k + l) (by omega) hkl
  let eUnkl := upIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eUnl := upIso hq (n := n) (k := n - l) (by omega) (by omega)
  let eDnkl := downIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eDnl := downIso hq (n := n) (k := n - l) (by omega) (by omega)
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi ((eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom)).mp
  apply (cancel_mono eDnkl.hom).mp
  simp only [Category.assoc]
  -- Evaluate LHS
  have hLHS : (eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom ≫
      (F.map (FreeSpider.tagMig1LHS K n k l hk hl hkl)).hom ≫ eDnkl.hom =
      qExtMul hq n k l ≫
        (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le) := by
    unfold FreeSpider.tagMig1LHS
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hm := upIso_comp_merge hq hk hl hkl
    have ht := upIso_comp_tagUpR hq (n := n) (k := k + l) (by omega) hkl
    rw [← Iso.hom_inv_id_assoc eUkl ((F.map (FreeSpider.tagUpR (k + l) (by omega) hkl)).hom ≫ _),
      ← Category.assoc ((F.map (FreeSpider.merge k l hk hl hkl)).hom) eUkl.hom,
      ← Category.assoc (μ F Uk Ul).hom, ← Category.assoc (eUk.inv ⊗ₘ eUl.inv), hm, ht]
  -- Evaluate RHS via `pivotalFunctor_map_pivLeftAdj` and `pivLeftAdjFHM_congr`
  have heqU : FreeSpider.up K n (n - (k + l) + k) (by omega) (by omega) = Unl := by
    have h1 : n - (k + l) + k = n - l := by omega
    simp [Unl, FreeSpider.up, FreeSpider.ofList, Strand.up, h1]
  let gSp : Unkl ⊗ (Uk ⊗ Dnl) ⟶ 𝟙_ (FreeSpider K n) :=
    (α_ _ _ _).inv ≫
    ((FreeSpider.merge (n - (k + l)) k (by omega) hk (by omega) ≫ (eqToIso heqU).hom) ▷ Dnl) ≫
    (Unl ◁ (eqToIso (FreeSpider.up_rightDual (n - l) (by omega) (by omega)).symm).hom) ≫
    @ExactPairing.evaluation _ _ _ Unlᘁ Unl (pivotalExactPairing _)
  have hRHS_sp : FreeSpider.tagMig1RHS K n k l hk hl hkl =
      (Uk ◁ FreeSpider.tagUpR l hl (by omega)) ≫
      pivLeftAdj Unkl (Uk ⊗ Dnl) gSp ≫
      (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega))).hom := by
    simp only [FreeSpider.tagMig1RHS, pivLeftAdj, gSp, Category.assoc]; rfl
  have hRep : μ F Uk Ul ≫ F.map (FreeSpider.tagMig1RHS K n k l hk hl hkl) ≫
      F.map (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom ≫
      (F.mapRightDualIso Unkl).hom =
      (F.obj Uk ◁ F.map (FreeSpider.tagUpR l hl (by omega))) ≫
      μ F Uk Dnl ≫
      pivLeftAdj (F.obj Unkl) (F.obj (Uk ⊗ Dnl)) (μ F Unkl (Uk ⊗ Dnl) ≫ F.map gSp ≫ η F) := by
    rw [hRHS_sp]
    simp only [F.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
    have hcan : (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
        (by omega) (by omega))).hom ≫
        (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
          (by omega) (by omega)).symm).hom = 𝟙 _ := by
      rw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
    rw [← F.map_comp_assoc (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
        (by omega) (by omega))).hom, hcan, F.map_id, Category.id_comp,
      pivotalFunctor_map_pivLeftAdj]
  have hRep_hom := congrArg (fun f ↦ f.hom) hRep
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
  have hgSp_eval :
      (eUnkl.inv ⊗ₘ (((eUk.inv ⊗ₘ eDnl.inv) ≫ (μ F Uk Dnl).hom))) ≫
      (μ F Unkl (Uk ⊗ Dnl)).hom ≫ (F.map gSp).hom ≫ (η F).hom =
      (α_ _ _ _).inv ≫
      ((qExtMul hq n (n - (k + l)) k ≫
        (eqToIso (congrArg (fundObj hq n) (show n - (k + l) + k = n - l by omega))).hom) ▷ _) ≫
      pivEvalFHM hq n (fundObj hq n (n - l)) := by
    have hgRep :
        ((F.obj Unkl ◁ μ F Uk Dnl) ≫ μ F Unkl (Uk ⊗ Dnl) ≫ F.map gSp ≫ η F) =
        (α_ (F.obj Unkl) (F.obj Uk) (F.obj Dnl)).inv ≫
        ((μ F Unkl Uk ≫ F.map (FreeSpider.merge (n - (k + l)) k (by omega) hk (by omega)) ≫
          F.map (eqToIso heqU).hom) ▷ F.obj Dnl) ≫
        (F.obj Unl ◁ (F.map (eqToIso (FreeSpider.up_rightDual (n - l)
          (by omega) (by omega)).symm).hom ≫ (F.mapRightDualIso Unl).hom)) ≫
        @ExactPairing.evaluation _ _ _ (F.obj Unl)ᘁ (F.obj Unl) (pivotalExactPairing _) := by
      dsimp only [gSp]
      simp only [F.map_comp, Category.assoc]
      have ha : (F.obj Unkl ◁ μ F Uk Dnl) ≫ μ F Unkl (Uk ⊗ Dnl) ≫ F.map (α_ Unkl Uk Dnl).inv =
          (α_ (F.obj Unkl) (F.obj Uk) (F.obj Dnl)).inv ≫
          (μ F Unkl Uk ▷ F.obj Dnl) ≫ μ F (Unkl ⊗ Uk) Dnl := by
        have h := congrArg ((α_ (F.obj Unkl) (F.obj Uk) (F.obj Dnl)).inv ≫ · ≫
          F.map (α_ Unkl Uk Dnl).inv) (Functor.LaxMonoidal.associativity F Unkl Uk Dnl).symm
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id,
          F.map_id, Category.comp_id] at h
        exact h
      rw [reassoc_of% ha, ← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← Functor.LaxMonoidal.μ_natural_right_assoc, pivotalFunctor_map_pivotalEval]
      simp only [F.map_comp, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
    have hgRep_hom := congrArg (fun f ↦ f.hom) hgRep
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hgRep_hom
    have hpush :
        (eUnkl.inv ⊗ₘ ((eUk.inv ⊗ₘ eDnl.inv) ≫ (μ F Uk Dnl).hom)) ≫
        (μ F Unkl (Uk ⊗ Dnl)).hom ≫ (F.map gSp).hom ≫ (η F).hom =
        (eUnkl.inv ⊗ₘ (eUk.inv ⊗ₘ eDnl.inv)) ≫
        ((F.obj Unkl ◁ μ F Uk Dnl).hom ≫ (μ F Unkl (Uk ⊗ Dnl)).hom ≫
          (F.map gSp).hom ≫ (η F).hom) := by
      have hw : (F.obj Unkl ◁ μ F Uk Dnl).hom = 𝟙 (F.obj Unkl).obj ⊗ₘ (μ F Uk Dnl).hom := by
        rw [MonoidalCategory.id_tensorHom]; rfl
      rw [hw, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hassoc : (α_ (F.obj Unkl) (F.obj Uk) (F.obj Dnl)).inv.hom =
        (α_ (F.obj Unkl).obj (F.obj Uk).obj (F.obj Dnl).obj).inv := rfl
    rw [hpush, hgRep_hom, hassoc, associator_inv_naturality_assoc, pivEval_repSLn_hom]
    congr 1
    have hcomp_m :
        (eUnkl.inv ⊗ₘ eUk.inv) ≫ (μ F Unkl Uk).hom ≫
        (F.map (FreeSpider.merge (n - (k + l)) k (by omega) hk (by omega))).hom ≫
        (F.map (eqToIso heqU).hom).hom =
        qExtMul hq n (n - (k + l)) k ≫
        (eqToIso (congrArg (fundObj hq n) (show n - (k + l) + k = n - l by omega))).hom ≫
        eUnl.inv := by
      apply (cancel_mono eUnl.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      let eUsum := upIso hq (n := n) (k := n - (k + l) + k) (by omega) (by omega)
      rw [← Iso.hom_inv_id_assoc eUsum ((F.map (eqToIso heqU).hom).hom ≫ eUnl.hom),
        ← Category.assoc ((F.map (FreeSpider.merge (n - (k + l)) k (by omega) hk (by omega))).hom),
        ← Category.assoc (μ F Unkl Uk).hom, ← Category.assoc (eUnkl.inv ⊗ₘ eUk.inv),
        upIso_comp_merge, upIso_eqToIso (hab := by omega)]
    have hcomp_d :
        eDnl.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
          (by omega) (by omega)).symm).hom).hom ≫
        ((F.mapRightDualIso Unl).hom).hom = (eUnl.hom)ᘁ := by
      calc eDnl.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
              (by omega) (by omega)).symm).hom).hom ≫
            ((F.mapRightDualIso Unl).hom).hom
          = eDnl.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
                (by omega) (by omega)).symm).hom).hom ≫
              ((F.mapRightDualIso Unl).hom).hom ≫ (eUnl.inv)ᘁ) ≫ (eUnl.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDnl.inv ≫ eDnl.hom ≫ (eUnl.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUnl.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hev_iso :
        (eUnl.inv ▷ (fundObj hq n (n - l))ᘁ) ≫ ((F.obj Unl).obj ◁ (eUnl.hom)ᘁ) ≫
        pivEvalFHM hq n (F.obj Unl).obj = pivEvalFHM hq n (fundObj hq n (n - l)) := by
      rw [pivEvalFHM_dinatural hq n eUnl.hom, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    calc ((eUnkl.inv ⊗ₘ eUk.inv) ⊗ₘ eDnl.inv) ≫
          (((μ F Unkl Uk).hom ≫
            (F.map (FreeSpider.merge (n - (k + l)) k (by omega) hk (by omega))).hom ≫
            (F.map (eqToIso heqU).hom).hom) ▷ (F.obj Dnl).obj) ≫
          ((F.obj Unl).obj ◁ ((F.map (eqToIso _).hom).hom ≫ ((F.mapRightDualIso Unl).hom).hom)) ≫
          pivEvalFHM hq n (F.obj Unl).obj
        = ((qExtMul hq n (n - (k + l)) k ≫
            (eqToIso (congrArg (fundObj hq n) (show n - (k + l) + k = n - l by omega))).hom ≫
            eUnl.inv) ▷ (fundObj hq n (n - l))ᘁ) ≫
          ((F.obj Unl).obj ◁ (eUnl.hom)ᘁ) ≫ pivEvalFHM hq n (F.obj Unl).obj := by
            rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whisker_exchange_assoc,
              ← MonoidalCategory.comp_whiskerRight_assoc, hcomp_m, whisker_exchange_assoc,
              ← MonoidalCategory.whiskerLeft_comp_assoc, hcomp_d]
      _ = _ := by
            simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, hev_iso]
  -- Combine `hRep_hom`, `downIso_eq_mapRightDualIso`, `pivLeftAdjFHM_congr`, `hgSp_eval`
  have hRHS : (eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom ≫
      (F.map (FreeSpider.tagMig1RHS K n k l hk hl hkl)).hom ≫ eDnkl.hom =
      (fundObj hq n k ◁ (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega))) ≫
      pivLeftAdjFHM hq n (fundObj hq n (n - (k + l))) (fundObj hq n k ⊗ (fundObj hq n (n - l))ᘁ)
        ((α_ _ _ _).inv ≫
          ((qExtMul hq n (n - (k + l)) k ≫
            (eqToIso (congrArg (fundObj hq n) (show n - (k + l) + k = n - l by omega))).hom) ▷ _) ≫
          pivEvalFHM hq n (fundObj hq n (n - l))) := by
    have hstep := congrArg (fun f ↦ (eUk.inv ⊗ₘ eUl.inv) ≫ f ≫ (eUnkl.inv)ᘁ) hRep_hom
    simp only [Category.assoc] at hstep
    rw [downIso_eq_mapRightDualIso] at hstep
    rw [hstep, pivLeftAdj_repSLn_hom]
    let eZ : (F.obj (Uk ⊗ Dnl)).obj ≅ fundObj hq n k ⊗ (fundObj hq n (n - l))ᘁ :=
      (asIso (μ F Uk Dnl).hom).symm ≪≫ (eUk ⊗ᵢ eDnl)
    have hpla := pivLeftAdjFHM_congr hq n eUnkl eZ
      ((μ F Unkl (Uk ⊗ Dnl)).hom ≫ (F.map gSp).hom ≫ (η F).hom)
    have heZ_hom : (μ F Uk Dnl).hom ≫ eZ.hom = eUk.hom ⊗ₘ eDnl.hom := by
      dsimp only [eZ]
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, MonoidalCategory.tensorIso_hom,
        IsIso.hom_inv_id_assoc]
    have heZ_inv : eZ.inv = (eUk.inv ⊗ₘ eDnl.inv) ≫ (μ F Uk Dnl).hom := by
      dsimp only [eZ]
      simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, MonoidalCategory.tensorIso_inv]
    have hpla' := congrArg ((μ F Uk Dnl).hom ≫ eZ.hom ≫ ·) hpla
    simp only [Iso.hom_inv_id_assoc] at hpla'
    rw [reassoc_of% heZ_hom, heZ_inv] at hpla'
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [hpla', hgSp_eval]
    have htag : (eUk.inv ⊗ₘ eUl.inv) ≫
        (F.obj Uk ◁ F.map (FreeSpider.tagUpR l hl (by omega))).hom ≫
        (eUk.hom ⊗ₘ eDnl.hom) =
        fundObj hq n k ◁ (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)) := by
      rw [show (F.obj Uk ◁ F.map (FreeSpider.tagUpR l hl (by omega))).hom =
          𝟙 (F.obj Uk).obj ⊗ₘ (F.map (FreeSpider.tagUpR l hl (by omega))).hom by
            rw [MonoidalCategory.id_tensorHom]; rfl]
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Iso.inv_hom_id, upIso_comp_tagUpR, MonoidalCategory.id_tensorHom]
    rw [reassoc_of% htag]
  rw [hLHS, hRHS, tagMig1_rep hq hk hl hkl]

/-- Helper: mirror of Eq. (2.7) directly on `fundObj`. -/
private theorem tagMig1Mirror_rep (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (_hk : 0 < k) (_hl : 0 < l) (hkl : k + l < n) :
    qExtMul hq n k l ≫ qExtDual hq n (k + l) hkl.le =
      (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
      rightAdj ((fundObj hq n (n - k))ᘁ ⊗ fundObj hq n l) (fundObj hq n (n - (k + l)))
        ((α_ _ _ _).hom ≫
          ((fundObj hq n (n - k))ᘁ ◁
            (qExtMul hq n l (n - (k + l)) ≫
              (eqToIso (congrArg (fundObj hq n)
                (show l + (n - (k + l)) = n - k by omega))).hom)) ≫
          ε_ (fundObj hq n (n - k)) (fundObj hq n (n - k))ᘁ) := by
  apply fundObj_tensor_ext; intro S T
  apply fundObj_to_dual_eq; intro U
  unfold rightAdj
  simp only [hom_hom_comp_apply]
  rw [qExtMul_fundVec]
  erw [FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.rightUnitor_inv_apply,
    FiniteHopfModuleCat.whiskerLeft_tmul]
  rw [coeval_fundObj_apply, BialgebraModule.tmul_sum, map_sum, map_sum, map_sum]
  erw [dualEquiv_sum_left]
  rw [sum_eq_single_of_mem U (mem_univ U)]
  · erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
    simp only [hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [hom_hom_comp_apply, qExtMul_fundVec]
    have hcast : ∀ (a : ℕ) (ha : a = n - k) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    by_cases hST : Disjoint S.val T.val <;> by_cases hTU : Disjoint T.val U.val
    · simp only [hST, hTU, ↓reduceDIte]
      rw [hom_hom_smul, hom_hom_smul, hcast (l + (n - (k + l))) (by omega)]
      erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, FiniteHopfModuleCat.evaluation_tmul]
      rw [qExtDual_fundVec]
      by_cases hS_TU : Disjoint S.val (T.val ∪ U.val)
      · have hSTU : Disjoint (S.val ∪ T.val) U.val :=
          disjoint_union_left.mpr ⟨(disjoint_union_right.mp hS_TU).right, hTU⟩
        simp only [hS_TU, ↓reduceIte]
        rw [dualEquiv_smul_left, qExtDual_fundVec,
          ite_eq_left_iff.mpr (fun h ↦ absurd hSTU h)]
        have htriv : (BialgebraModule.trivialEquiv K (UqSl K q n)).symm
            ((-q) ^ invCount S.val (T.val ∪ U.val)) =
            ((-q) ^ invCount S.val (T.val ∪ U.val)) •
            (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        rw [htriv]
        erw [← BialgebraModule.smul_tmul', ← BialgebraModule.smul_tmul', hom_hom_tensor_smul,
          hom_hom_tensor_smul, dualEquiv_smul_left, dualEquiv_smul_left,
          FiniteHopfModuleCat.leftUnitor_hom_tmul]
        rw [LinearEquiv.apply_symm_apply, one_smul, dualEquiv_fundDualVec_apply]
        simp only [↓reduceIte, mul_one, ← pow_add, invCount_union_left hST,
          invCount_union_right hTU]
        congr 1; omega
      · have hnot : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦
          hS_TU (disjoint_union_right.mpr ⟨hST, (disjoint_union_left.mp h).left⟩)
        simp only [hS_TU, ↓reduceIte, map_zero, BialgebraModule.zero_tmul, smul_zero]
        rw [dualEquiv_smul_left, qExtDual_fundVec,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
        exact (dualEquiv_zero_apply (fundVec U)).symm
    · have hnot : ¬ Disjoint (S.val ∪ T.val) U.val := fun h ↦ hTU (disjoint_union_left.mp h).right
      simp only [hST, hTU, ↓reduceDIte, map_zero, BialgebraModule.tmul_zero,
        BialgebraModule.zero_tmul]
      rw [hom_hom_smul, dualEquiv_smul_left, qExtDual_fundVec,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
      exact (dualEquiv_zero_apply (fundVec U)).symm
    · have hnot : ¬ Disjoint S.val (T.val ∪ U.val) := fun h ↦ hST (disjoint_union_right.mp h).left
      simp only [hST, hTU, ↓reduceDIte, map_zero]
      rw [hom_hom_smul, hcast (l + (n - (k + l))) (by omega)]
      erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, FiniteHopfModuleCat.evaluation_tmul]
      rw [qExtDual_fundVec, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), map_zero, smul_zero,
        BialgebraModule.zero_tmul, map_zero]
    · simp only [hST, hTU, ↓reduceDIte, map_zero, BialgebraModule.tmul_zero,
        BialgebraModule.zero_tmul]
  · intro W _ hne
    erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
    exact leftUnitor_tmul_fundDualVec W U _ hne

/-- Mirror of **Relation (2.7) (`eq:tag-migration`)** holds under `gammaFree`. -/
theorem gammaFree_tag_migration1_mirror (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (gammaFree hq n).map (FreeSpider.tagMig1MirrorLHS K n k l hk hl hkl -
      FreeSpider.tagMig1MirrorRHS K n k l hk hl hkl) = 0 := by
  let F := gammaFree hq n
  let Uk := FreeSpider.up K n k hk (by omega)
  let Ul := FreeSpider.up K n l hl (by omega)
  let Unkl := FreeSpider.up K n (n - (k + l)) (by omega) (by omega)
  let Unk := FreeSpider.up K n (n - k) (by omega) (by omega)
  let Dnkl := FreeSpider.down K n (n - (k + l)) (by omega) (by omega)
  let Dnk := FreeSpider.down K n (n - k) (by omega) (by omega)
  let eUk := upIso hq (n := n) hk (by omega)
  let eUl := upIso hq (n := n) hl (by omega)
  let eUkl := upIso hq (n := n) (k := k + l) (by omega) hkl
  let eUnkl := upIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eUnk := upIso hq (n := n) (k := n - k) (by omega) (by omega)
  let eDnkl := downIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eDnk := downIso hq (n := n) (k := n - k) (by omega) (by omega)
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi ((eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom)).mp
  apply (cancel_mono eDnkl.hom).mp
  simp only [Category.assoc]
  have hLHS : (eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom ≫
      (F.map (FreeSpider.tagMig1MirrorLHS K n k l hk hl hkl)).hom ≫ eDnkl.hom =
      qExtMul hq n k l ≫ qExtDual hq n (k + l) hkl.le := by
    unfold FreeSpider.tagMig1MirrorLHS
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hm := upIso_comp_merge hq hk hl hkl
    have ht := upIso_comp_tagUpL hq (n := n) (k := k + l) (by omega) hkl
    rw [← Iso.hom_inv_id_assoc eUkl ((F.map (FreeSpider.tagUpL (k + l) (by omega) hkl)).hom ≫ _),
      ← Category.assoc ((F.map (FreeSpider.merge k l hk hl hkl)).hom) eUkl.hom,
      ← Category.assoc (μ F Uk Ul).hom, ← Category.assoc (eUk.inv ⊗ₘ eUl.inv), hm, ht]
  have heqU : FreeSpider.up K n (l + (n - (k + l))) (by omega) (by omega) = Unk := by
    have h1 : l + (n - (k + l)) = n - k := by omega
    simp [Unk, FreeSpider.up, FreeSpider.ofList, Strand.up, h1]
  let gSp : (Dnk ⊗ Ul) ⊗ Unkl ⟶ 𝟙_ (FreeSpider K n) :=
    (α_ _ _ _).hom ≫
    ((eqToIso (FreeSpider.up_rightDual (n - k) (by omega) (by omega)).symm).hom ▷ _) ≫
    ((Unkᘁ : FreeSpider K n) ◁
      (FreeSpider.merge l (n - (k + l)) hl (by omega) (by omega) ≫ (eqToIso heqU).hom)) ≫
    ε_ Unk Unkᘁ
  have hRHS_sp : FreeSpider.tagMig1MirrorRHS K n k l hk hl hkl =
      (FreeSpider.tagUpL k hk (by omega) ▷ Ul) ≫
      rightAdj (Dnk ⊗ Ul) Unkl gSp ≫
      (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega))).hom := by
    simp only [FreeSpider.tagMig1MirrorRHS, rightAdj, gSp, Category.assoc]; rfl
  have hRep : μ F Uk Ul ≫ F.map (FreeSpider.tagMig1MirrorRHS K n k l hk hl hkl) ≫
      F.map (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom ≫
      (F.mapRightDualIso Unkl).hom =
      (F.map (FreeSpider.tagUpL k hk (by omega)) ▷ F.obj Ul) ≫
      μ F Dnk Ul ≫
      rightAdj (F.obj (Dnk ⊗ Ul)) (F.obj Unkl) (μ F (Dnk ⊗ Ul) Unkl ≫ F.map gSp ≫ η F) := by
    rw [hRHS_sp]
    simp only [F.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
    have hcan : (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
        (by omega) (by omega))).hom ≫
        (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
          (by omega) (by omega)).symm).hom = 𝟙 _ := by
      rw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
    rw [← F.map_comp_assoc (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - (k + l))
        (by omega) (by omega))).hom, hcan, F.map_id, Category.id_comp, functor_map_rightAdj]
  have hRep_hom := congrArg (fun f ↦ f.hom) hRep
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
  have hgSp_eval :
      (((eDnk.inv ⊗ₘ eUl.inv) ≫ (μ F Dnk Ul).hom) ⊗ₘ eUnkl.inv) ≫
      (μ F (Dnk ⊗ Ul) Unkl).hom ≫ (F.map gSp).hom ≫ (η F).hom =
      (α_ _ _ _).hom ≫
      (((fundObj hq n (n - k))ᘁ : FiniteHopfModuleCat K (UqSl K q n)) ◁
        (qExtMul hq n l (n - (k + l)) ≫
          (eqToIso (congrArg (fundObj hq n)
            (show l + (n - (k + l)) = n - k by omega))).hom)) ≫
      ε_ (fundObj hq n (n - k)) (fundObj hq n (n - k))ᘁ := by
    have hgRep :
        ((μ F Dnk Ul ▷ F.obj Unkl) ≫ μ F (Dnk ⊗ Ul) Unkl ≫ F.map gSp ≫ η F) =
        (α_ (F.obj Dnk) (F.obj Ul) (F.obj Unkl)).hom ≫
        ((F.map (eqToIso (FreeSpider.up_rightDual (n - k) (by omega) (by omega)).symm).hom ≫
          (F.mapRightDualIso Unk).hom) ▷ (F.obj Ul ⊗ F.obj Unkl)) ≫
        ((F.obj Unk)ᘁ ◁
          (μ F Ul Unkl ≫ F.map (FreeSpider.merge l (n - (k + l)) hl (by omega) (by omega)) ≫
            F.map (eqToIso heqU).hom)) ≫
        ε_ (F.obj Unk) (F.obj Unk)ᘁ := by
      dsimp only [gSp]
      simp only [F.map_comp, Category.assoc]
      rw [Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← Functor.LaxMonoidal.μ_natural_right_assoc,
        ← Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Unk]
      simp only [F.map_comp, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, whisker_exchange_assoc]
    have hgRep_hom := congrArg (fun f ↦ f.hom) hgRep
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hgRep_hom
    have hpush :
        (((eDnk.inv ⊗ₘ eUl.inv) ≫ (μ F Dnk Ul).hom) ⊗ₘ eUnkl.inv) ≫
        (μ F (Dnk ⊗ Ul) Unkl).hom ≫ (F.map gSp).hom ≫ (η F).hom =
        ((eDnk.inv ⊗ₘ eUl.inv) ⊗ₘ eUnkl.inv) ≫
        ((μ F Dnk Ul ▷ F.obj Unkl).hom ≫ (μ F (Dnk ⊗ Ul) Unkl).hom ≫
          (F.map gSp).hom ≫ (η F).hom) := by
      have hw : (μ F Dnk Ul ▷ F.obj Unkl).hom = (μ F Dnk Ul).hom ⊗ₘ 𝟙 (F.obj Unkl).obj := by
        rw [MonoidalCategory.tensorHom_id]; rfl
      rw [hw, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hassoc : (α_ (F.obj Dnk) (F.obj Ul) (F.obj Unkl)).hom.hom =
        (α_ (F.obj Dnk).obj (F.obj Ul).obj (F.obj Unkl).obj).hom := rfl
    rw [hpush, hgRep_hom, hassoc, associator_naturality_assoc]
    congr 1
    have hcomp_m :
        (eUl.inv ⊗ₘ eUnkl.inv) ≫ (μ F Ul Unkl).hom ≫
        (F.map (FreeSpider.merge l (n - (k + l)) hl (by omega) (by omega))).hom ≫
        (F.map (eqToIso heqU).hom).hom =
        qExtMul hq n l (n - (k + l)) ≫
        (eqToIso (congrArg (fundObj hq n) (show l + (n - (k + l)) = n - k by omega))).hom ≫
        eUnk.inv := by
      apply (cancel_mono eUnk.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      let eUsum := upIso hq (n := n) (k := l + (n - (k + l))) (by omega) (by omega)
      rw [← Iso.hom_inv_id_assoc eUsum ((F.map (eqToIso heqU).hom).hom ≫ eUnk.hom),
        ← Category.assoc ((F.map (FreeSpider.merge l (n - (k + l)) hl (by omega) (by omega))).hom),
        ← Category.assoc (μ F Ul Unkl).hom, ← Category.assoc (eUl.inv ⊗ₘ eUnkl.inv),
        upIso_comp_merge, upIso_eqToIso (hab := by omega)]
    have hcomp_d :
        eDnk.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - k)
          (by omega) (by omega)).symm).hom).hom ≫
        ((F.mapRightDualIso Unk).hom).hom = (eUnk.hom)ᘁ := by
      calc eDnk.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - k)
              (by omega) (by omega)).symm).hom).hom ≫
            ((F.mapRightDualIso Unk).hom).hom
          = eDnk.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - k)
                (by omega) (by omega)).symm).hom).hom ≫
              ((F.mapRightDualIso Unk).hom).hom ≫ (eUnk.inv)ᘁ) ≫ (eUnk.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDnk.inv ≫ eDnk.hom ≫ (eUnk.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUnk.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hev_iso :
        ((eUnk.hom)ᘁ ▷ (F.obj Unk).obj) ≫ ε_ (F.obj Unk).obj (F.obj Unk).objᘁ =
        ((fundObj hq n (n - k))ᘁ ◁ eUnk.hom) ≫
        ε_ (fundObj hq n (n - k)) (fundObj hq n (n - k))ᘁ :=
      rightAdjointMate_comp_evaluation eUnk.hom
    have hev_rep : (ε_ (F.obj Unk) (F.obj Unk)ᘁ).hom = ε_ (F.obj Unk).obj (F.obj Unk).objᘁ := rfl
    rw [hev_rep]
    calc (eDnk.inv ⊗ₘ (eUl.inv ⊗ₘ eUnkl.inv)) ≫
          (((F.map (eqToIso _).hom).hom ≫ ((F.mapRightDualIso Unk).hom).hom) ▷
            ((F.obj Ul).obj ⊗ (F.obj Unkl).obj)) ≫
          ((F.obj Unk).objᘁ ◁ ((μ F Ul Unkl).hom ≫
            (F.map (FreeSpider.merge l (n - (k + l)) hl (by omega) (by omega))).hom ≫
            (F.map (eqToIso heqU).hom).hom)) ≫
          ε_ (F.obj Unk).obj (F.obj Unk).objᘁ
        = ((eUnk.hom)ᘁ ▷ (fundObj hq n l ⊗ fundObj hq n (n - (k + l)))) ≫
          ((F.obj Unk).objᘁ ◁
            (qExtMul hq n l (n - (k + l)) ≫
              (eqToIso (congrArg (fundObj hq n) (show l + (n - (k + l)) = n - k by omega))).hom ≫
              eUnk.inv)) ≫
          ε_ (F.obj Unk).obj (F.obj Unk).objᘁ := by
            rw [MonoidalCategory.tensorHom_def', Category.assoc,
              ← MonoidalCategory.comp_whiskerRight_assoc, whisker_exchange_assoc]
            -- Unfold `eDnk`/`eUl`/`eUnkl` whiskering and reassociate `≫` for `hcomp_d`/`hcomp_m`.
            change ((eDnk.inv ≫ (F.map (eqToIso _).hom).hom ≫
                (F.mapRightDualIso Unk).hom.hom) ▷ _) ≫
              ((F.obj Unk).objᘁ ◁ (eUl.inv ⊗ₘ eUnkl.inv)) ≫
              ((F.obj Unk).objᘁ ◁ _) ≫ _ = _
            rw [hcomp_d, ← MonoidalCategory.whiskerLeft_comp_assoc, hcomp_m]
      _ = _ := by
            rw [← whisker_exchange_assoc, hev_iso, ← MonoidalCategory.whiskerLeft_comp_assoc,
              Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hRHS : (eUk.inv ⊗ₘ eUl.inv) ≫ (μ F Uk Ul).hom ≫
      (F.map (FreeSpider.tagMig1MirrorRHS K n k l hk hl hkl)).hom ≫ eDnkl.hom =
      (qExtDual hq n k (by omega) ▷ fundObj hq n l) ≫
      rightAdj ((fundObj hq n (n - k))ᘁ ⊗ fundObj hq n l) (fundObj hq n (n - (k + l)))
        ((α_ _ _ _).hom ≫
          ((fundObj hq n (n - k))ᘁ ◁
            (qExtMul hq n l (n - (k + l)) ≫
              (eqToIso (congrArg (fundObj hq n)
                (show l + (n - (k + l)) = n - k by omega))).hom)) ≫
          ε_ (fundObj hq n (n - k)) (fundObj hq n (n - k))ᘁ) := by
    have hstep := congrArg (fun f ↦ (eUk.inv ⊗ₘ eUl.inv) ≫ f ≫ (eUnkl.inv)ᘁ) hRep_hom
    simp only [Category.assoc] at hstep
    rw [downIso_eq_mapRightDualIso] at hstep
    rw [hstep]
    have hobj_ra : ∀ (Z Y : RepSLn hq n) (g : Z ⊗ Y ⟶ 𝟙_ (RepSLn hq n)),
        (rightAdj Z Y g).hom = rightAdj Z.obj Y.obj g.hom := fun _ _ _ ↦ by
      unfold rightAdj; simp only [ObjectProperty.FullSubcategory.comp_hom]; rfl
    rw [hobj_ra]
    let eZ : (F.obj (Dnk ⊗ Ul)).obj ≅ (fundObj hq n (n - k))ᘁ ⊗ fundObj hq n l :=
      (asIso (μ F Dnk Ul).hom).symm ≪≫ (eDnk ⊗ᵢ eUl)
    have hra := rightAdj_congr eZ eUnkl
      ((μ F (Dnk ⊗ Ul) Unkl).hom ≫ (F.map gSp).hom ≫ (η F).hom)
    have heZ_hom : (μ F Dnk Ul).hom ≫ eZ.hom = eDnk.hom ⊗ₘ eUl.hom := by
      dsimp only [eZ]
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, MonoidalCategory.tensorIso_hom,
        IsIso.hom_inv_id_assoc]
    have heZ_inv : eZ.inv = (eDnk.inv ⊗ₘ eUl.inv) ≫ (μ F Dnk Ul).hom := by
      dsimp only [eZ]
      simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, MonoidalCategory.tensorIso_inv]
    have hra' := congrArg ((μ F Dnk Ul).hom ≫ eZ.hom ≫ ·) hra
    simp only [Iso.hom_inv_id_assoc] at hra'
    rw [reassoc_of% heZ_hom, heZ_inv] at hra'
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [hra', hgSp_eval]
    have htag : (eUk.inv ⊗ₘ eUl.inv) ≫
        (F.map (FreeSpider.tagUpL k hk (by omega)) ▷ F.obj Ul).hom ≫
        (eDnk.hom ⊗ₘ eUl.hom) =
        qExtDual hq n k (by omega) ▷ fundObj hq n l := by
      rw [show (F.map (FreeSpider.tagUpL k hk (by omega)) ▷ F.obj Ul).hom =
          (F.map (FreeSpider.tagUpL k hk (by omega))).hom ⊗ₘ 𝟙 (F.obj Ul).obj by
            rw [MonoidalCategory.tensorHom_id]; rfl]
      rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Iso.inv_hom_id, upIso_comp_tagUpL, MonoidalCategory.tensorHom_id]
    rw [reassoc_of% htag]
  rw [hLHS, hRHS, tagMig1Mirror_rep hq hk hl hkl]

end TagMigration

end Papers.arxiv_1210_6437

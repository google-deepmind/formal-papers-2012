/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaTagMig1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tag Migration Relations (2.8) under $\Gamma_n^{\mathrm{free}}$

Proves Relation (2.8) (`gammaFree_tag_migration2`) and its mirror reflection
(`gammaFree_tag_migration2_mirror`) under `gammaFree`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section TagMigration2

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- Naturality of `(rightDualTensorIso X₁ X₂).inv` in any `RightRigidCategory`. -/
private theorem rightDualTensorIso_inv_naturality {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso X₁ X₂).inv =
      (rightDualTensorIso Y₁ Y₂).inv ≫ (f ⊗ₘ g)ᘁ := by
  apply ExactPairing.rightHom_ext (X := X₁ ⊗ X₂)
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  unfold rightDualTensorIso
  rw [rightAdjointMate_comp_evaluation,
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation,
    ← whisker_exchange_assoc,
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
  simp only [ExactPairing.tensor_evaluation, monoidalComp, Category.id_comp]
  have hE : ∀ (A B : C),
      ((⊗𝟙 : (Bᘁ ⊗ Aᘁ) ⊗ (A ⊗ B) ≅ Bᘁ ⊗ ((Aᘁ ⊗ A) ⊗ B)).hom ≫
        ((Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B)) ≫
        (⊗𝟙 : Bᘁ ⊗ (𝟙_ C ⊗ B) ≅ Bᘁ ⊗ B).hom) =
      (α_ Bᘁ Aᘁ (A ⊗ B)).hom ≫ ((Bᘁ : C) ◁ (α_ Aᘁ A B).inv) ≫
        ((Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B)) ≫ ((Bᘁ : C) ◁ (λ_ B).hom) := fun _ _ ↦ by monoidal
  rw [reassoc_of% (hE X₁ X₂), reassoc_of% (hE Y₁ Y₂)]
  rw [← MonoidalCategory.tensorHom_id, associator_naturality_assoc,
    MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_id,
    ← whisker_exchange_assoc (gᘁ) (fᘁ ▷ (X₁ ⊗ X₂)),
    ← whisker_exchange_assoc (gᘁ) ((α_ X₁ᘁ X₁ X₂).inv),
    ← whisker_exchange_assoc (gᘁ) (ε_ X₁ X₁ᘁ ▷ X₂),
    ← whisker_exchange_assoc (gᘁ) ((λ_ X₂).hom),
    rightAdjointMate_comp_evaluation g]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C)]
  have h1 : (fᘁ ▷ (X₁ ⊗ X₂)) ≫ (α_ X₁ᘁ X₁ X₂).inv ≫ (ε_ X₁ X₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g =
      (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) ≫ (ε_ Y₁ Y₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom_id,
      associator_inv_naturality_assoc, MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc,
      rightAdjointMate_comp_evaluation f, MonoidalCategory.comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [h1]
  have hR1 : ((Y₂ᘁ ⊗ Y₁ᘁ) ◁ (f ⊗ₘ g)) ≫ (α_ Y₂ᘁ Y₁ᘁ (Y₁ ⊗ Y₂)).hom =
      (α_ Y₂ᘁ Y₁ᘁ (X₁ ⊗ X₂)).hom ≫ (Y₂ᘁ : C) ◁ ((Y₁ᘁ : C) ◁ (f ⊗ₘ g)) := by
    monoidal
  have hR2 : (Y₁ᘁ : C) ◁ (f ⊗ₘ g) ≫ (α_ Y₁ᘁ Y₁ Y₂).inv ≫ (ε_ Y₁ Y₁ᘁ ▷ Y₂) ≫ (λ_ Y₂).hom =
      (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) ≫ (ε_ Y₁ Y₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
    have ha : (Y₁ᘁ : C) ◁ (f ▷ X₂) ≫ (α_ Y₁ᘁ Y₁ X₂).inv =
        (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) := by monoidal
    have hb : (Y₁ᘁ : C) ◁ (Y₁ ◁ g) ≫ (α_ Y₁ᘁ Y₁ Y₂).inv =
        (α_ Y₁ᘁ Y₁ X₂).inv ≫ ((Y₁ᘁ ⊗ Y₁) ◁ g) := by monoidal
    rw [reassoc_of% hb, reassoc_of% ha, whisker_exchange_assoc (ε_ Y₁ Y₁ᘁ) g,
      leftUnitor_naturality]
  rw [reassoc_of% hR1, ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C)]
  simp only [Category.assoc]
  rw [hR2]

private theorem dualEquiv_rightDualTensorIso_inv_tmul {n : ℕ}
    (M N : FiniteHopfModuleCat K (UqSl K q n))
    (ψ : (Nᘁ : FiniteHopfModuleCat K (UqSl K q n)))
    (φ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (v₁ : M) (v₂ : N) :
    BialgebraModule.dualEquiv K (UqSl K q n)
      ((M ⊗ N : FiniteHopfModuleCat K (UqSl K q n)))
      ((rightDualTensorIso M N).inv.hom.hom (BialgebraModule.tmul K (UqSl K q n) ψ φ))
      (BialgebraModule.tmul K (UqSl K q n) v₁ v₂) =
    BialgebraModule.dualEquiv K (UqSl K q n) M φ v₁ *
      BialgebraModule.dualEquiv K (UqSl K q n) N ψ v₂ := by
  have he : (rightDualTensorIso M N).inv ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) (M ⊗ N)ᘁ =
      (α_ Nᘁ Mᘁ (M ⊗ N)).hom ≫ ((Nᘁ : FiniteHopfModuleCat K (UqSl K q n)) ◁ (α_ Mᘁ M N).inv) ≫
        ((Nᘁ : FiniteHopfModuleCat K (UqSl K q n)) ◁ (ε_ M Mᘁ ▷ N)) ≫
        ((Nᘁ : FiniteHopfModuleCat K (UqSl K q n)) ◁ (λ_ N).hom) ≫ ε_ N Nᘁ := by
    unfold rightDualTensorIso
    rw [ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
    change @ExactPairing.evaluation _ _ _ (M ⊗ N) (Nᘁ ⊗ Mᘁ) ExactPairing.tensor = _
    rw [ExactPairing.tensor_evaluation]
    simp only [monoidalComp, Category.id_comp]
    monoidal
  have hpt := congrArg (fun f ↦ BialgebraModule.trivialEquiv K (UqSl K q n)
    (f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
      (BialgebraModule.tmul K (UqSl K q n) ψ φ)
      (BialgebraModule.tmul K (UqSl K q n) v₁ v₂)))) he
  simp only [hom_hom_comp_apply] at hpt
  erw [FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
    FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul,
    FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerLeft_tmul,
    FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
    FiniteHopfModuleCat.whiskerLeft_tmul, FiniteHopfModuleCat.leftUnitor_hom_tmul,
    FiniteHopfModuleCat.evaluation_tmul] at hpt
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearMap.map_smul, smul_eq_mul] at hpt
  exact hpt

private lemma dualEquiv_zero_apply' {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (v : fundObj hq n k) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
      (0 : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k)) v = 0 := by
  simp

/-- Helper: **Relation (2.8)** directly on `fundObj`. -/
private theorem tagMig2_rep (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (((eqToIso (congrArg (fundObj hq n) (Nat.add_comm k l))).hom ≫
        qExtComul hq n l k) ▷ (fundObj hq n k)ᘁ) ≫
      (α_ _ _ _).hom ≫
      (fundObj hq n l ◁ pivEvalFHM hq n (fundObj hq n k)) ≫
      (ρ_ _).hom ≫ qExtDual hq n l (by omega) =
      (qExtDual hq n (k + l) hkl.le ▷ (fundObj hq n k)ᘁ) ≫
      (rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv ≫
      ((eqToIso (congrArg (fundObj hq n) (show n - l = k + (n - (k + l)) by omega))).hom ≫
        qExtComul hq n k (n - (k + l)))ᘁ := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply tensor_hom_ext_tmul; intro v φ
  rw [fundObj_basis_decomp (hq := hq) v]
  have hφ_decomp : φ = ∑ T : SubsetCard n k,
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec T) •
        fundDualVec (hq := hq) T := by
    apply fundObj_to_dual_eq; intro W
    erw [dualEquiv_sum_left]
    rw [sum_eq_single_of_mem W (mem_univ W)]
    · erw [dualEquiv_smul_left]
      rw [dualEquiv_fundDualVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro T _ hne
      erw [dualEquiv_smul_left]
      rw [dualEquiv_fundDualVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_zero]
  rw [hφ_decomp, BialgebraModule.sum_tmul, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [BialgebraModule.tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  erw [← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, hom_hom_tensor_smul,
    hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1; congr 1
  apply fundObj_to_dual_eq; intro U
  simp only [hom_hom_comp_apply]
  have hcast_kl : (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k l))).hom.hom.hom
      (fundVec (hq := hq) S) = fundVec (hq := hq) ⟨S.1, S.2.trans (Nat.add_comm k l)⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = l + k) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.1, X.2.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc (k + l) (Nat.add_comm k l) S
  have hcast_nl : (eqToIso (congrArg (fundObj hq n)
      (show n - l = k + (n - (k + l)) by omega))).hom.hom.hom (fundVec (hq := hq) U) =
      fundVec (hq := hq) ⟨U.1, U.2.trans (show n - l = k + (n - (k + l)) by omega)⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = k + (n - (k + l))) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.1, X.2.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc (n - l) (by omega) U
  -- Evaluate LHS on `(fundVec S, fundDualVec T)` paired with `fundVec U`
  have hLHS_val :
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
        ((qExtDual hq n l (by omega)).hom.hom
          ((ρ_ (fundObj hq n l)).hom.hom.hom
            ((fundObj hq n l ◁ pivEvalFHM hq n (fundObj hq n k)).hom.hom
              ((α_ (fundObj hq n l) (fundObj hq n k) (fundObj hq n k)ᘁ).hom.hom.hom
                ((((eqToIso (congrArg (fundObj hq n) (Nat.add_comm k l))).hom ≫
                    qExtComul hq n l k) ▷ (fundObj hq n k)ᘁ).hom.hom
                  (BialgebraModule.tmul K (UqSl K q n) (fundVec S)
                    (fundDualVec (hq := hq) T))))))) (fundVec U) =
      if hTS : T.1 ⊆ S.1 then
        if Disjoint (S.1 \ T.1) U.1 then
          (-1 : K) ^ (l * k) * (-q) ^ (-(invCount T.1 (S.1 \ T.1) : ℤ)) *
            q ^ (2 * (invCount T.1 (univ \ T.1) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
            (-q) ^ invCount (S.1 \ T.1) U.1
        else 0
      else 0 := by
    erw [FiniteHopfModuleCat.whiskerRight_tmul]
    rw [hom_hom_comp_apply, hcast_kl, qExtComul_fundVec]
    dsimp only
    erw [← BialgebraModule.smul_tmul', BialgebraModule.sum_tmul, hom_hom_tensor_smul,
      hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_smul, map_sum, map_sum, map_sum, map_sum,
      dualEquiv_smul_left, dualEquiv_sum_left]
    by_cases hTS : T.1 ⊆ S.1
    · simp only [hTS, ↓reduceDIte]
      have hcardA : (S.1 \ T.1).card = l := by
        rw [card_sdiff_of_subset hTS, S.2, T.2]; omega
      have hAmem : (⟨S.1 \ T.1, mem_powersetCard.mpr ⟨sdiff_subset, hcardA⟩⟩ :
          ↥(powersetCard l S.1)) ∈ (powersetCard l S.1).attach := mem_attach _ _
      rw [sum_eq_single_of_mem ⟨S.1 \ T.1, mem_powersetCard.mpr ⟨sdiff_subset, hcardA⟩⟩ hAmem]
      · erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
        have hsdiff : S.1 \ (S.1 \ T.1) = T.1 := Finset.sdiff_sdiff_eq_self hTS
        have hTvec : (⟨S.1 \ (S.1 \ T.1), by rw [hsdiff]; exact T.2⟩ : SubsetCard n k) = T :=
          Subtype.ext hsdiff
        dsimp only
        rw [hTvec, hsdiff]
        have hev : (pivEvalFHM hq n (fundObj hq n k)).hom.hom
            (BialgebraModule.tmul K (UqSl K q n) (fundVec T) (fundDualVec (hq := hq) T)) =
            (BialgebraModule.trivialEquiv K (UqSl K q n)).symm
              (q ^ (2 * (invCount T.1 (univ \ T.1) : ℤ) - (k : ℤ) * ((n : ℤ) - k))) := by
          erw [pivotalEval_fundObj_tmul]
          rw [fundObj_pivotal_smul, LinearMap.map_smul, smul_eq_mul, dualEquiv_fundDualVec_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
        rw [hev]
        erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
        rw [LinearEquiv.apply_symm_apply, hom_hom_smul, dualEquiv_smul_left, qExtDual_fundVec]
        split_ifs <;> ring
      · intro A _ hne
        erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
        have hneT : (⟨S.1 \ A.1, by
            have h := mem_powersetCard.mp A.2
            rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩ : SubsetCard n k) ≠ T := by
          intro heq
          apply hne; apply Subtype.ext
          have hA := mem_powersetCard.mp A.2
          have h1 : A.1 = S.1 \ (S.1 \ A.1) := (Finset.sdiff_sdiff_eq_self hA.1).symm
          have h2 : S.1 \ A.1 = T.1 := congrArg (fun x : SubsetCard n k ↦ x.1) heq
          rw [h1, h2]
        have hev0 : (pivEvalFHM hq n (fundObj hq n k)).hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨S.1 \ A.1, by
                have h := mem_powersetCard.mp A.2
                rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩)
              (fundDualVec (hq := hq) T)) = 0 := by
          erw [pivotalEval_fundObj_tmul]
          rw [fundObj_pivotal_smul, LinearMap.map_smul, smul_eq_mul, dualEquiv_fundDualVec_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hneT), mul_zero, map_zero]
        rw [hev0, BialgebraModule.tmul_zero, map_zero, map_zero]
        erw [dualEquiv_zero_apply']; ring
    · simp only [hTS, ↓reduceDIte]
      have hzero : ∀ A ∈ (powersetCard l S.1).attach,
          BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
            ((qExtDual hq n l (by omega)).hom.hom
              ((ρ_ (fundObj hq n l)).hom.hom.hom
                ((fundObj hq n l ◁ pivEvalFHM hq n (fundObj hq n k)).hom.hom
                  ((α_ (fundObj hq n l) (fundObj hq n k) (fundObj hq n k)ᘁ).hom.hom.hom
                    (BialgebraModule.tmul K (UqSl K q n)
                      ((-q) ^ (-(invCount (S.1 \ A.1) A.1 : ℤ)) •
                        BialgebraModule.tmul K (UqSl K q n)
                          (fundVec (hq := hq) ⟨A.1, (mem_powersetCard.mp A.2).2⟩)
                          (fundVec (hq := hq) ⟨S.1 \ A.1, by
                            have h := mem_powersetCard.mp A.2
                            rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩))
                      (fundDualVec (hq := hq) T)))))) (fundVec U) = 0 := by
        intro A _
        erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
        have hneT : (⟨S.1 \ A.1, by
            have h := mem_powersetCard.mp A.2
            rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩ : SubsetCard n k) ≠ T := by
          intro heq
          exact hTS (by rw [← congrArg Subtype.val heq]; exact sdiff_subset)
        have hev0 : (pivEvalFHM hq n (fundObj hq n k)).hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨S.1 \ A.1, by
                have h := mem_powersetCard.mp A.2
                rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩)
              (fundDualVec (hq := hq) T)) = 0 := by
          erw [pivotalEval_fundObj_tmul]
          rw [fundObj_pivotal_smul, LinearMap.map_smul, smul_eq_mul, dualEquiv_fundDualVec_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hneT), mul_zero, map_zero]
        rw [hev0, BialgebraModule.tmul_zero, map_zero, map_zero]
        erw [dualEquiv_zero_apply']; ring
      rw [sum_eq_zero hzero, mul_zero]
  -- Evaluate RHS via `dualEquiv_rightAdjointMate_apply` and `tensor_evaluation_tmul`
  have hRHS_val :
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
        ((((eqToIso (congrArg (fundObj hq n) (show n - l = k + (n - (k + l)) by omega))).hom ≫
            qExtComul hq n k (n - (k + l)))ᘁ).hom.hom
          ((rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv.hom.hom
            ((qExtDual hq n (k + l) hkl.le ▷ (fundObj hq n k)ᘁ).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec S)
                (fundDualVec (hq := hq) T))))) (fundVec U) =
      if hTU : T.1 ⊆ U.1 then
        if Disjoint S.1 (U.1 \ T.1) then
          (-1 : K) ^ (k * (n - (k + l))) * (-q) ^ (-(invCount (U.1 \ T.1) T.1 : ℤ)) *
            (-q) ^ invCount S.1 (U.1 \ T.1)
        else 0
      else 0 := by
    rw [FiniteHopfModuleCat.dualEquiv_rightAdjointMate_apply, hom_hom_comp_apply, hcast_nl,
      qExtComul_fundVec]
    erw [FiniteHopfModuleCat.whiskerRight_tmul]
    have hev_rdti : ∀ (v₁ : fundObj hq n k) (v₂ : fundObj hq n (n - (k + l))),
        BialgebraModule.dualEquiv K (UqSl K q n)
          ((fundObj hq n k ⊗ fundObj hq n (n - (k + l)) : FiniteHopfModuleCat K (UqSl K q n)))
          ((rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv.hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S))
              (fundDualVec (hq := hq) T)))
          (BialgebraModule.tmul K (UqSl K q n) v₁ v₂) =
        BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) (fundDualVec (hq := hq) T) v₁ *
          BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - (k + l)))
            ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S)) v₂ :=
      fun v₁ v₂ ↦ dualEquiv_rightDualTensorIso_inv_tmul
        (fundObj hq n k) (fundObj hq n (n - (k + l)))
        ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S)) (fundDualVec (hq := hq) T) v₁ v₂
    dsimp only
    erw [LinearMap.map_smul, smul_eq_mul, map_sum]
    by_cases hTU : T.1 ⊆ U.1
    · simp only [hTU, ↓reduceDIte]
      have hTmem : (⟨T.1, mem_powersetCard.mpr ⟨hTU, T.2⟩⟩ : ↥(powersetCard k U.1)) ∈
          (powersetCard k U.1).attach := mem_attach _ _
      rw [sum_eq_single_of_mem ⟨T.1, mem_powersetCard.mpr ⟨hTU, T.2⟩⟩ hTmem]
      · erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        rw [dualEquiv_fundDualVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
          qExtDual_fundVec]
        split_ifs <;> ring
      · intro B _ hne
        erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        rw [dualEquiv_fundDualVec_apply]
        have hne' : (⟨B.1, (mem_powersetCard.mp B.2).2⟩ : SubsetCard n k) ≠ T := fun h ↦
          hne (Subtype.ext (congrArg (fun x : SubsetCard n k ↦ x.1) h))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), zero_mul, mul_zero]
    · simp only [hTU, ↓reduceDIte]
      have hzero : ∀ B ∈ (powersetCard k U.1).attach,
          (BialgebraModule.dualEquiv K (UqSl K q n)
            ((fundObj hq n k ⊗ fundObj hq n (n - (k + l)) : FiniteHopfModuleCat K (UqSl K q n)))
            ((rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv.hom.hom
              (BialgebraModule.tmul K (UqSl K q n)
                ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S))
                (fundDualVec (hq := hq) T))))
            ((-q) ^ (-(invCount (U.1 \ B.1) B.1 : ℤ)) •
              BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨B.1, (mem_powersetCard.mp B.2).2⟩)
                (fundVec (hq := hq) ⟨U.1 \ B.1, by
                  have h := mem_powersetCard.mp B.2
                  rw [card_sdiff_of_subset h.1, U.2, h.2]; omega⟩)) = 0 := by
        intro B _
        erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        rw [dualEquiv_fundDualVec_apply]
        have hne' : (⟨B.1, (mem_powersetCard.mp B.2).2⟩ : SubsetCard n k) ≠ T := fun h ↦
          hTU (by
            rw [← congrArg (fun x : SubsetCard n k ↦ x.1) h]
            exact (mem_powersetCard.mp B.2).1)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), zero_mul, mul_zero]
      erw [sum_eq_zero hzero, mul_zero]
  rw [hLHS_val, hRHS_val]
  have hcond : (T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) U.1) ↔ (T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1)) := by
    constructor
    · rintro ⟨hTS, hd⟩
      have hcardA : (S.1 \ T.1).card = l := by rw [card_sdiff_of_subset hTS, S.2, T.2]; omega
      have hun : (S.1 \ T.1) ∪ U.1 = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hd, hcardA, U.2, card_univ, Fintype.card_fin]; omega)
      have hTU : T.1 ⊆ U.1 := fun x hxT ↦ by
        have hx : x ∈ (S.1 \ T.1) ∪ U.1 := by rw [hun]; exact mem_univ x
        rcases mem_union.mp hx with h | h
        · exact absurd hxT (mem_sdiff.mp h).2
        · exact h
      refine ⟨hTU, Finset.disjoint_left.mpr fun x hxS hxUT ↦ ?_⟩
      have hx1 := mem_sdiff.mp hxUT
      exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨hxS, hx1.2⟩) hx1.1
    · rintro ⟨hTU, hd⟩
      have hcardB : (U.1 \ T.1).card = n - (k + l) := by
        rw [card_sdiff_of_subset hTU, U.2, T.2]; omega
      have hun : S.1 ∪ (U.1 \ T.1) = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hd, S.2, hcardB, card_univ, Fintype.card_fin]; omega)
      have hTS : T.1 ⊆ S.1 := fun x hxT ↦ by
        have hx : x ∈ S.1 ∪ (U.1 \ T.1) := by rw [hun]; exact mem_univ x
        rcases mem_union.mp hx with h | h
        · exact h
        · exact absurd hxT (mem_sdiff.mp h).2
      refine ⟨hTS, Finset.disjoint_left.mpr fun x hxST hxU ↦ ?_⟩
      have hx1 := mem_sdiff.mp hxST
      exact Finset.disjoint_left.mp hd hx1.1 (mem_sdiff.mpr ⟨hxU, hx1.2⟩)
  by_cases h1 : T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) U.1
  · have h2 : T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1) := hcond.mp h1
    simp only [h1.1, h1.2, h2.1, h2.2, ↓reduceDIte, ↓reduceIte]
    set A := S.1 \ T.1
    set B := U.1 \ T.1
    have hcardA : A.card = l := by rw [card_sdiff_of_subset h1.1, S.2, T.2]; omega
    have hcardB : B.card = n - (k + l) := by rw [card_sdiff_of_subset h2.1, U.2, T.2]; omega
    have hdAT : Disjoint A T.1 := disjoint_sdiff_self_left
    have hdBT : Disjoint B T.1 := disjoint_sdiff_self_left
    have hdAB : Disjoint A B := h1.2.mono_right sdiff_subset
    have hS_eq : S.1 = A ∪ T.1 := (sdiff_union_of_subset h1.1).symm
    have hU_eq : U.1 = B ∪ T.1 := (sdiff_union_of_subset h2.1).symm
    have hcomplT : univ \ T.1 = A ∪ B := by
      apply eq_of_subset_of_card_le
      · intro x hx
        have hun : A ∪ U.1 = univ := eq_of_subset_of_card_le (subset_univ _)
          (by rw [card_union_of_disjoint h1.2, hcardA, U.2, card_univ, Fintype.card_fin]; omega)
        have hx' : x ∈ A ∪ U.1 := by rw [hun]; exact mem_univ x
        rcases mem_union.mp hx' with hA | hU
        · exact mem_union_left _ hA
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hU, (mem_sdiff.mp hx).2⟩)
      · rw [card_union_of_disjoint hdAB, hcardA, hcardB, card_sdiff_of_subset (subset_univ _),
          card_univ, Fintype.card_fin, T.2]; omega
    rw [hcomplT, hS_eq, hU_eq, invCount_union_right hdAB, invCount_union_right hdBT,
      invCount_union_left hdAT]
    have hswAT : invCount A T.1 + invCount T.1 A = l * k := by
      have h := invCount_add_swap hdAT; rw [hcardA, T.2] at h; exact h
    have hswBT : invCount B T.1 + invCount T.1 B = (n - (k + l)) * k := by
      have h := invCount_add_swap hdBT; rw [hcardB, T.2] at h; exact h
    rw [show (-q : K) = (-1 : K) * q by ring, mul_pow, mul_pow, mul_zpow, mul_zpow]
    have hneg :
        (-1 : K) ^ (l * k) * (-1 : K) ^ (-(invCount T.1 A : ℤ)) *
          (-1 : K) ^ (invCount A B + invCount A T.1) =
        (-1 : K) ^ (k * (n - (k + l))) * (-1 : K) ^ (-(invCount B T.1 : ℤ)) *
          (-1 : K) ^ (invCount A B + invCount T.1 B) := by
      simp only [← zpow_natCast]
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      have hL : ((l * k : ℕ) : ℤ) + -(invCount T.1 A : ℤ) +
          ((invCount A B + invCount A T.1 : ℕ) : ℤ) =
          (invCount A B : ℤ) + 2 * (invCount A T.1 : ℤ) := by
        have : (invCount A T.1 : ℤ) + invCount T.1 A = (l : ℤ) * k := by exact_mod_cast hswAT
        push_cast; linarith
      have hR : ((k * (n - (k + l)) : ℕ) : ℤ) + -(invCount B T.1 : ℤ) +
          ((invCount A B + invCount T.1 B : ℕ) : ℤ) =
          (invCount A B : ℤ) + 2 * (invCount T.1 B : ℤ) := by
        have : (invCount B T.1 : ℤ) + invCount T.1 B = ((n - (k + l) : ℕ) : ℤ) * k := by
          exact_mod_cast hswBT
        push_cast; linarith
      rw [hL, hR, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul, zpow_mul,
        zpow_two, neg_one_mul, neg_neg, one_zpow, one_zpow]
    have hq_eq :
        q ^ (-(invCount T.1 A : ℤ)) *
          q ^ (2 * ((invCount T.1 A + invCount T.1 B : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
          q ^ (invCount A B + invCount A T.1) =
        q ^ (-(invCount B T.1 : ℤ)) * q ^ (invCount A B + invCount T.1 B) := by
      simp only [← zpow_natCast]
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have h1Z : (invCount A T.1 : ℤ) + invCount T.1 A = (l : ℤ) * k := by exact_mod_cast hswAT
      have h2Z : (invCount B T.1 : ℤ) + invCount T.1 B = ((n - (k + l) : ℕ) : ℤ) * k := by
        exact_mod_cast hswBT
      have h3Z : ((n - (k + l) : ℕ) : ℤ) = (n : ℤ) - k - l := by omega
      rw [h3Z] at h2Z
      push_cast; linarith
    calc (-1 : K) ^ (l * k) *
          ((-1 : K) ^ (-(invCount T.1 A : ℤ)) * q ^ (-(invCount T.1 A : ℤ))) *
          q ^ (2 * ((invCount T.1 A + invCount T.1 B : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
          ((-1 : K) ^ (invCount A B + invCount A T.1) * q ^ (invCount A B + invCount A T.1))
        = ((-1 : K) ^ (l * k) * (-1 : K) ^ (-(invCount T.1 A : ℤ)) *
            (-1 : K) ^ (invCount A B + invCount A T.1)) *
          (q ^ (-(invCount T.1 A : ℤ)) *
            q ^ (2 * ((invCount T.1 A + invCount T.1 B : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
            q ^ (invCount A B + invCount A T.1)) := by ring
      _ = ((-1 : K) ^ (k * (n - (k + l))) * (-1 : K) ^ (-(invCount B T.1 : ℤ)) *
            (-1 : K) ^ (invCount A B + invCount T.1 B)) *
          (q ^ (-(invCount B T.1 : ℤ)) * q ^ (invCount A B + invCount T.1 B)) := by
            rw [hneg, hq_eq]
      _ = _ := by ring
  · have h2 : ¬ (T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1)) := fun h ↦ h1 (hcond.mpr h)
    by_cases hTS : T.1 ⊆ S.1
    · have hd1 : ¬ Disjoint (S.1 \ T.1) U.1 := fun hd ↦ h1 ⟨hTS, hd⟩
      simp only [hTS, hd1, ↓reduceDIte, ↓reduceIte]
      by_cases hTU : T.1 ⊆ U.1
      · have hd2 : ¬ Disjoint S.1 (U.1 \ T.1) := fun hd ↦ h2 ⟨hTU, hd⟩
        simp only [hTU, hd2, ↓reduceDIte, ↓reduceIte]
      · simp only [hTU, ↓reduceDIte]
    · simp only [hTS, ↓reduceDIte]
      by_cases hTU : T.1 ⊆ U.1
      · have hd2 : ¬ Disjoint S.1 (U.1 \ T.1) := fun hd ↦ h2 ⟨hTU, hd⟩
        simp only [hTU, hd2, ↓reduceDIte, ↓reduceIte]
      · simp only [hTU, ↓reduceDIte]

/-- **Relation (2.8) (`eq:tag-migration2`)** holds under `gammaFree`. -/
theorem gammaFree_tag_migration2 (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (gammaFree hq n).map (FreeSpider.tagMig2LHS K n k l hk hl hkl -
      FreeSpider.tagMig2RHS K n k l hk hl hkl) = 0 := by
  let F := gammaFree hq n
  let Uk := FreeSpider.up K n k hk (by omega)
  let Ul := FreeSpider.up K n l hl (by omega)
  let Ukl := FreeSpider.up K n (k + l) (by omega) hkl
  let Dk := FreeSpider.down K n k hk (by omega)
  let Unkl := FreeSpider.up K n (n - (k + l)) (by omega) (by omega)
  let Unl := FreeSpider.up K n (n - l) (by omega) (by omega)
  let eUk := upIso hq (n := n) hk (by omega)
  let eUl := upIso hq (n := n) hl (by omega)
  let eUkl := upIso hq (n := n) (k := k + l) (by omega) hkl
  let eDk := downIso hq (n := n) hk (by omega)
  let eUnkl := upIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eUnl := upIso hq (n := n) (k := n - l) (by omega) (by omega)
  let eDnl := downIso hq (n := n) (k := n - l) (by omega) (by omega)
  let eDnkl := downIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi ((eUkl.inv ⊗ₘ eDk.inv) ≫ (μ F Ukl Dk).hom)).mp
  apply (cancel_mono eDnl.hom).mp
  simp only [Category.assoc]
  -- Evaluate LHS on `fundObj`
  have hLHS : (eUkl.inv ⊗ₘ eDk.inv) ≫ (μ F Ukl Dk).hom ≫
      (F.map (FreeSpider.tagMig2LHS K n k l hk hl hkl)).hom ≫ eDnl.hom =
      (((eqToIso (congrArg (fundObj hq n) (Nat.add_comm k l))).hom ≫
        qExtComul hq n l k) ▷ (fundObj hq n k)ᘁ) ≫
      (α_ _ _ _).hom ≫
      (fundObj hq n l ◁ pivEvalFHM hq n (fundObj hq n k)) ≫
      (ρ_ _).hom ≫ qExtDual hq n l (by omega) := by
    have heq_kl : Ukl = FreeSpider.up K n (l + k) (by omega) (by omega) := by
      have h1 : k + l = l + k := Nat.add_comm k l
      simp [Ukl, FreeSpider.up, FreeSpider.ofList, Strand.up, h1]
    have hRep :
        μ F Ukl Dk ≫ F.map (FreeSpider.tagMig2LHS K n k l hk hl hkl) =
        ((F.map ((eqToIso heq_kl).hom ≫ FreeSpider.split l k hl hk (by omega)) ≫
          δ F Ul Uk) ▷ F.obj Dk) ≫
        (α_ (F.obj Ul) (F.obj Uk) (F.obj Dk)).hom ≫
        (F.obj Ul ◁ ((F.obj Uk ◁ (F.map (eqToIso (FreeSpider.up_rightDual k hk
            (by omega)).symm).hom ≫ (F.mapRightDualIso Uk).hom)) ≫
          @ExactPairing.evaluation _ _ _ (F.obj Uk)ᘁ (F.obj Uk) (pivotalExactPairing _))) ≫
        (ρ_ (F.obj Ul)).hom ≫ F.map (FreeSpider.tagUpL l hl (by omega)) := by
      unfold FreeSpider.tagMig2LHS
      simp only [F.map_comp, Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
      have h1 : μ F (Ul ⊗ Uk) Dk ≫ F.map (α_ Ul Uk Dk).hom ≫
          F.map (Ul ◁ ((Uk ◁ (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom) ≫
            @ExactPairing.evaluation _ _ _ Ukᘁ Uk (pivotalExactPairing _))) ≫
          F.map (ρ_ Ul).hom =
          (δ F Ul Uk ▷ F.obj Dk) ≫ (α_ (F.obj Ul) (F.obj Uk) (F.obj Dk)).hom ≫
          (F.obj Ul ◁ ((F.obj Uk ◁ (F.map (eqToIso (FreeSpider.up_rightDual k hk
              (by omega)).symm).hom ≫ (F.mapRightDualIso Uk).hom)) ≫
            @ExactPairing.evaluation _ _ _ (F.obj Uk)ᘁ (F.obj Uk) (pivotalExactPairing _))) ≫
          (ρ_ (F.obj Ul)).hom := by
        have ha : (δ F Ul Uk ▷ F.obj Dk) ≫ (α_ (F.obj Ul) (F.obj Uk) (F.obj Dk)).hom ≫
            (F.obj Ul ◁ μ F Uk Dk) ≫ μ F Ul (Uk ⊗ Dk) =
            μ F (Ul ⊗ Uk) Dk ≫ F.map (α_ Ul Uk Dk).hom := by
          have h := congrArg ((δ F Ul Uk ▷ F.obj Dk) ≫ ·)
            (Functor.LaxMonoidal.associativity F Ul Uk Dk).symm
          simp only [← MonoidalCategory.comp_whiskerRight_assoc, δ_μ F Ul Uk,
            MonoidalCategory.id_whiskerRight, Category.id_comp] at h
          exact h
        have hρ : μ F Ul (𝟙_ _) ≫ F.map (ρ_ Ul).hom = (F.obj Ul ◁ η F) ≫ (ρ_ (F.obj Ul)).hom := by
          have h := congrArg ((F.obj Ul ◁ η F) ≫ ·) (Functor.LaxMonoidal.right_unitality F Ul)
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, η_ε, MonoidalCategory.whiskerLeft_id,
            Category.id_comp] at h
          exact h.symm
        rw [← reassoc_of% ha, ← Functor.LaxMonoidal.μ_natural_right_assoc, hρ]
        simp only [F.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Ul) (μ F Uk Dk),
          ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Ul),
          ← MonoidalCategory.whiskerLeft_comp_assoc (F.obj Ul),
          Category.assoc (μ F Uk Dk), Category.assoc (μ F Uk Dk),
          Category.assoc (F.map _),
          ← Functor.LaxMonoidal.μ_natural_right_assoc, pivotalFunctor_map_pivotalEval]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% h1, MonoidalCategory.comp_whiskerRight_assoc, F.map_comp]
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    have hRep_hom := congrArg (fun f ↦ f.hom) hRep
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
    rw [reassoc_of% hRep_hom]
    have hsp_eval :
        eUkl.inv ≫ (F.map ((eqToIso heq_kl).hom ≫ FreeSpider.split l k hl hk (by omega))).hom ≫
        (δ F Ul Uk).hom =
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k l))).hom ≫ qExtComul hq n l k ≫
        (eUl.inv ⊗ₘ eUk.inv) := by
      apply (cancel_mono (eUl.hom ⊗ₘ eUk.hom)).mp
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id, Category.comp_id]
      rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      let eUlk := upIso hq (n := n) (k := l + k) (by omega) (by omega)
      rw [← Iso.hom_inv_id_assoc eUlk
          ((F.map (FreeSpider.split l k hl hk (by omega))).hom ≫ _),
        ← Category.assoc ((F.map (eqToIso heq_kl).hom).hom) eUlk.hom,
        ← Category.assoc eUkl.inv, upIso_eqToIso (hab := Nat.add_comm k l), upIso_comp_split]
    have hdk_eval :
        eDk.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk (by omega)).symm).hom).hom ≫
        (F.mapRightDualIso Uk).hom.hom = (eUk.hom)ᘁ := by
      calc eDk.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
              (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom
          = eDk.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
                (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom ≫
                (eUk.inv)ᘁ) ≫ (eUk.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDk.inv ≫ eDk.hom ≫ (eUk.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUk.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hev_eval :
        (eUk.inv ⊗ₘ (eDk.inv ≫
          (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
            (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom)) ≫
        pivEvalFHM hq n (F.obj Uk).obj = pivEvalFHM hq n (fundObj hq n k) := by
      rw [hdk_eval, MonoidalCategory.tensorHom_def, Category.assoc,
        pivEvalFHM_dinatural hq n eUk.hom, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    have h1 : (((F.map ((eqToIso heq_kl).hom ≫ FreeSpider.split l k hl hk (by omega)) ≫
        δ F Ul Uk) ▷ F.obj Dk).hom) =
        (((F.map ((eqToIso heq_kl).hom ≫ FreeSpider.split l k hl hk (by omega))).hom ≫
          (δ F Ul Uk).hom) ▷ (F.obj Dk).obj) := rfl
    have h2 : (α_ (F.obj Ul) (F.obj Uk) (F.obj Dk)).hom.hom =
        (α_ (F.obj Ul).obj (F.obj Uk).obj (F.obj Dk).obj).hom := rfl
    have h3 : (F.obj Ul ◁ ((F.obj Uk ◁ (F.map (eqToIso (FreeSpider.up_rightDual k hk
          (by omega)).symm).hom ≫ (F.mapRightDualIso Uk).hom)) ≫
        @ExactPairing.evaluation _ _ _ (F.obj Uk)ᘁ (F.obj Uk) (pivotalExactPairing _))).hom =
        ((F.obj Ul).obj ◁ (((F.obj Uk).obj ◁
          ((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom).hom ≫
            (F.mapRightDualIso Uk).hom.hom)) ≫
          pivEvalFHM hq n (F.obj Uk).obj)) := by
      change (F.obj Ul).obj ◁ _ = _
      simp only [ObjectProperty.FullSubcategory.comp_hom, pivEval_repSLn_hom]; rfl
    have h4 : (ρ_ (F.obj Ul)).hom.hom = (ρ_ (F.obj Ul).obj).hom := rfl
    rw [h1, h2, h3, h4]
    rw [MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hsp_eval]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def'_assoc, associator_naturality_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    have hmid : (eUk.inv ⊗ₘ eDk.inv) ≫
        (((F.obj Uk).obj ◁ ((F.map (eqToIso (FreeSpider.up_rightDual k hk
            (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom)) ≫
          pivEvalFHM hq n (F.obj Uk).obj) =
        pivEvalFHM hq n (fundObj hq n k) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hev_eval]
    rw [hmid]
    rw [← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      rightUnitor_naturality_assoc, upIso_comp_tagUpL]
  -- Evaluate RHS via `functor_map_rightDualTensorIso_inv` and `rightDualTensorIso_inv_naturality`
  have hRHS : (eUkl.inv ⊗ₘ eDk.inv) ≫ (μ F Ukl Dk).hom ≫
      (F.map (FreeSpider.tagMig2RHS K n k l hk hl hkl)).hom ≫ eDnl.hom =
      (qExtDual hq n (k + l) hkl.le ▷ (fundObj hq n k)ᘁ) ≫
      (rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv ≫
      ((eqToIso (congrArg (fundObj hq n) (show n - l = k + (n - (k + l)) by omega))).hom ≫
        qExtComul hq n k (n - (k + l)))ᘁ := by
    have heq_nl : Unl = FreeSpider.up K n (k + (n - (k + l))) (by omega) (by omega) := by
      have h1 : n - l = k + (n - (k + l)) := by omega
      simp [Unl, FreeSpider.up, FreeSpider.ofList, Strand.up, h1]
    let spM := (eqToIso heq_nl).hom ≫ FreeSpider.split k (n - (k + l)) hk (by omega) (by omega)
    have hRep :
        μ F Ukl Dk ≫ F.map (FreeSpider.tagMig2RHS K n k l hk hl hkl) ≫
        F.map (eqToIso (FreeSpider.up_rightDual (n - l) (by omega) (by omega)).symm).hom ≫
        (F.mapRightDualIso Unl).hom =
        ((F.map (FreeSpider.tagUpL (k + l) (by omega) hkl ≫
            (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom) ≫
          (F.mapRightDualIso Unkl).hom) ⊗ₘ
          (F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom)) ≫
        (rightDualTensorIso (F.obj Uk) (F.obj Unkl)).inv ≫
        (F.map spM ≫ δ F Uk Unkl)ᘁ := by
      unfold FreeSpider.tagMig2RHS
      simp only [F.map_comp, Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
        ← F.map_comp_assoc (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
          (by omega) (by omega))).hom]
      have hcan : (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
          (by omega) (by omega))).hom ≫
          (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
            (by omega) (by omega)).symm).hom = 𝟙 _ := by
        rw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
      rw [hcan, F.map_id, Category.id_comp, Functor.mapRightDualIso_hom_naturality,
        reassoc_of% (functor_map_rightDualTensorIso_inv F Uk Unkl), ← comp_rightAdjointMate]
      dsimp only [spM]
      simp only [F.map_comp, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
    have hRep_hom := congrArg (fun f ↦ f.hom) hRep
    simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at hRep_hom
    have hstep := congrArg (fun f ↦ (eUkl.inv ⊗ₘ eDk.inv) ≫ f ≫ (eUnl.inv)ᘁ) hRep_hom
    simp only [Category.assoc] at hstep
    rw [downIso_eq_mapRightDualIso, ← comp_rightAdjointMate] at hstep
    rw [hstep]
    have hsp_eval :
        eUnl.inv ≫ (F.map spM).hom ≫ (δ F Uk Unkl).hom =
        (eqToIso (congrArg (fundObj hq n) (show n - l = k + (n - (k + l)) by omega))).hom ≫
        qExtComul hq n k (n - (k + l)) ≫ (eUk.inv ⊗ₘ eUnkl.inv) := by
      apply (cancel_mono (eUk.hom ⊗ₘ eUnkl.hom)).mp
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id, Category.comp_id]
      dsimp only [spM]
      rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      let eUs := upIso hq (n := n) (k := k + (n - (k + l))) (by omega) (by omega)
      rw [← Iso.hom_inv_id_assoc eUs
          ((F.map (FreeSpider.split k (n - (k + l)) hk (by omega) (by omega))).hom ≫ _),
        ← Category.assoc ((F.map (eqToIso heq_nl).hom).hom) eUs.hom,
        ← Category.assoc eUnl.inv, upIso_eqToIso (hab := show n - l = k + (n - (k + l)) by omega),
        upIso_comp_split]
    have hL1 : eUkl.inv ≫
        (F.map (FreeSpider.tagUpL (k + l) (by omega) hkl ≫
          (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom)).hom ≫
        (F.mapRightDualIso Unkl).hom.hom = qExtDual hq n (k + l) hkl.le ≫ (eUnkl.hom)ᘁ := by
      calc eUkl.inv ≫
            (F.map (FreeSpider.tagUpL (k + l) (by omega) hkl ≫
              (eqToIso (FreeSpider.up_rightDual (n - (k + l))
                (by omega) (by omega)).symm).hom)).hom ≫
            (F.mapRightDualIso Unkl).hom.hom
          = eUkl.inv ≫ (F.map (FreeSpider.tagUpL (k + l) (by omega) hkl)).hom ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (n - (k + l))
                (by omega) (by omega)).symm).hom).hom ≫
              (F.mapRightDualIso Unkl).hom.hom ≫ (eUnkl.inv)ᘁ) ≫ (eUnkl.hom)ᘁ := by
                simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
                  ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
                erw [Category.comp_id]
        _ = (eUkl.inv ≫ (F.map (FreeSpider.tagUpL (k + l) (by omega) hkl)).hom ≫ eDnkl.hom) ≫
              (eUnkl.hom)ᘁ := by
                rw [downIso_eq_mapRightDualIso]; simp only [Category.assoc]; rfl
        _ = qExtDual hq n (k + l) hkl.le ≫ (eUnkl.hom)ᘁ := by rw [upIso_comp_tagUpL]
    have hL2 : eDk.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk (by omega)).symm).hom).hom ≫
        (F.mapRightDualIso Uk).hom.hom = (eUk.hom)ᘁ := by
      calc eDk.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
              (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom
          = eDk.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
                (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom ≫
                (eUk.inv)ᘁ) ≫ (eUk.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDk.inv ≫ eDk.hom ≫ (eUk.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUk.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hrdti : (rightDualTensorIso (F.obj Uk) (F.obj Unkl)).inv.hom =
        (rightDualTensorIso (F.obj Uk).obj (F.obj Unkl).obj).inv := rfl
    have htensor :
        (eUkl.inv ⊗ₘ eDk.inv) ≫
        ((F.map (FreeSpider.tagUpL (k + l) (by omega) hkl ≫
            (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom) ≫
          (F.mapRightDualIso Unkl).hom) ⊗ₘ
          (F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom)).hom =
        (qExtDual hq n (k + l) hkl.le ▷ (fundObj hq n k)ᘁ) ≫
        ((eUnkl.hom)ᘁ ⊗ₘ (eUk.hom)ᘁ) := by
      change (eUkl.inv ⊗ₘ eDk.inv) ≫
        (((F.map _).hom ≫ (F.mapRightDualIso Unkl).hom.hom) ⊗ₘ
          ((F.map _).hom ≫ (F.mapRightDualIso Uk).hom.hom)) = _
      rw [MonoidalCategory.tensorHom_comp_tensorHom, hL1, hL2,
        ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp]
    rw [reassoc_of% htensor, hrdti, hsp_eval, comp_rightAdjointMate, comp_rightAdjointMate]
    have hnat := rightDualTensorIso_inv_naturality eUk.hom eUnkl.hom
    have hnat' : ((eUnkl.hom)ᘁ ⊗ₘ (eUk.hom)ᘁ) ≫
        (rightDualTensorIso (F.obj Uk).obj (F.obj Unkl).obj).inv ≫
        (eUk.inv ⊗ₘ eUnkl.inv)ᘁ =
        (rightDualTensorIso (fundObj hq n k) (fundObj hq n (n - (k + l)))).inv := by
      rw [reassoc_of% hnat, ← comp_rightAdjointMate, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, rightAdjointMate_id,
        Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% hnat', ← comp_rightAdjointMate]
  rw [hLHS, hRHS, tagMig2_rep hq hk hl hkl]

/-- Helper: mirror of **Relation (2.8)** directly on `fundObj`. -/
private theorem tagMig2Mirror_rep (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    ((fundObj hq n k)ᘁ ◁ qExtComul hq n k l) ≫
      (α_ _ _ _).inv ≫
      (ε_ (fundObj hq n k) (fundObj hq n k)ᘁ ▷ fundObj hq n l) ≫
      (λ_ _).hom ≫ (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)) =
      ((fundObj hq n k)ᘁ ◁
        (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le)) ≫
      (rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv ≫
      ((eqToIso (congrArg (fundObj hq n) (show n - l = (n - (k + l)) + k by omega))).hom ≫
        qExtComul hq n (n - (k + l)) k)ᘁ := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply tensor_hom_ext_tmul; intro φ v
  have hφ_decomp : φ = ∑ T : SubsetCard n k,
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec T) •
        fundDualVec (hq := hq) T := by
    apply fundObj_to_dual_eq; intro W
    erw [dualEquiv_sum_left]
    rw [sum_eq_single_of_mem W (mem_univ W)]
    · erw [dualEquiv_smul_left]
      rw [dualEquiv_fundDualVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · intro T _ hne
      erw [dualEquiv_smul_left]
      rw [dualEquiv_fundDualVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm), mul_zero]
  rw [hφ_decomp, fundObj_basis_decomp (hq := hq) v, BialgebraModule.sum_tmul, map_sum, map_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [BialgebraModule.tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  erw [← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, hom_hom_tensor_smul,
    hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1; congr 1
  apply fundObj_to_dual_eq; intro U
  simp only [hom_hom_comp_apply]
  have hcast_nl : (eqToIso (congrArg (fundObj hq n)
      (show n - l = (n - (k + l)) + k by omega))).hom.hom.hom (fundVec (hq := hq) U) =
      fundVec (hq := hq) ⟨U.1, U.2.trans (show n - l = (n - (k + l)) + k by omega)⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = (n - (k + l)) + k) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.1, X.2.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc (n - l) (by omega) U
  -- Evaluate LHS on `(fundDualVec T, fundVec S)` paired with `fundVec U`
  have hLHS_val :
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
        (((((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)).hom.hom
          ((λ_ (fundObj hq n l)).hom.hom.hom
            ((ε_ (fundObj hq n k) (fundObj hq n k)ᘁ ▷ fundObj hq n l).hom.hom
              ((α_ (fundObj hq n k)ᘁ (fundObj hq n k) (fundObj hq n l)).inv.hom.hom
                (((fundObj hq n k)ᘁ ◁ qExtComul hq n k l).hom.hom
                  (BialgebraModule.tmul K (UqSl K q n)
                    (fundDualVec (hq := hq) T) (fundVec S)))))))) (fundVec U) =
      if hTS : T.1 ⊆ S.1 then
        if Disjoint (S.1 \ T.1) U.1 then
          (-1 : K) ^ (k * l) * (-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ)) *
            (-1 : K) ^ (l * (n - l)) * (-q) ^ invCount (S.1 \ T.1) U.1
        else 0
      else 0 := by
    erw [FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [qExtComul_fundVec]
    erw [BialgebraModule.tmul_smul, BialgebraModule.tmul_sum, hom_hom_tensor_smul,
      hom_hom_tensor_smul, hom_hom_tensor_smul, hom_hom_smul, map_sum, map_sum, map_sum, map_sum,
      dualEquiv_smul_left, dualEquiv_sum_left]
    by_cases hTS : T.1 ⊆ S.1
    · simp only [hTS, ↓reduceDIte]
      have hTmem : (⟨T.1, mem_powersetCard.mpr ⟨hTS, T.2⟩⟩ : ↥(powersetCard k S.1)) ∈
          (powersetCard k S.1).attach := mem_attach _ _
      rw [sum_eq_single_of_mem ⟨T.1, mem_powersetCard.mpr ⟨hTS, T.2⟩⟩ hTmem]
      · erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul,
          FiniteHopfModuleCat.evaluation_tmul, dualEquiv_fundDualVec_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), FiniteHopfModuleCat.leftUnitor_hom_tmul]
        rw [LinearEquiv.apply_symm_apply, one_smul]
        have hsm : (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)).hom.hom
            (fundVec (hq := hq) ⟨S.1 \ T.1, by
              rw [card_sdiff_of_subset hTS, S.2, T.2]; omega⟩) =
            ((-1 : K) ^ (l * (n - l))) • (qExtDual hq n l (by omega)).hom.hom
              (fundVec ⟨S.1 \ T.1, by rw [card_sdiff_of_subset hTS, S.2, T.2]; omega⟩) := rfl
        rw [hsm, dualEquiv_smul_left, qExtDual_fundVec]
        split_ifs <;> ring
      · intro B _ hne
        erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul,
          FiniteHopfModuleCat.evaluation_tmul, dualEquiv_fundDualVec_apply]
        have hne' : (⟨B.1, (mem_powersetCard.mp B.2).2⟩ : SubsetCard n k) ≠ T := fun h ↦
          hne (Subtype.ext (congrArg (fun x : SubsetCard n k ↦ x.1) h))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), map_zero, BialgebraModule.zero_tmul,
          map_zero, map_zero]
        erw [dualEquiv_zero_apply']; ring
    · simp only [hTS, ↓reduceDIte]
      have hzero : ∀ B ∈ (powersetCard k S.1).attach,
          BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
            (((((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)).hom.hom
              ((λ_ (fundObj hq n l)).hom.hom.hom
                ((ε_ (fundObj hq n k) (fundObj hq n k)ᘁ ▷ fundObj hq n l).hom.hom
                  ((α_ (fundObj hq n k)ᘁ (fundObj hq n k) (fundObj hq n l)).inv.hom.hom
                    (BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) T)
                      ((-q) ^ (-(invCount (S.1 \ B.1) B.1 : ℤ)) •
                        BialgebraModule.tmul K (UqSl K q n)
                          (fundVec (hq := hq) ⟨B.1, (mem_powersetCard.mp B.2).2⟩)
                          (fundVec (hq := hq) ⟨S.1 \ B.1, by
                            have h := mem_powersetCard.mp B.2
                            rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩))))))))
            (fundVec U) = 0 := by
        intro B _
        erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
          hom_hom_tensor_smul, hom_hom_smul, dualEquiv_smul_left,
          FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul,
          FiniteHopfModuleCat.evaluation_tmul, dualEquiv_fundDualVec_apply]
        have hne' : (⟨B.1, (mem_powersetCard.mp B.2).2⟩ : SubsetCard n k) ≠ T := fun h ↦
          hTS (by
            rw [← congrArg (fun x : SubsetCard n k ↦ x.1) h]
            exact (mem_powersetCard.mp B.2).1)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), map_zero, BialgebraModule.zero_tmul,
          map_zero, map_zero]
        erw [dualEquiv_zero_apply']; ring
      rw [sum_eq_zero hzero, mul_zero]
  -- Evaluate RHS via `dualEquiv_rightAdjointMate_apply` and `tensor_evaluation_tmul`
  have hRHS_val :
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - l))
        ((((eqToIso (congrArg (fundObj hq n) (show n - l = (n - (k + l)) + k by omega))).hom ≫
            qExtComul hq n (n - (k + l)) k)ᘁ).hom.hom
          ((rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv.hom.hom
            (((fundObj hq n k)ᘁ ◁ (((-1 : K) ^ ((k + l) * (n - (k + l)))) •
                qExtDual hq n (k + l) hkl.le)).hom.hom
              (BialgebraModule.tmul K (UqSl K q n)
                (fundDualVec (hq := hq) T) (fundVec S))))) (fundVec U) =
      if hTU : T.1 ⊆ U.1 then
        if Disjoint S.1 (U.1 \ T.1) then
          (-1 : K) ^ ((k + l) * (n - (k + l))) * (-1 : K) ^ ((n - (k + l)) * k) *
            (-q) ^ (-(invCount T.1 (U.1 \ T.1) : ℤ)) * (-q) ^ invCount S.1 (U.1 \ T.1)
        else 0
      else 0 := by
    rw [FiniteHopfModuleCat.dualEquiv_rightAdjointMate_apply, hom_hom_comp_apply, hcast_nl,
      qExtComul_fundVec]
    erw [FiniteHopfModuleCat.whiskerLeft_tmul]
    have hsm : (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le).hom.hom
        (fundVec S) =
        ((-1 : K) ^ ((k + l) * (n - (k + l)))) •
          (qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S) := rfl
    rw [hsm]
    erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, dualEquiv_smul_left]
    have hev_rdti : ∀ (v₁ : fundObj hq n (n - (k + l))) (v₂ : fundObj hq n k),
        BialgebraModule.dualEquiv K (UqSl K q n)
          ((fundObj hq n (n - (k + l)) ⊗ fundObj hq n k : FiniteHopfModuleCat K (UqSl K q n)))
          ((rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv.hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              (fundDualVec (hq := hq) T)
              ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S))))
          (BialgebraModule.tmul K (UqSl K q n) v₁ v₂) =
        BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - (k + l)))
            ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S)) v₁ *
          BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
            (fundDualVec (hq := hq) T) v₂ :=
      fun v₁ v₂ ↦ dualEquiv_rightDualTensorIso_inv_tmul
        (fundObj hq n (n - (k + l))) (fundObj hq n k)
        (fundDualVec (hq := hq) T) ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S)) v₁ v₂
    dsimp only
    erw [LinearMap.map_smul, smul_eq_mul, map_sum]
    by_cases hTU : T.1 ⊆ U.1
    · simp only [hTU, ↓reduceDIte]
      have hcardB : (U.1 \ T.1).card = n - (k + l) := by
        rw [card_sdiff_of_subset hTU, U.2, T.2]; omega
      have hBmem : (⟨U.1 \ T.1, mem_powersetCard.mpr ⟨sdiff_subset, hcardB⟩⟩ :
          ↥(powersetCard (n - (k + l)) U.1)) ∈ (powersetCard (n - (k + l)) U.1).attach :=
        mem_attach _ _
      rw [sum_eq_single_of_mem ⟨U.1 \ T.1, mem_powersetCard.mpr ⟨sdiff_subset, hcardB⟩⟩ hBmem]
      · erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        have hsdiff : U.1 \ (U.1 \ T.1) = T.1 := Finset.sdiff_sdiff_eq_self hTU
        have hTvec : (⟨U.1 \ (U.1 \ T.1), by rw [hsdiff]; exact T.2⟩ : SubsetCard n k) = T :=
          Subtype.ext hsdiff
        dsimp only
        rw [hTvec, hsdiff, dualEquiv_fundDualVec_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, qExtDual_fundVec]
        split_ifs <;> ring
      · intro B _ hne
        erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        rw [dualEquiv_fundDualVec_apply]
        have hne' : (⟨U.1 \ B.1, by
            have h := mem_powersetCard.mp B.2
            rw [card_sdiff_of_subset h.1, U.2, h.2]; omega⟩ : SubsetCard n k) ≠ T := by
          intro heq
          apply hne; apply Subtype.ext
          have hB := mem_powersetCard.mp B.2
          have h1 : B.1 = U.1 \ (U.1 \ B.1) := (Finset.sdiff_sdiff_eq_self hB.1).symm
          have h2 : U.1 \ B.1 = T.1 := congrArg (fun x : SubsetCard n k ↦ x.1) heq
          rw [h1, h2]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero, mul_zero]
    · simp only [hTU, ↓reduceDIte]
      have hzero : ∀ B ∈ (powersetCard (n - (k + l)) U.1).attach,
          (BialgebraModule.dualEquiv K (UqSl K q n)
            ((fundObj hq n (n - (k + l)) ⊗ fundObj hq n k : FiniteHopfModuleCat K (UqSl K q n)))
            ((rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv.hom.hom
              (BialgebraModule.tmul K (UqSl K q n)
                (fundDualVec (hq := hq) T)
                ((qExtDual hq n (k + l) hkl.le).hom.hom (fundVec S)))))
            ((-q) ^ (-(invCount (U.1 \ B.1) B.1 : ℤ)) •
              BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨B.1, (mem_powersetCard.mp B.2).2⟩)
                (fundVec (hq := hq) ⟨U.1 \ B.1, by
                  have h := mem_powersetCard.mp B.2
                  rw [card_sdiff_of_subset h.1, U.2, h.2]; omega⟩)) = 0 := by
        intro B _
        erw [LinearMap.map_smul, smul_eq_mul, hev_rdti]
        rw [dualEquiv_fundDualVec_apply]
        have hne' : (⟨U.1 \ B.1, by
            have h := mem_powersetCard.mp B.2
            rw [card_sdiff_of_subset h.1, U.2, h.2]; omega⟩ : SubsetCard n k) ≠ T := fun h ↦
          hTU (by rw [← congrArg (fun x : SubsetCard n k ↦ x.1) h]; exact sdiff_subset)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero, mul_zero]
      erw [sum_eq_zero hzero, mul_zero, mul_zero]
  rw [hLHS_val, hRHS_val]
  have hcond : (T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) U.1) ↔ (T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1)) := by
    constructor
    · rintro ⟨hTS, hd⟩
      have hcardA : (S.1 \ T.1).card = l := by rw [card_sdiff_of_subset hTS, S.2, T.2]; omega
      have hun : (S.1 \ T.1) ∪ U.1 = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hd, hcardA, U.2, card_univ, Fintype.card_fin]; omega)
      have hTU : T.1 ⊆ U.1 := fun x hxT ↦ by
        have hx : x ∈ (S.1 \ T.1) ∪ U.1 := by rw [hun]; exact mem_univ x
        rcases mem_union.mp hx with h | h
        · exact absurd hxT (mem_sdiff.mp h).2
        · exact h
      refine ⟨hTU, Finset.disjoint_left.mpr fun x hxS hxUT ↦ ?_⟩
      have hx1 := mem_sdiff.mp hxUT
      exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨hxS, hx1.2⟩) hx1.1
    · rintro ⟨hTU, hd⟩
      have hcardB : (U.1 \ T.1).card = n - (k + l) := by
        rw [card_sdiff_of_subset hTU, U.2, T.2]; omega
      have hun : S.1 ∪ (U.1 \ T.1) = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_union_of_disjoint hd, S.2, hcardB, card_univ, Fintype.card_fin]; omega)
      have hTS : T.1 ⊆ S.1 := fun x hxT ↦ by
        have hx : x ∈ S.1 ∪ (U.1 \ T.1) := by rw [hun]; exact mem_univ x
        rcases mem_union.mp hx with h | h
        · exact h
        · exact absurd hxT (mem_sdiff.mp h).2
      refine ⟨hTS, Finset.disjoint_left.mpr fun x hxST hxU ↦ ?_⟩
      have hx1 := mem_sdiff.mp hxST
      exact Finset.disjoint_left.mp hd hx1.1 (mem_sdiff.mpr ⟨hxU, hx1.2⟩)
  by_cases h1 : T.1 ⊆ S.1 ∧ Disjoint (S.1 \ T.1) U.1
  · have h2 : T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1) := hcond.mp h1
    simp only [h1.1, h1.2, h2.1, h2.2, ↓reduceDIte, ↓reduceIte]
    set A := S.1 \ T.1
    set B := U.1 \ T.1
    have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
    have hdAT : Disjoint A T.1 := disjoint_sdiff_self_left
    have hdBT : Disjoint B T.1 := disjoint_sdiff_self_left
    have hS_eq : S.1 = A ∪ T.1 := (sdiff_union_of_subset h1.1).symm
    have hU_eq : U.1 = B ∪ T.1 := (sdiff_union_of_subset h2.1).symm
    rw [hS_eq, hU_eq, invCount_union_right hdBT, invCount_union_left hdAT]
    have hneg_eq : (-1 : K) ^ (k * l) * (-1 : K) ^ (l * (n - l)) =
        (-1 : K) ^ ((k + l) * (n - (k + l))) * (-1 : K) ^ ((n - (k + l)) * k) := by
      rw [← pow_add, ← pow_add]
      have hpar : (k * l + l * (n - l)) % 2 =
          ((k + l) * (n - (k + l)) + (n - (k + l)) * k) % 2 := by
        have heven : ((k * l + l * (n - l) : ℕ) : ℤ) -
            (((k + l) * (n - (k + l)) + (n - (k + l)) * k : ℕ) : ℤ) =
            2 * ((k : ℤ) * l - (k : ℤ) * ((n - (k + l) : ℕ) : ℤ)) := by
          push_cast [show k + l ≤ n by omega, show l ≤ n by omega]; ring
        omega
      rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
    have hpowL : (-q) ^ (-(invCount A T.1 : ℤ)) * (-q) ^ (invCount A B + invCount A T.1) =
        (-q) ^ invCount A B := by
      rw [← zpow_natCast, ← zpow_add₀ hnq, show -(invCount A T.1 : ℤ) +
        ((invCount A B + invCount A T.1 : ℕ) : ℤ) = (invCount A B : ℤ) by push_cast; ring,
        zpow_natCast]
    have hpowR : (-q) ^ (-(invCount T.1 B : ℤ)) * (-q) ^ (invCount A B + invCount T.1 B) =
        (-q) ^ invCount A B := by
      rw [← zpow_natCast, ← zpow_add₀ hnq, show -(invCount T.1 B : ℤ) +
        ((invCount A B + invCount T.1 B : ℕ) : ℤ) = (invCount A B : ℤ) by push_cast; ring,
        zpow_natCast]
    calc (-1 : K) ^ (k * l) * (-q) ^ (-(invCount A T.1 : ℤ)) * (-1 : K) ^ (l * (n - l)) *
          (-q) ^ (invCount A B + invCount A T.1)
        = ((-1 : K) ^ (k * l) * (-1 : K) ^ (l * (n - l))) *
          ((-q) ^ (-(invCount A T.1 : ℤ)) * (-q) ^ (invCount A B + invCount A T.1)) := by ring
      _ = ((-1 : K) ^ ((k + l) * (n - (k + l))) * (-1 : K) ^ ((n - (k + l)) * k)) *
          ((-q) ^ (-(invCount T.1 B : ℤ)) * (-q) ^ (invCount A B + invCount T.1 B)) := by
            rw [hneg_eq, hpowL, hpowR]
      _ = _ := by ring
  · have h2 : ¬ (T.1 ⊆ U.1 ∧ Disjoint S.1 (U.1 \ T.1)) := fun h ↦ h1 (hcond.mpr h)
    by_cases hTS : T.1 ⊆ S.1
    · have hd1 : ¬ Disjoint (S.1 \ T.1) U.1 := fun hd ↦ h1 ⟨hTS, hd⟩
      simp only [hTS, hd1, ↓reduceDIte, ↓reduceIte]
      by_cases hTU : T.1 ⊆ U.1
      · have hd2 : ¬ Disjoint S.1 (U.1 \ T.1) := fun hd ↦ h2 ⟨hTU, hd⟩
        simp only [hTU, hd2, ↓reduceDIte, ↓reduceIte]
      · simp only [hTU, ↓reduceDIte]
    · simp only [hTS, ↓reduceDIte]
      by_cases hTU : T.1 ⊆ U.1
      · have hd2 : ¬ Disjoint S.1 (U.1 \ T.1) := fun hd ↦ h2 ⟨hTU, hd⟩
        simp only [hTU, hd2, ↓reduceDIte, ↓reduceIte]
      · simp only [hTU, ↓reduceDIte]

/-- Mirror of **Relation (2.8) (`eq:tag-migration2`)** holds under `gammaFree`. -/
theorem gammaFree_tag_migration2_mirror (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (gammaFree hq n).map (FreeSpider.tagMig2MirrorLHS K n k l hk hl hkl -
      FreeSpider.tagMig2MirrorRHS K n k l hk hl hkl) = 0 := by
  let F := gammaFree hq n
  let Uk := FreeSpider.up K n k hk (by omega)
  let Ul := FreeSpider.up K n l hl (by omega)
  let Ukl := FreeSpider.up K n (k + l) (by omega) hkl
  let Dk := FreeSpider.down K n k hk (by omega)
  let Unkl := FreeSpider.up K n (n - (k + l)) (by omega) (by omega)
  let Unl := FreeSpider.up K n (n - l) (by omega) (by omega)
  let eUk := upIso hq (n := n) hk (by omega)
  let eUl := upIso hq (n := n) hl (by omega)
  let eUkl := upIso hq (n := n) (k := k + l) (by omega) hkl
  let eDk := downIso hq (n := n) hk (by omega)
  let eUnkl := upIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
  let eUnl := upIso hq (n := n) (k := n - l) (by omega) (by omega)
  let eDnl := downIso hq (n := n) (k := n - l) (by omega) (by omega)
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi ((eDk.inv ⊗ₘ eUkl.inv) ≫ (μ F Dk Ukl).hom)).mp
  apply (cancel_mono eDnl.hom).mp
  simp only [Category.assoc]
  have hLHS : (eDk.inv ⊗ₘ eUkl.inv) ≫ (μ F Dk Ukl).hom ≫
      (F.map (FreeSpider.tagMig2MirrorLHS K n k l hk hl hkl)).hom ≫ eDnl.hom =
      ((fundObj hq n k)ᘁ ◁ qExtComul hq n k l) ≫
      (α_ _ _ _).inv ≫
      (ε_ (fundObj hq n k) (fundObj hq n k)ᘁ ▷ fundObj hq n l) ≫
      (λ_ _).hom ≫ (((-1 : K) ^ (l * (n - l))) • qExtDual hq n l (by omega)) := by
    have hRep :
        μ F Dk Ukl ≫ F.map (FreeSpider.tagMig2MirrorLHS K n k l hk hl hkl) =
        (F.obj Dk ◁ (F.map (FreeSpider.split k l hk hl hkl) ≫ δ F Uk Ul)) ≫
        (α_ (F.obj Dk) (F.obj Uk) (F.obj Ul)).inv ≫
        ((((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom) ▷ F.obj Uk) ≫ ε_ (F.obj Uk) (F.obj Uk)ᘁ) ▷ F.obj Ul) ≫
        (λ_ (F.obj Ul)).hom ≫ F.map (FreeSpider.tagUpR l hl (by omega)) := by
      unfold FreeSpider.tagMig2MirrorLHS
      simp only [F.map_comp]
      rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
      have h1 : μ F Dk (Uk ⊗ Ul) ≫ F.map (α_ Dk Uk Ul).inv ≫
          F.map ((((eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ▷ Uk) ≫
            ε_ Uk Ukᘁ) ▷ Ul) ≫ F.map (λ_ Ul).hom =
          (F.obj Dk ◁ δ F Uk Ul) ≫ (α_ (F.obj Dk) (F.obj Uk) (F.obj Ul)).inv ≫
          ((((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom) ▷ F.obj Uk) ≫ ε_ (F.obj Uk) (F.obj Uk)ᘁ) ▷ F.obj Ul) ≫
          (λ_ (F.obj Ul)).hom := by
        have ha : (F.obj Dk ◁ δ F Uk Ul) ≫ (α_ (F.obj Dk) (F.obj Uk) (F.obj Ul)).inv ≫
            (μ F Dk Uk ▷ F.obj Ul) ≫ μ F (Dk ⊗ Uk) Ul =
            μ F Dk (Uk ⊗ Ul) ≫ F.map (α_ Dk Uk Ul).inv := by
          have h := congrArg ((α_ (F.obj Dk) (F.obj Uk) (F.obj Ul)).inv ≫ · ≫
            F.map (α_ Dk Uk Ul).inv) (Functor.LaxMonoidal.associativity F Dk Uk Ul).symm
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.hom_inv_id,
            F.map_id, Category.comp_id] at h
          have h2 := congrArg ((F.obj Dk ◁ δ F Uk Ul) ≫ ·) h
          simp only [← MonoidalCategory.whiskerLeft_comp_assoc, δ_μ F Uk Ul,
            MonoidalCategory.whiskerLeft_id, Category.id_comp] at h2
          exact h2.symm
        have hlam : μ F (𝟙_ _) Ul ≫ F.map (λ_ Ul).hom =
            (η F ▷ F.obj Ul) ≫ (λ_ (F.obj Ul)).hom := by
          have h := congrArg ((η F ▷ F.obj Ul) ≫ ·) (Functor.LaxMonoidal.left_unitality F Ul)
          rw [← MonoidalCategory.comp_whiskerRight_assoc, η_ε, MonoidalCategory.id_whiskerRight,
            Category.id_comp] at h
          exact h.symm
        rw [← reassoc_of% ha, ← Functor.LaxMonoidal.μ_natural_left_assoc, hlam]
        simp only [F.map_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc (μ F Dk Uk),
          ← MonoidalCategory.comp_whiskerRight_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc,
          Category.assoc (μ F Dk Uk), Category.assoc (μ F Dk Uk),
          Category.assoc (F.map _),
          ← Functor.LaxMonoidal.μ_natural_left_assoc,
          ← Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) Uk]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      rw [reassoc_of% h1, MonoidalCategory.whiskerLeft_comp_assoc]
    have hRep_hom := congrArg (fun f ↦ f.hom) hRep
    simp only [ObjectProperty.FullSubcategory.comp_hom] at hRep_hom
    rw [reassoc_of% hRep_hom]
    have hsp_eval :
        eUkl.inv ≫ (F.map (FreeSpider.split k l hk hl hkl)).hom ≫ (δ F Uk Ul).hom =
        qExtComul hq n k l ≫ (eUk.inv ⊗ₘ eUl.inv) := by
      apply (cancel_mono (eUk.hom ⊗ₘ eUl.hom)).mp
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id, Category.comp_id]
      exact upIso_comp_split hq hk hl hkl
    have hdk_eval :
        eDk.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk (by omega)).symm).hom).hom ≫
        (F.mapRightDualIso Uk).hom.hom = (eUk.hom)ᘁ := by
      calc eDk.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
              (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom
          = eDk.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
                (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom ≫
                (eUk.inv)ᘁ) ≫ (eUk.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDk.inv ≫ eDk.hom ≫ (eUk.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUk.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hev_eval :
        ((eDk.inv ≫
          (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
            (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom) ⊗ₘ eUk.inv) ≫
        ε_ (F.obj Uk).obj (F.obj Uk).objᘁ = ε_ (fundObj hq n k) (fundObj hq n k)ᘁ := by
      rw [hdk_eval, MonoidalCategory.tensorHom_def', Category.assoc,
        rightAdjointMate_comp_evaluation eUk.hom, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have h1 : (F.obj Dk ◁ (F.map (FreeSpider.split k l hk hl hkl) ≫ δ F Uk Ul)).hom =
        ((F.obj Dk).obj ◁ ((F.map (FreeSpider.split k l hk hl hkl)).hom ≫ (δ F Uk Ul).hom)) := rfl
    have h2 : (α_ (F.obj Dk) (F.obj Uk) (F.obj Ul)).inv.hom =
        (α_ (F.obj Dk).obj (F.obj Uk).obj (F.obj Ul).obj).inv := rfl
    have h3 : ((((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
          (F.mapRightDualIso Uk).hom) ▷ F.obj Uk) ≫ ε_ (F.obj Uk) (F.obj Uk)ᘁ) ▷ F.obj Ul).hom =
        ((((((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom).hom ≫
          (F.mapRightDualIso Uk).hom.hom) ▷ (F.obj Uk).obj) ≫
          ε_ (F.obj Uk).obj (F.obj Uk).objᘁ) ▷ (F.obj Ul).obj)) := rfl
    have h4 : (λ_ (F.obj Ul)).hom.hom = (λ_ (F.obj Ul).obj).hom := rfl
    rw [h1, h2, h3, h4]
    rw [MonoidalCategory.tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hsp_eval]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc,
      associator_inv_naturality_assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    have hmid : (eDk.inv ⊗ₘ eUk.inv) ≫
        ((((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom).hom ≫
            (F.mapRightDualIso Uk).hom.hom) ▷ (F.obj Uk).obj) ≫
          ε_ (F.obj Uk).obj (F.obj Uk).objᘁ) =
        ε_ (fundObj hq n k) (fundObj hq n k)ᘁ := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hev_eval]
    rw [hmid]
    rw [← MonoidalCategory.tensorHom_def'_assoc, MonoidalCategory.tensorHom_def, Category.assoc,
      leftUnitor_naturality_assoc, upIso_comp_tagUpR]
  -- Evaluate RHS via `functor_map_rightDualTensorIso_inv` and `rightDualTensorIso_inv_naturality`
  have hRHS : (eDk.inv ⊗ₘ eUkl.inv) ≫ (μ F Dk Ukl).hom ≫
      (F.map (FreeSpider.tagMig2MirrorRHS K n k l hk hl hkl)).hom ≫ eDnl.hom =
      ((fundObj hq n k)ᘁ ◁
        (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le)) ≫
      (rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv ≫
      ((eqToIso (congrArg (fundObj hq n) (show n - l = (n - (k + l)) + k by omega))).hom ≫
        qExtComul hq n (n - (k + l)) k)ᘁ := by
    have heq_nl : Unl = FreeSpider.up K n ((n - (k + l)) + k) (by omega) (by omega) := by
      have h1 : n - l = (n - (k + l)) + k := by omega
      simp [Unl, FreeSpider.up, FreeSpider.ofList, Strand.up, h1]
    let spM := (eqToIso heq_nl).hom ≫ FreeSpider.split (n - (k + l)) k (by omega) hk (by omega)
    have hRep :
        μ F Dk Ukl ≫ F.map (FreeSpider.tagMig2MirrorRHS K n k l hk hl hkl) ≫
        F.map (eqToIso (FreeSpider.up_rightDual (n - l) (by omega) (by omega)).symm).hom ≫
        (F.mapRightDualIso Unl).hom =
        ((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom) ⊗ₘ
          (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl ≫
            (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom) ≫
          (F.mapRightDualIso Unkl).hom)) ≫
        (rightDualTensorIso (F.obj Unkl) (F.obj Uk)).inv ≫
        (F.map spM ≫ δ F Unkl Uk)ᘁ := by
      unfold FreeSpider.tagMig2MirrorRHS
      simp only [F.map_comp, Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
        ← F.map_comp_assoc (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
          (by omega) (by omega))).hom]
      have hcan : (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
          (by omega) (by omega))).hom ≫
          (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - l)
            (by omega) (by omega)).symm).hom = 𝟙 _ := by
        rw [eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
      rw [hcan, F.map_id, Category.id_comp, Functor.mapRightDualIso_hom_naturality,
        reassoc_of% (functor_map_rightDualTensorIso_inv F Unkl Uk), ← comp_rightAdjointMate]
      dsimp only [spM]
      simp only [F.map_comp, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
    have hRep_hom := congrArg (fun f ↦ f.hom) hRep
    simp only [ObjectProperty.FullSubcategory.comp_hom, repSLn_rightAdjointMate_hom] at hRep_hom
    have hstep := congrArg (fun f ↦ (eDk.inv ⊗ₘ eUkl.inv) ≫ f ≫ (eUnl.inv)ᘁ) hRep_hom
    simp only [Category.assoc] at hstep
    rw [downIso_eq_mapRightDualIso, ← comp_rightAdjointMate] at hstep
    rw [hstep]
    have hsp_eval :
        eUnl.inv ≫ (F.map spM).hom ≫ (δ F Unkl Uk).hom =
        (eqToIso (congrArg (fundObj hq n) (show n - l = (n - (k + l)) + k by omega))).hom ≫
        qExtComul hq n (n - (k + l)) k ≫ (eUnkl.inv ⊗ₘ eUk.inv) := by
      apply (cancel_mono (eUnkl.hom ⊗ₘ eUk.hom)).mp
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id, Category.comp_id]
      dsimp only [spM]
      rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      let eUs := upIso hq (n := n) (k := (n - (k + l)) + k) (by omega) (by omega)
      rw [← Iso.hom_inv_id_assoc eUs
          ((F.map (FreeSpider.split (n - (k + l)) k (by omega) hk (by omega))).hom ≫ _),
        ← Category.assoc ((F.map (eqToIso heq_nl).hom).hom) eUs.hom,
        ← Category.assoc eUnl.inv,
        upIso_eqToIso (hab := show n - l = (n - (k + l)) + k by omega), upIso_comp_split]
    have hL1 : eDk.inv ≫
        (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk (by omega)).symm).hom).hom ≫
        (F.mapRightDualIso Uk).hom.hom = (eUk.hom)ᘁ := by
      calc eDk.inv ≫
            (F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
              (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom
          = eDk.inv ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) k hk
                (by omega)).symm).hom).hom ≫ (F.mapRightDualIso Uk).hom.hom ≫
                (eUk.inv)ᘁ) ≫ (eUk.hom)ᘁ := by
                simp only [Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
                  rightAdjointMate_id]
                erw [Category.comp_id]
        _ = eDk.inv ≫ eDk.hom ≫ (eUk.hom)ᘁ := by rw [downIso_eq_mapRightDualIso]
        _ = (eUk.hom)ᘁ := Iso.inv_hom_id_assoc _ _
    have hL2 : eUkl.inv ≫
        (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl ≫
          (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom)).hom ≫
        (F.mapRightDualIso Unkl).hom.hom =
        (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le) ≫ (eUnkl.hom)ᘁ := by
      let eDnkl := downIso hq (n := n) (k := n - (k + l)) (by omega) (by omega)
      calc eUkl.inv ≫
            (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl ≫
              (eqToIso (FreeSpider.up_rightDual (n - (k + l))
                (by omega) (by omega)).symm).hom)).hom ≫
            (F.mapRightDualIso Unkl).hom.hom
          = eUkl.inv ≫ (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl)).hom ≫
              ((F.map (eqToIso (FreeSpider.up_rightDual (n - (k + l))
                (by omega) (by omega)).symm).hom).hom ≫
              (F.mapRightDualIso Unkl).hom.hom ≫ (eUnkl.inv)ᘁ) ≫ (eUnkl.hom)ᘁ := by
                simp only [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
                  ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
                erw [Category.comp_id]
        _ = (eUkl.inv ≫ (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl)).hom ≫ eDnkl.hom) ≫
              (eUnkl.hom)ᘁ := by
                rw [downIso_eq_mapRightDualIso]; simp only [Category.assoc]; rfl
        _ = (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le) ≫
              (eUnkl.hom)ᘁ := by rw [upIso_comp_tagUpR]
    have hrdti : (rightDualTensorIso (F.obj Unkl) (F.obj Uk)).inv.hom =
        (rightDualTensorIso (F.obj Unkl).obj (F.obj Uk).obj).inv := rfl
    have htensor :
        (eDk.inv ⊗ₘ eUkl.inv) ≫
        ((F.map (eqToIso (FreeSpider.up_rightDual k hk (by omega)).symm).hom ≫
            (F.mapRightDualIso Uk).hom) ⊗ₘ
          (F.map (FreeSpider.tagUpR (k + l) (by omega) hkl ≫
            (eqToIso (FreeSpider.up_rightDual (n - (k + l)) (by omega) (by omega)).symm).hom) ≫
          (F.mapRightDualIso Unkl).hom)).hom =
        ((fundObj hq n k)ᘁ ◁
          (((-1 : K) ^ ((k + l) * (n - (k + l)))) • qExtDual hq n (k + l) hkl.le)) ≫
        ((eUk.hom)ᘁ ⊗ₘ (eUnkl.hom)ᘁ) := by
      change (eDk.inv ⊗ₘ eUkl.inv) ≫
        (((F.map _).hom ≫ (F.mapRightDualIso Uk).hom.hom) ⊗ₘ
          ((F.map _).hom ≫ (F.mapRightDualIso Unkl).hom.hom)) = _
      rw [MonoidalCategory.tensorHom_comp_tensorHom, hL1, hL2,
        ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp]
    rw [reassoc_of% htensor, hrdti, hsp_eval, comp_rightAdjointMate, comp_rightAdjointMate]
    have hnat := rightDualTensorIso_inv_naturality eUnkl.hom eUk.hom
    have hnat' : ((eUk.hom)ᘁ ⊗ₘ (eUnkl.hom)ᘁ) ≫
        (rightDualTensorIso (F.obj Unkl).obj (F.obj Uk).obj).inv ≫
        (eUnkl.inv ⊗ₘ eUk.inv)ᘁ =
        (rightDualTensorIso (fundObj hq n (n - (k + l))) (fundObj hq n k)).inv := by
      rw [reassoc_of% hnat, ← comp_rightAdjointMate, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, rightAdjointMate_id,
        Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% hnat', ← comp_rightAdjointMate]
  rw [hLHS, hRHS, tagMig2Mirror_rep hq hk hl hkl]

end TagMigration2

end Papers.arxiv_1210_6437

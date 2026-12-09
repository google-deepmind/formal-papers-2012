/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingFund

import Mathlib.Tactic.Ring

/-!
# Top-Strand ($k = n$) Compatibility for `fundBraid`

Proves that when $v^n = q$, braiding the determinant representation
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past any fundamental representation
$\bigwedge_q^l \mathbb{C}_q^n$ on either side coincides with the trivial monoidal unitors
(`fundBraid_top_left`, `fundBraid_top_right`).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section TopStrandBraiding

variable {K : Type u} [Field K] {q : K}

private theorem smul_tmul_of_comul_add {n : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ a₂ b₂ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂) (m : M) (w : N) :
    a • BialgebraModule.tmul K (UqSl K q n) m w =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • m) (b₁ • w) +
      BialgebraModule.tmul K (UqSl K q n) (a₂ • m) (b₂ • w) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, map_add, BialgebraModule.tensorPairAction_tmul]

private theorem fundVec_eq_symm_basisVec' {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    fundVec (hq := hq) S = (fundObjEquiv hq n k).symm (QExtMod.basisVec S) := by
  apply (fundObjEquiv hq n k).injective
  rw [fundObjEquiv_fundVec, LinearEquiv.apply_symm_apply]

private theorem eqToIso_fundObj_apply' {hq : q - q⁻¹ ≠ 0} {n a b : ℕ} (h : a = b)
    (S : SubsetCard n a) :
    (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec S) =
      fundVec (hq := hq) ⟨S.1, S.2.trans h⟩ := by
  subst h; rfl

private theorem smul_tensorHom' {n : ℕ}
    {X Y Z W : FiniteHopfModuleCat K (UqSl K q n)} (c : K) (f : X ⟶ Y) (g : Z ⟶ W) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]

private theorem tensorHom_smul' {n : ℕ}
    {X Y Z W : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ Y) (c : K) (g : Z ⟶ W) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]

private theorem subsetCard_one_eq_singleton' {n : ℕ} (S : SubsetCard n 1) :
    ∃ a : Fin n, S = ⟨{a}, Finset.card_singleton a⟩ := by
  rcases Finset.card_eq_one.mp S.2 with ⟨a, ha⟩
  exact ⟨a, Subtype.ext ha⟩

private theorem quantumBinomial_one_add_ne_zero (hq : IsGenericQuantumParameter q) (k : ℕ) :
    quantumBinomial q (1 + k) k ≠ 0 := by
  have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [h1, ← quantumBinomial_symm q (Nat.le_succ k)]
  have h2 : k + 1 - k = 1 := by omega
  rw [h2, quantumBinomial_one_right hq.sub_inv_ne_zero]
  exact quantumInteger_ne_zero hq (by omega)

private theorem unitor_swap_of_unit_iso {n : ℕ}
    {A B : FiniteHopfModuleCat K (UqSl K q n)} (f : A ≅ 𝟙_ _) (g : B ≅ 𝟙_ _) :
    (A ◁ g.hom) ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ (g.inv ▷ A) =
      (f.hom ▷ B) ≫ (λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ f.inv) := by
  have hL : (ρ_ A).hom ≫ (λ_ A).inv = (f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv) := by
    calc (ρ_ A).hom ≫ (λ_ A).inv
        = (ρ_ A).hom ≫ (f.hom ≫ f.inv) ≫ (λ_ A).inv := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = ((ρ_ A).hom ≫ f.hom) ≫ (f.inv ≫ (λ_ A).inv) := by simp only [Category.assoc]
      _ = ((f.hom ▷ 𝟙_ _) ≫ (ρ_ (𝟙_ _)).hom) ≫ ((λ_ (𝟙_ _)).inv ≫ (𝟙_ _ ◁ f.inv)) := by
            rw [rightUnitor_naturality, leftUnitor_inv_naturality]
      _ = (f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv) := by monoidal
  have hR : (λ_ B).hom ≫ (ρ_ B).inv = (𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _) := by
    calc (λ_ B).hom ≫ (ρ_ B).inv
        = (λ_ B).hom ≫ (g.hom ≫ g.inv) ≫ (ρ_ B).inv := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = ((λ_ B).hom ≫ g.hom) ≫ (g.inv ≫ (ρ_ B).inv) := by simp only [Category.assoc]
      _ = ((𝟙_ _ ◁ g.hom) ≫ (λ_ (𝟙_ _)).hom) ≫ ((ρ_ (𝟙_ _)).inv ≫ (g.inv ▷ 𝟙_ _)) := by
            rw [leftUnitor_naturality, rightUnitor_inv_naturality]
      _ = (𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _) := by monoidal
  rw [← Category.assoc (ρ_ A).hom, hL, ← Category.assoc (λ_ B).hom, hR]
  have hw1 := MonoidalCategory.whisker_exchange f.hom g.hom
  have hw2 := MonoidalCategory.whisker_exchange g.inv f.inv
  calc (A ◁ g.hom) ≫ ((f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv)) ≫ (g.inv ▷ A)
      = ((A ◁ g.hom) ≫ (f.hom ▷ 𝟙_ _)) ≫ ((𝟙_ _ ◁ f.inv) ≫ (g.inv ▷ A)) := by
          simp only [Category.assoc]
    _ = ((f.hom ▷ B) ≫ (𝟙_ _ ◁ g.hom)) ≫ ((g.inv ▷ 𝟙_ _) ≫ (B ◁ f.inv)) := by
          rw [← hw1, hw2]
    _ = (f.hom ▷ B) ≫ ((𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _)) ≫ (B ◁ f.inv) := by
          simp only [Category.assoc]

/-- Key induction for top-strand compatibility: braiding $e_0$ past $\iota_m(e_S)$ multiplies by
$v^{-m} q$ if $0 \in S$ and $v^{-m}$ if $0 \notin S$. -/
private theorem ybBraidOne_zero_qExtToTensor (hq : q - q⁻¹ ≠ 0) (v : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (S : SubsetCard n m),
      (ybBraidOne (jimboRIso hq v n) m).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec ⟨0, hn⟩)
          ((qExtToTensor hq n m).hom.hom (fundVec S))) =
      ((v⁻¹ : K) ^ m * (if (⟨0, hn⟩ : Fin n) ∈ S.1 then q else 1)) •
        BialgebraModule.tmul K (UqSl K q n)
          ((qExtToTensor hq n m).hom.hom (fundVec S)) (fundOneVec ⟨0, hn⟩)
  | 0, S => by
    have h0 : (⟨0, hn⟩ : Fin n) ∉ S.1 := by
      rw [card_eq_zero.mp S.2]; exact notMem_empty _
    rw [ybBraidOne_zero]
    simp only [pow_zero, h0, ↓reduceIte, mul_one, one_smul, Iso.trans_hom, Iso.symm_hom]
    rw [hom_hom_comp_apply]
    have ha : (qExtToTensor hq n 0).hom.hom (fundVec S) =
        (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
      rw [qExtToTensor_zero, fundVec_eq_symm_basisVec']
      exact fundObjZeroIso_hom_apply hq n S
    rw [ha]
    erw [FiniteHopfModuleCat.rightUnitor_hom_tmul, FiniteHopfModuleCat.leftUnitor_inv_apply]
    rw [LinearEquiv.apply_symm_apply, one_smul]
    rfl
  | m + 1, S => by
    let V := fundObj hq n 1
    let R := jimboRIso hq v n
    let e0 : V := fundOneVec ⟨0, hn⟩
    have hqext : (qExtToTensor hq n (m + 1)).hom.hom (fundVec S) =
        ((-1 : K) ^ (1 * m)) • ∑ T ∈ (powersetCard 1 S.1).attach,
          ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              ((qExtToTensor hq n m).hom.hom (fundVec (hq := hq) ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩)) := by
      rw [qExtToTensor_succ]
      rw [hom_hom_comp_apply, hom_hom_comp_apply,
        eqToIso_fundObj_apply' (hq := hq) (Nat.add_comm m 1) S,
        qExtComul_fundVec, hom_hom_tensor_smul, map_sum]
      congr 1
      refine sum_congr rfl fun T _ ↦ ?_
      rw [hom_hom_tensor_smul]
      erw [FiniteHopfModuleCat.whiskerLeft_tmul]
      rfl
    rw [hqext]
    erw [BialgebraModule.tmul_smul, ← BialgebraModule.smul_tmul']
    rw [hom_hom_tensor_smul, BialgebraModule.tmul_sum, map_sum, BialgebraModule.sum_tmul,
      smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, ← BialgebraModule.smul_tmul', smul_comm]
    congr 1
    rcases card_eq_one.mp (mem_powersetCard.mp T.2).2 with ⟨x, hx⟩
    let S' : SubsetCard n m := ⟨S.1 \ T.1, by
      have h := mem_powersetCard.mp T.2
      rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩
    have hTx : fundVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩ = fundOneVec x := by
      rw [fundOneVec_def]; exact congrArg fundVec (Subtype.ext hx)
    rw [hTx]
    have hstep :
        (ybBraidOne R (m + 1)).hom.hom.hom
          (BialgebraModule.tmul K (UqSl K q n) e0
            (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x)
              ((qExtToTensor hq n m).hom.hom (fundVec S')))) =
        ((v⁻¹ : K) ^ (m + 1) * (if (⟨0, hn⟩ : Fin n) ∈ S.1 then q else 1)) •
          BialgebraModule.tmul K (UqSl K q n)
            (BialgebraModule.tmul K (UqSl K q n) (fundOneVec (hq := hq) x)
              ((qExtToTensor hq n m).hom.hom (fundVec S'))) e0 := by
      rw [ybBraidOne_succ]
      simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom]
      rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply,
        FiniteHopfModuleCat.associator_inv_tmul]
      erw [FiniteHopfModuleCat.whiskerRight_tmul]
      have hR0 : R.hom.hom.hom (BialgebraModule.tmul K (UqSl K q n) e0 (fundOneVec x)) =
          ((v⁻¹ : K) * (if (⟨0, hn⟩ : Fin n) = x then q else 1)) •
            BialgebraModule.tmul K (UqSl K q n) (fundOneVec x) e0 := by
        rw [show R.hom = (v⁻¹ : K) • heckeR hq n by rw [jimboRIso_hom hq v n, jimboR_def hq v n]]
        have hdef : ((v⁻¹ : K) • heckeR hq n).hom.hom
            (BialgebraModule.tmul K (UqSl K q n) e0 (fundOneVec x)) =
            (v⁻¹ : K) • (heckeR hq n).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) e0 (fundOneVec x)) := rfl
        rw [hdef, heckeR_tmul_basis hq ⟨0, hn⟩ x]
        by_cases hx0 : (⟨0, hn⟩ : Fin n) = x
        · subst hx0
          simp only [↓reduceIte]
          erw [smul_smul]; rfl
        · have hlt : (⟨0, hn⟩ : Fin n) < x :=
            lt_of_le_of_ne (Nat.zero_le x.1) hx0
          simp only [hx0, hlt, ↓reduceIte, mul_one]; rfl
      rw [hR0]
      erw [← BialgebraModule.smul_tmul', hom_hom_smul, hom_hom_smul, hom_hom_smul]
      erw [FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
      rw [ybBraidOne_zero_qExtToTensor hq v hn m S']
      erw [BialgebraModule.tmul_smul, hom_hom_smul]
      erw [FiniteHopfModuleCat.associator_inv_tmul, smul_smul]
      have hxS : x ∈ S.1 := (mem_powersetCard.mp T.2).1 (hx ▸ mem_singleton_self x)
      have hcond :
          (v⁻¹ : K) * (if (⟨0, hn⟩ : Fin n) = x then q else 1) *
            ((v⁻¹ : K) ^ m * (if (⟨0, hn⟩ : Fin n) ∈ S'.1 then q else 1)) =
          (v⁻¹ : K) ^ (m + 1) * (if (⟨0, hn⟩ : Fin n) ∈ S.1 then q else 1) := by
        by_cases hx0 : (⟨0, hn⟩ : Fin n) = x
        · subst hx0
          have h0S' : (⟨0, hn⟩ : Fin n) ∉ S'.1 := by
            simp only [S', mem_sdiff, hx, mem_singleton, not_true_eq_false, and_false,
              not_false_eq_true]
          simp only [hxS, h0S', ↓reduceIte, pow_succ]
          ring
        · have hiff : (⟨0, hn⟩ : Fin n) ∈ S'.1 ↔ (⟨0, hn⟩ : Fin n) ∈ S.1 := by
            simp only [S', mem_sdiff, hx, mem_singleton, hx0, not_false_eq_true, and_true]
          by_cases h0S : (⟨0, hn⟩ : Fin n) ∈ S.1
          · simp only [hx0, hiff, h0S, ↓reduceIte, pow_succ]; ring
          · simp only [hx0, hiff, h0S, ↓reduceIte, pow_succ]; ring
      rw [hcond]; rfl
    exact hstep

/-- Mirror induction for top-strand compatibility: braiding $\iota_m(e_S)$ past $e_{n-1}$ multiplies
by $v^{-m} q$ if $n - 1 \in S$ and $v^{-m}$ if $n - 1 \notin S$. -/
private theorem ybBraid_last_qExtToTensor (hq : q - q⁻¹ ≠ 0) (v : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (S : SubsetCard n m),
      (ybBraid (jimboRIso hq v n) m 1).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n)
          ((qExtToTensor hq n m).hom.hom (fundVec S))
          ((ρ_ (fundObj hq n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))) =
      ((v⁻¹ : K) ^ m * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S.1 then q else 1)) •
        BialgebraModule.tmul K (UqSl K q n)
          ((ρ_ (fundObj hq n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))
          ((qExtToTensor hq n m).hom.hom (fundVec S))
  | 0, S => by
    have h0 : (⟨n - 1, by omega⟩ : Fin n) ∉ S.1 := by
      rw [card_eq_zero.mp S.2]; exact notMem_empty _
    rw [ybBraid_zero]
    simp only [pow_zero, h0, ↓reduceIte, mul_one, one_smul, Iso.trans_hom, Iso.symm_hom]
    rw [hom_hom_comp_apply]
    have ha : (qExtToTensor hq n 0).hom.hom (fundVec S) =
        (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
      rw [qExtToTensor_zero, fundVec_eq_symm_basisVec']
      exact fundObjZeroIso_hom_apply hq n S
    rw [ha]
    erw [FiniteHopfModuleCat.leftUnitor_hom_tmul, FiniteHopfModuleCat.rightUnitor_inv_apply]
    rw [LinearEquiv.apply_symm_apply, one_smul]
    rfl
  | m + 1, S => by
    let V := fundObj hq n 1
    let R := jimboRIso hq v n
    let eLast : V := fundOneVec ⟨n - 1, by omega⟩
    have hqext : (qExtToTensor hq n (m + 1)).hom.hom (fundVec S) =
        ((-1 : K) ^ (1 * m)) • ∑ T ∈ (powersetCard 1 S.1).attach,
          ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              ((qExtToTensor hq n m).hom.hom (fundVec (hq := hq) ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩)) := by
      rw [qExtToTensor_succ]
      rw [hom_hom_comp_apply, hom_hom_comp_apply,
        eqToIso_fundObj_apply' (hq := hq) (Nat.add_comm m 1) S,
        qExtComul_fundVec, hom_hom_tensor_smul, map_sum]
      congr 1
      refine sum_congr rfl fun T _ ↦ ?_
      rw [hom_hom_tensor_smul]
      erw [FiniteHopfModuleCat.whiskerLeft_tmul]
      rfl
    rw [hqext]
    erw [← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul]
    rw [hom_hom_tensor_smul, BialgebraModule.sum_tmul, map_sum, BialgebraModule.tmul_sum,
      smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    erw [← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul]
    rw [hom_hom_tensor_smul, smul_comm]
    congr 1
    rcases card_eq_one.mp (mem_powersetCard.mp T.2).2 with ⟨x, hx⟩
    let S' : SubsetCard n m := ⟨S.1 \ T.1, by
      have h := mem_powersetCard.mp T.2
      rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩
    have hTx : fundVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩ = fundOneVec x := by
      rw [fundOneVec_def]; exact congrArg fundVec (Subtype.ext hx)
    rw [hTx]
    have hstep :
        (ybBraid R (m + 1) 1).hom.hom.hom
          (BialgebraModule.tmul K (UqSl K q n)
            (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x)
              ((qExtToTensor hq n m).hom.hom (fundVec S')))
            ((ρ_ V).inv.hom.hom eLast)) =
        ((v⁻¹ : K) ^ (m + 1) * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S.1 then q else 1)) •
          BialgebraModule.tmul K (UqSl K q n)
            ((ρ_ V).inv.hom.hom eLast)
            (BialgebraModule.tmul K (UqSl K q n) (fundOneVec (hq := hq) x)
              ((qExtToTensor hq n m).hom.hom (fundVec S'))) := by
      rw [ybBraid_succ]
      simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom]
      rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply,
        FiniteHopfModuleCat.associator_hom_tmul]
      erw [FiniteHopfModuleCat.whiskerLeft_tmul]
      rw [ybBraid_last_qExtToTensor hq v hn m S']
      erw [BialgebraModule.tmul_smul, hom_hom_smul, hom_hom_smul, hom_hom_smul]
      erw [FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
      have hB1 : (ybBraidOne R 1).hom =
          (V ◁ (ρ_ V).hom) ≫ R.hom ≫ ((ρ_ V).inv ▷ V) := by
        rw [ybBraidOne_succ, ybBraidOne_zero]
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
          tensorHom_id, id_tensorHom]
        monoidal
      have hRx : (ybBraidOne R 1).hom.hom.hom
          (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x) ((ρ_ V).inv.hom.hom eLast)) =
          ((v⁻¹ : K) * (if x = ⟨n - 1, by omega⟩ then q else 1)) •
            BialgebraModule.tmul K (UqSl K q n) ((ρ_ V).inv.hom.hom eLast) (fundOneVec x) := by
        rw [hB1, hom_hom_comp_apply, hom_hom_comp_apply]
        erw [FiniteHopfModuleCat.whiskerLeft_tmul]
        have hrr : (ρ_ V).hom.hom.hom ((ρ_ V).inv.hom.hom eLast) = eLast := by
          rw [← hom_hom_comp_apply, Iso.inv_hom_id, hom_hom_id_apply]
        rw [hrr]
        have hRdef : R.hom.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x) eLast) =
            (v⁻¹ : K) • (heckeR hq n).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x) eLast) := by
          rw [show R.hom = (v⁻¹ : K) • heckeR hq n by rw [jimboRIso_hom hq v n, jimboR_def hq v n]]
          rfl
        rw [hRdef, heckeR_tmul_basis hq x ⟨n - 1, by omega⟩]
        by_cases hxl : x = ⟨n - 1, by omega⟩
        · subst hxl
          simp only [↓reduceIte]
          erw [smul_smul, hom_hom_smul, FiniteHopfModuleCat.whiskerRight_tmul]
          rfl
        · have hlt : x < ⟨n - 1, by omega⟩ :=
            lt_of_le_of_ne (show x.1 ≤ n - 1 by have := x.2; omega) hxl
          simp only [hxl, hlt, ↓reduceIte, mul_one]
          erw [hom_hom_smul, FiniteHopfModuleCat.whiskerRight_tmul]
          rfl
      rw [hRx]
      erw [← BialgebraModule.smul_tmul']
      rw [hom_hom_tensor_smul]
      erw [FiniteHopfModuleCat.associator_hom_tmul, smul_smul]
      have hxS : x ∈ S.1 := (mem_powersetCard.mp T.2).1 (hx ▸ mem_singleton_self x)
      have hcond :
          (v⁻¹ : K) ^ m * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S'.1 then q else 1) *
            ((v⁻¹ : K) * (if x = ⟨n - 1, by omega⟩ then q else 1)) =
          (v⁻¹ : K) ^ (m + 1) * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S.1 then q else 1) := by
        by_cases hxl : x = ⟨n - 1, by omega⟩
        · subst hxl
          have hlS' : (⟨n - 1, by omega⟩ : Fin n) ∉ S'.1 := by
            simp only [S', mem_sdiff, hx, mem_singleton, not_true_eq_false, and_false,
              not_false_eq_true]
          simp only [hxS, hlS', ↓reduceIte, pow_succ]
          ring
        · have hiff :
              (⟨n - 1, by omega⟩ : Fin n) ∈ S'.1 ↔ (⟨n - 1, by omega⟩ : Fin n) ∈ S.1 := by
            simp only [S', mem_sdiff, hx, mem_singleton, Ne.symm hxl, not_false_eq_true, and_true]
          by_cases h0S : (⟨n - 1, by omega⟩ : Fin n) ∈ S.1
          · simp only [hxl, hiff, h0S, ↓reduceIte, pow_succ]; ring
          · simp only [hxl, hiff, h0S, ↓reduceIte, pow_succ]; ring
      rw [hcond]; rfl
    exact hstep

/-- Top-strand compatibility on the right for $k = 1$: when $v^n = q$, braiding $\mathbb{C}_q^n$
past $\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ is the trivial unitor isomorphism. -/
theorem fundBraid_one_top (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    (fundBraid hq v n 1 n).hom =
      (fundObj hq.sub_inv_ne_zero n 1 ◁ (fundObjTopIso hq.sub_inv_ne_zero n).hom) ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n 1)).hom ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n 1)).inv ≫
        ((fundObjTopIso hq.sub_inv_ne_zero n).inv ▷ fundObj hq.sub_inv_ne_zero n 1) := by
  let hq' := hq.sub_inv_ne_zero
  let V := fundObj hq' n 1
  let R := jimboRIso hq' v n
  let univS : SubsetCard n n := ⟨univ, by rw [card_univ, Fintype.card_fin]⟩
  have huniq : ∀ S : SubsetCard n n, S = univS := fun S ↦
    Subtype.ext (Finset.eq_univ_of_card S.1 (S.2.trans (Fintype.card_fin n).symm))
  have htop_val : (fundObjTopIso hq' n).hom.hom.hom (fundVec univS) =
      (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
    rw [fundVec_eq_symm_basisVec']; exact fundObjTopIso_hom_apply hq' n univS
  refine tensor_hom_ext_tmul fun x y ↦ ?_
  have hy_decomp : y = (BialgebraModule.trivialEquiv K (UqSl K q n)
      ((fundObjTopIso hq' n).hom.hom.hom y)) • fundVec univS := by
    obtain ⟨c, hc⟩ : ∃ c : K, y = c • fundVec univS := by
      have h1 := fundObj_basis_decomp (hq := hq') y
      rw [sum_eq_single_of_mem univS (mem_univ _) (fun S _ hne ↦ absurd (huniq S) hne)] at h1
      exact ⟨_, h1⟩
    rw [hc, hom_hom_smul, htop_val, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hy_decomp]
  erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [fundObj_basis_decomp (hq := hq') x, BialgebraModule.sum_tmul, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rcases subsetCard_one_eq_singleton' S with ⟨a, rfl⟩
  rw [← fundOneVec_def]
  have hRHS_val : ∀ b : Fin n,
      (((V ◁ (fundObjTopIso hq' n).hom) ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫
          ((fundObjTopIso hq' n).inv ▷ V)).hom.hom)
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundVec univS)) =
      BialgebraModule.tmul K (UqSl K q n) (fundVec univS) (fundOneVec b) := fun b ↦ by
    rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [htop_val]
    erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
    rw [LinearEquiv.apply_symm_apply, one_smul]
    erw [FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.whiskerRight_tmul,
      fundObjTopIso_inv_apply]
    rw [← fundVec_eq_symm_basisVec']
  have hall : ∀ (j : ℕ) (hj : j < n),
      (fundBraid hq v n 1 n).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec ⟨j, hj⟩) (fundVec univS)) =
      BialgebraModule.tmul K (UqSl K q n) (fundVec univS) (fundOneVec ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hn
      have hfn : quantumFactorial q n ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq n
      have h1 :
          (qExtToTensor hq' n n ⊗ₘ qExtToTensor hq' n 1).hom.hom
            ((fundBraid hq v n 1 n).hom.hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundOneVec ⟨0, hn⟩) (fundVec univS))) =
          (qExtToTensor hq' n n ⊗ₘ qExtToTensor hq' n 1).hom.hom
            (BialgebraModule.tmul K (UqSl K q n) (fundVec univS) (fundOneVec ⟨0, hn⟩)) := by
        rw [← hom_hom_comp_apply, ← qExtToTensor_comp_ybBraid hq v n 1 n, hom_hom_comp_apply]
        erw [FiniteHopfModuleCat.tensorHom_tmul]
        have hyb1 : (ybBraid R 1 n).hom =
            ((ρ_ V).hom ▷ monTensPow V n) ≫ (ybBraidOne R n).hom ≫
              (monTensPow V n ◁ (ρ_ V).inv) := by
          rw [ybBraid_succ, ybBraid_zero]
          simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
            tensorHom_id, id_tensorHom]
          monoidal
        rw [hyb1, qExtToTensor_one, hom_hom_comp_apply, hom_hom_comp_apply]
        erw [FiniteHopfModuleCat.whiskerRight_tmul]
        have hrr : (ρ_ V).hom.hom.hom ((ρ_ V).inv.hom.hom (fundOneVec ⟨0, hn⟩)) =
            fundOneVec ⟨0, hn⟩ := by
          rw [← hom_hom_comp_apply, Iso.inv_hom_id, hom_hom_id_apply]
        rw [hrr, ybBraidOne_zero_qExtToTensor hq' v hn n univS]
        have h0u : (⟨0, hn⟩ : Fin n) ∈ univS.1 := mem_univ _
        have hsc : (v⁻¹ : K) ^ n * q = 1 := by
          rw [← hv, inv_pow, inv_mul_cancel₀ (pow_ne_zero n v.ne_zero)]
        simp only [h0u, ↓reduceIte, hsc, one_smul]
        erw [FiniteHopfModuleCat.whiskerLeft_tmul, FiniteHopfModuleCat.tensorHom_tmul]
      have h2 := congrArg (tensorToQExt hq' n n ⊗ₘ tensorToQExt hq' n 1).hom.hom h1
      rw [← hom_hom_comp_apply (f := qExtToTensor hq' n n ⊗ₘ qExtToTensor hq' n 1),
        ← hom_hom_comp_apply (f := qExtToTensor hq' n n ⊗ₘ qExtToTensor hq' n 1),
        MonoidalCategory.tensorHom_comp_tensorHom,
        qExtToTensor_comp_tensorToQExt hq' n n, qExtToTensor_comp_tensorToQExt hq' n 1] at h2
      have hf1 : quantumFactorial q 1 = 1 := by simp [quantumFactorial_def, hq']
      rw [hf1, one_smul, smul_tensorHom', MonoidalCategory.id_tensorHom_id] at h2
      have h2' : quantumFactorial q n •
            (fundBraid hq v n 1 n).hom.hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundOneVec ⟨0, hn⟩) (fundVec univS)) =
          quantumFactorial q n •
            BialgebraModule.tmul K (UqSl K q n) (fundVec univS) (fundOneVec ⟨0, hn⟩) := h2
      have h3 := congrArg ((quantumFactorial q n)⁻¹ • ·) h2'
      erw [smul_smul, smul_smul] at h3
      rw [inv_mul_cancel₀ hfn, one_smul, one_smul] at h3
      exact h3
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have hF_step : ∀ (x : Fin n) (hx : x.1 = j),
          ckmF q (⟨j, by omega⟩ : Fin (n - 1)) • fundOneVec (hq := hq') x =
            fundOneVec ⟨j + 1, hj⟩ := by
        intro x hx
        apply (fundObjEquiv hq' n 1).injective
        rw [map_smul, fundOneVec_def, fundOneVec_def, fundObjEquiv_fundVec, fundObjEquiv_fundVec,
          QExtMod.ckmF_smul_basisVec]
        have hmem : (⟨j, by omega⟩ : Fin n) ∈ ({x} : Finset (Fin n)) ∧
            (⟨j + 1, by omega⟩ : Fin n) ∉ ({x} : Finset (Fin n)) := by
          simp [Fin.ext_iff, hx]
        split_ifs with h
        · congr 1; apply Subtype.ext
          ext y
          simp only [swapElem_mem_iff, mem_singleton, ne_eq, Fin.ext_iff]
          constructor <;> (intro hy; omega)
        · exact absurd hmem h
      have hF_univ : ckmF q (⟨j, by omega⟩ : Fin (n - 1)) • fundVec (hq := hq') univS = 0 := by
        apply (fundObjEquiv hq' n n).injective
        rw [map_smul, map_zero, fundObjEquiv_fundVec, QExtMod.ckmF_smul_basisVec]
        simp [univS]
      have hKinv_univ : ckmKInv q (⟨j, by omega⟩ : Fin (n - 1)) • fundVec (hq := hq') univS =
          fundVec (hq := hq') univS := by
        apply (fundObjEquiv hq' n n).injective
        rw [map_smul, fundObjEquiv_fundVec, QExtMod.ckmKInv_smul_basisVec]
        simp [univS, qExtKWeight]
      have hsm_L : ckmF q (⟨j, by omega⟩ : Fin (n - 1)) •
          BialgebraModule.tmul K (UqSl K q n) (fundOneVec (hq := hq') ⟨j, hj'⟩)
            (fundVec (hq := hq') univS) =
          BialgebraModule.tmul K (UqSl K q n) (fundOneVec (hq := hq') ⟨j + 1, hj⟩)
            (fundVec (hq := hq') univS) := by
        rw [smul_tmul_of_comul_add (comul_ckmF q (⟨j, by omega⟩ : Fin (n - 1))),
          hF_step ⟨j, hj'⟩ rfl, one_smul, hF_univ, BialgebraModule.tmul_zero, add_zero]
      have hsm_R : ckmF q (⟨j, by omega⟩ : Fin (n - 1)) •
          BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq') univS)
            (fundOneVec (hq := hq') ⟨j, hj'⟩) =
          BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq') univS)
            (fundOneVec (hq := hq') ⟨j + 1, hj⟩) := by
        rw [smul_tmul_of_comul_add (comul_ckmF q (⟨j, by omega⟩ : Fin (n - 1))),
          hF_univ, BialgebraModule.zero_tmul, zero_add, hKinv_univ, hF_step ⟨j, hj'⟩ rfl]
      rw [← hsm_L, (fundBraid hq v n 1 n).hom.hom.hom.map_smul, ih hj', hsm_R]
  rw [hRHS_val a, hall a.1 a.2]

/-- Top-strand compatibility on the left for $l = 1$: when $v^n = q$, braiding
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past $\mathbb{C}_q^n$ is the trivial unitor. -/
theorem fundBraid_top_one (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    (fundBraid hq v n n 1).hom =
      ((fundObjTopIso hq.sub_inv_ne_zero n).hom ▷ fundObj hq.sub_inv_ne_zero n 1) ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n 1)).hom ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n 1)).inv ≫
        (fundObj hq.sub_inv_ne_zero n 1 ◁ (fundObjTopIso hq.sub_inv_ne_zero n).inv) := by
  let hq' := hq.sub_inv_ne_zero
  let V := fundObj hq' n 1
  let univS : SubsetCard n n := ⟨univ, by rw [card_univ, Fintype.card_fin]⟩
  have huniq : ∀ S : SubsetCard n n, S = univS := fun S ↦
    Subtype.ext (Finset.eq_univ_of_card S.1 (S.2.trans (Fintype.card_fin n).symm))
  have htop_val : (fundObjTopIso hq' n).hom.hom.hom (fundVec univS) =
      (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1 := by
    rw [fundVec_eq_symm_basisVec']; exact fundObjTopIso_hom_apply hq' n univS
  refine tensor_hom_ext_tmul fun y x ↦ ?_
  have hy_decomp : y = (BialgebraModule.trivialEquiv K (UqSl K q n)
      ((fundObjTopIso hq' n).hom.hom.hom y)) • fundVec univS := by
    obtain ⟨c, hc⟩ : ∃ c : K, y = c • fundVec univS := by
      have h1 := fundObj_basis_decomp (hq := hq') y
      rw [sum_eq_single_of_mem univS (mem_univ _) (fun S _ hne ↦ absurd (huniq S) hne)] at h1
      exact ⟨_, h1⟩
    rw [hc, hom_hom_smul, htop_val, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [hy_decomp]
  erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [fundObj_basis_decomp (hq := hq') x, BialgebraModule.tmul_sum, map_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rcases subsetCard_one_eq_singleton' S with ⟨a, rfl⟩
  rw [← fundOneVec_def]
  have hRHS_val : ∀ b : Fin n,
      ((((fundObjTopIso hq' n).hom ▷ V) ≫ (λ_ V).hom ≫ (ρ_ V).inv ≫
          (V ◁ (fundObjTopIso hq' n).inv)).hom.hom)
        (BialgebraModule.tmul K (UqSl K q n) (fundVec univS) (fundOneVec b)) =
      BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundVec univS) := fun b ↦ by
    rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.whiskerRight_tmul]
    rw [htop_val]
    erw [FiniteHopfModuleCat.leftUnitor_hom_tmul]
    rw [LinearEquiv.apply_symm_apply, one_smul]
    erw [FiniteHopfModuleCat.rightUnitor_inv_apply, FiniteHopfModuleCat.whiskerLeft_tmul,
      fundObjTopIso_inv_apply]
    rw [← fundVec_eq_symm_basisVec']
  have hall : ∀ (d : ℕ) (hd : d < n),
      (fundBraid hq v n n 1).hom.hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundVec univS)
          (fundOneVec ⟨n - 1 - d, by omega⟩)) =
      BialgebraModule.tmul K (UqSl K q n)
        (fundOneVec ⟨n - 1 - d, by omega⟩) (fundVec univS) := by
    intro d
    induction d with
    | zero =>
      intro hn
      have hfn : quantumFactorial q n ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq n
      have h1 :
          (qExtToTensor hq' n 1 ⊗ₘ qExtToTensor hq' n n).hom.hom
            ((fundBraid hq v n n 1).hom.hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec univS)
                (fundOneVec ⟨n - 1 - 0, by omega⟩))) =
          (qExtToTensor hq' n 1 ⊗ₘ qExtToTensor hq' n n).hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              (fundOneVec ⟨n - 1 - 0, by omega⟩) (fundVec univS)) := by
        rw [← hom_hom_comp_apply, ← qExtToTensor_comp_ybBraid hq v n n 1, hom_hom_comp_apply]
        erw [FiniteHopfModuleCat.tensorHom_tmul]
        rw [qExtToTensor_one]
        simp only [Nat.sub_zero]
        rw [ybBraid_last_qExtToTensor hq' v hn n univS]
        have hlu : (⟨n - 1, by omega⟩ : Fin n) ∈ univS.1 := mem_univ _
        have hsc : (v⁻¹ : K) ^ n * q = 1 := by
          rw [← hv, inv_pow, inv_mul_cancel₀ (pow_ne_zero n v.ne_zero)]
        simp only [hlu, ↓reduceIte, hsc, one_smul]
        erw [FiniteHopfModuleCat.tensorHom_tmul]
      have h2 := congrArg (tensorToQExt hq' n 1 ⊗ₘ tensorToQExt hq' n n).hom.hom h1
      rw [← hom_hom_comp_apply (f := qExtToTensor hq' n 1 ⊗ₘ qExtToTensor hq' n n),
        ← hom_hom_comp_apply (f := qExtToTensor hq' n 1 ⊗ₘ qExtToTensor hq' n n),
        MonoidalCategory.tensorHom_comp_tensorHom,
        qExtToTensor_comp_tensorToQExt hq' n 1, qExtToTensor_comp_tensorToQExt hq' n n] at h2
      have hf1 : quantumFactorial q 1 = 1 := by simp [quantumFactorial_def, hq']
      rw [hf1, one_smul, tensorHom_smul', MonoidalCategory.id_tensorHom_id] at h2
      have h2' : quantumFactorial q n •
            (fundBraid hq v n n 1).hom.hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec univS)
                (fundOneVec ⟨n - 1 - 0, by omega⟩)) =
          quantumFactorial q n •
            BialgebraModule.tmul K (UqSl K q n)
              (fundOneVec ⟨n - 1 - 0, by omega⟩) (fundVec univS) := h2
      have h3 := congrArg ((quantumFactorial q n)⁻¹ • ·) h2'
      erw [smul_smul, smul_smul] at h3
      rw [inv_mul_cancel₀ hfn, one_smul, one_smul] at h3
      exact h3
    | succ d ih =>
      intro hd
      have hd' : d < n := by omega
      let j : ℕ := n - 1 - (d + 1)
      have hj_lt : j < n - 1 := by omega
      have hE_step :
          ckmE q ⟨j, hj_lt⟩ • fundOneVec (hq := hq') (⟨n - 1 - d, by omega⟩ : Fin n) =
            fundOneVec ⟨j, by omega⟩ := by
        apply (fundObjEquiv hq' n 1).injective
        rw [map_smul, fundOneVec_def, fundOneVec_def, fundObjEquiv_fundVec, fundObjEquiv_fundVec,
          QExtMod.ckmE_smul_basisVec]
        have hmem : (⟨j + 1, by omega⟩ : Fin n) ∈ ({⟨n - 1 - d, by omega⟩} : Finset (Fin n)) ∧
            (⟨j, by omega⟩ : Fin n) ∉ ({⟨n - 1 - d, by omega⟩} : Finset (Fin n)) := by
          simp [Fin.ext_iff, j]; omega
        split_ifs with h
        · congr 1; apply Subtype.ext
          ext y
          simp only [swapElem_mem_iff, mem_singleton, ne_eq, Fin.ext_iff]
          constructor <;> (intro hy; omega)
        · exact absurd hmem h
      have hE_univ : ckmE q ⟨j, hj_lt⟩ • fundVec (hq := hq') univS = 0 := by
        apply (fundObjEquiv hq' n n).injective
        rw [map_smul, map_zero, fundObjEquiv_fundVec, QExtMod.ckmE_smul_basisVec]
        simp [univS]
      have hK_univ : ckmK q ⟨j, hj_lt⟩ • fundVec (hq := hq') univS =
          fundVec (hq := hq') univS := by
        apply (fundObjEquiv hq' n n).injective
        rw [map_smul, fundObjEquiv_fundVec, QExtMod.ckmK_smul_basisVec]
        simp [univS, qExtKWeight]
      have hsm_L : ckmE q ⟨j, hj_lt⟩ •
          BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq') univS)
            (fundOneVec (hq := hq') (⟨n - 1 - d, by omega⟩ : Fin n)) =
          BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq') univS)
            (fundOneVec (hq := hq') (⟨j, by omega⟩ : Fin n)) := by
        rw [smul_tmul_of_comul_add (comul_ckmE q ⟨j, hj_lt⟩),
          hE_univ, BialgebraModule.zero_tmul, zero_add, one_smul, hE_step]
      have hsm_R : ckmE q ⟨j, hj_lt⟩ •
          BialgebraModule.tmul K (UqSl K q n)
            (fundOneVec (hq := hq') (⟨n - 1 - d, by omega⟩ : Fin n))
            (fundVec (hq := hq') univS) =
          BialgebraModule.tmul K (UqSl K q n)
            (fundOneVec (hq := hq') (⟨j, by omega⟩ : Fin n))
            (fundVec (hq := hq') univS) := by
        rw [smul_tmul_of_comul_add (comul_ckmE q ⟨j, hj_lt⟩),
          hE_step, hK_univ, hE_univ, BialgebraModule.tmul_zero, add_zero]
      rw [← hsm_L, (fundBraid hq v n n 1).hom.hom.hom.map_smul, ih hd', hsm_R]
  rw [hRHS_val a]
  have ha_eq : (⟨n - 1 - (n - 1 - a.1), by have := a.2; omega⟩ : Fin n) = a :=
    Fin.ext (by have := a.2; dsimp; omega)
  simpa only [ha_eq] using hall (n - 1 - a.1) (by have := a.2; omega)

/-- Top-strand compatibility on the left for arbitrary $l$: when $v^n = q$, braiding
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past $\bigwedge_q^l \mathbb{C}_q^n$ is trivial. -/
theorem fundBraid_top_left (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    ∀ l : ℕ, (fundBraid hq v n n l).hom =
      ((fundObjTopIso hq.sub_inv_ne_zero n).hom ▷ fundObj hq.sub_inv_ne_zero n l) ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n l)).hom ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n l)).inv ≫
        (fundObj hq.sub_inv_ne_zero n l ◁ (fundObjTopIso hq.sub_inv_ne_zero n).inv)
  | 0 => by
    rw [fundBraid_zero_right hq v n n]
    exact unitor_swap_of_unit_iso (fundObjTopIso hq.sub_inv_ne_zero n)
      (fundObjZeroIso hq.sub_inv_ne_zero n)
  | 1 => fundBraid_top_one hq hv
  | l + 1 => by
    let hq' := hq.sub_inv_ne_zero
    have ih := fundBraid_top_left hq hv l
    have h1 := fundBraid_top_one hq hv
    have hnat := fundBraid_natural_qExtMul_right hq v n n 1 l
    have hmul_epi : ∀ f g : fundObj hq' n n ⊗ fundObj hq' n (1 + l) ⟶
        fundObj hq' n (1 + l) ⊗ fundObj hq' n n,
        (fundObj hq' n n ◁ qExtMul hq' n 1 l) ≫ f =
        (fundObj hq' n n ◁ qExtMul hq' n 1 l) ≫ g → f = g := by
      intro f g h
      have h2 := congrArg ((fundObj hq' n n ◁ qExtComul hq' n 1 l) ≫ ·) h
      simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        qExtComul_comp_qExtMul hq' n 1 l, MonoidalLinear.whiskerLeft_smul,
        MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp] at h2
      have hqb := quantumBinomial_one_add_ne_zero hq l
      have h3 := congrArg ((quantumBinomial q (1 + l) l)⁻¹ • ·) h2
      simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3
    have h1l : (fundBraid hq v n n (1 + l)).hom =
        ((fundObjTopIso hq' n).hom ▷ fundObj hq' n (1 + l)) ≫
          (λ_ (fundObj hq' n (1 + l))).hom ≫
          (ρ_ (fundObj hq' n (1 + l))).inv ≫
          (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv) := by
      apply hmul_epi
      rw [hnat, h1, ih]
      have hw1 := MonoidalCategory.whisker_exchange (fundObjTopIso hq' n).hom (qExtMul hq' n 1 l)
      have hw2 := MonoidalCategory.whisker_exchange (qExtMul hq' n 1 l) (fundObjTopIso hq' n).inv
      have hL :
          (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n l)).inv ≫
            ((((fundObjTopIso hq' n).hom ▷ fundObj hq' n 1) ≫ (λ_ (fundObj hq' n 1)).hom ≫
              (ρ_ (fundObj hq' n 1)).inv ≫
              (fundObj hq' n 1 ◁ (fundObjTopIso hq' n).inv)) ▷ fundObj hq' n l) ≫
            (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n l)).hom ≫
            (fundObj hq' n 1 ◁ (((fundObjTopIso hq' n).hom ▷ fundObj hq' n l) ≫
              (λ_ (fundObj hq' n l)).hom ≫ (ρ_ (fundObj hq' n l)).inv ≫
              (fundObj hq' n l ◁ (fundObjTopIso hq' n).inv))) ≫
            (α_ (fundObj hq' n 1) (fundObj hq' n l) (fundObj hq' n n)).inv ≫
            (qExtMul hq' n 1 l ▷ fundObj hq' n n) =
          ((fundObjTopIso hq' n).hom ▷ (fundObj hq' n 1 ⊗ fundObj hq' n l)) ≫
            (λ_ (fundObj hq' n 1 ⊗ fundObj hq' n l)).hom ≫
            (ρ_ (fundObj hq' n 1 ⊗ fundObj hq' n l)).inv ≫
            ((qExtMul hq' n 1 l ▷ 𝟙_ _) ≫
              (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv)) := by
        have hmid :
            ((fundObj hq' n 1 ◁ (fundObjTopIso hq' n).inv) ▷ fundObj hq' n l) ≫
              (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n l)).hom ≫
              (fundObj hq' n 1 ◁ ((fundObjTopIso hq' n).hom ▷ fundObj hq' n l)) =
            (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n l)).hom := by
          rw [← Category.assoc, associator_naturality_middle, Category.assoc,
            ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight,
            Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
            Category.comp_id]
        calc _ = (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n l)).inv ≫
              (((fundObjTopIso hq' n).hom ▷ fundObj hq' n 1) ▷ fundObj hq' n l) ≫
              ((λ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n l) ≫
              ((ρ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n l) ≫
              (((fundObj hq' n 1 ◁ (fundObjTopIso hq' n).inv) ▷ fundObj hq' n l) ≫
                (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n l)).hom ≫
                (fundObj hq' n 1 ◁ ((fundObjTopIso hq' n).hom ▷ fundObj hq' n l))) ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n l)).hom) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n l)).inv) ≫
              (fundObj hq' n 1 ◁ (fundObj hq' n l ◁ (fundObjTopIso hq' n).inv)) ≫
              (α_ (fundObj hq' n 1) (fundObj hq' n l) (fundObj hq' n n)).inv ≫
              (qExtMul hq' n 1 l ▷ fundObj hq' n n) := by monoidal
          _ = (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n l)).inv ≫
              (((fundObjTopIso hq' n).hom ▷ fundObj hq' n 1) ▷ fundObj hq' n l) ≫
              ((λ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n l) ≫
              ((ρ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n l) ≫
              (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n l)).hom ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n l)).hom) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n l)).inv) ≫
              (α_ (fundObj hq' n 1) (fundObj hq' n l) (𝟙_ _)).inv ≫
              (((fundObj hq' n 1 ⊗ fundObj hq' n l) ◁ (fundObjTopIso hq' n).inv) ≫
                (qExtMul hq' n 1 l ▷ fundObj hq' n n)) := by
                rw [hmid]; monoidal
          _ = (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n l)).inv ≫
              (((fundObjTopIso hq' n).hom ▷ fundObj hq' n 1) ▷ fundObj hq' n l) ≫
              ((λ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n l) ≫
              ((ρ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n l) ≫
              (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n l)).hom ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n l)).hom) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n l)).inv) ≫
              (α_ (fundObj hq' n 1) (fundObj hq' n l) (𝟙_ _)).inv ≫
              ((qExtMul hq' n 1 l ▷ 𝟙_ _) ≫
                (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv)) := by rw [hw2]
          _ = _ := by monoidal
      rw [hL]
      calc ((fundObjTopIso hq' n).hom ▷ (fundObj hq' n 1 ⊗ fundObj hq' n l)) ≫
            (λ_ (fundObj hq' n 1 ⊗ fundObj hq' n l)).hom ≫
            (ρ_ (fundObj hq' n 1 ⊗ fundObj hq' n l)).inv ≫
            ((qExtMul hq' n 1 l ▷ 𝟙_ _) ≫
              (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv))
          = (((fundObjTopIso hq' n).hom ▷ (fundObj hq' n 1 ⊗ fundObj hq' n l)) ≫
              (𝟙_ _ ◁ qExtMul hq' n 1 l)) ≫
            (λ_ (fundObj hq' n (1 + l))).hom ≫
            (ρ_ (fundObj hq' n (1 + l))).inv ≫
            (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv) := by monoidal
        _ = ((fundObj hq' n n ◁ qExtMul hq' n 1 l) ≫
              ((fundObjTopIso hq' n).hom ▷ fundObj hq' n (1 + l))) ≫
            (λ_ (fundObj hq' n (1 + l))).hom ≫
            (ρ_ (fundObj hq' n (1 + l))).inv ≫
            (fundObj hq' n (1 + l) ◁ (fundObjTopIso hq' n).inv) := by rw [hw1]
        _ = _ := by simp only [Category.assoc]
    have htr : ∀ {a b : ℕ}, a = b →
        (fundBraid hq v n n a).hom =
          ((fundObjTopIso hq' n).hom ▷ fundObj hq' n a) ≫ (λ_ (fundObj hq' n a)).hom ≫
            (ρ_ (fundObj hq' n a)).inv ≫ (fundObj hq' n a ◁ (fundObjTopIso hq' n).inv) →
        (fundBraid hq v n n b).hom =
          ((fundObjTopIso hq' n).hom ▷ fundObj hq' n b) ≫ (λ_ (fundObj hq' n b)).hom ≫
            (ρ_ (fundObj hq' n b)).inv ≫ (fundObj hq' n b ◁ (fundObjTopIso hq' n).inv) := by
      intro a b hab h; subst hab; exact h
    exact htr (Nat.add_comm 1 l) h1l

/-- Top-strand compatibility on the right for arbitrary $k$: when $v^n = q$, braiding
$\bigwedge_q^k \mathbb{C}_q^n$ past $\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ is trivial. -/
theorem fundBraid_top_right (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    ∀ k : ℕ, (fundBraid hq v n k n).hom =
      (fundObj hq.sub_inv_ne_zero n k ◁ (fundObjTopIso hq.sub_inv_ne_zero n).hom) ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n k)).hom ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n k)).inv ≫
        ((fundObjTopIso hq.sub_inv_ne_zero n).inv ▷ fundObj hq.sub_inv_ne_zero n k)
  | 0 => by
    rw [fundBraid_zero_left hq v n n]
    exact (unitor_swap_of_unit_iso (fundObjZeroIso hq.sub_inv_ne_zero n)
      (fundObjTopIso hq.sub_inv_ne_zero n)).symm
  | 1 => fundBraid_one_top hq hv
  | k + 1 => by
    let hq' := hq.sub_inv_ne_zero
    have ih := fundBraid_top_right hq hv k
    have h1 := fundBraid_one_top hq hv
    have hnat := fundBraid_natural_qExtMul_left hq v n 1 k n
    have hmul_epi : ∀ f g : fundObj hq' n (1 + k) ⊗ fundObj hq' n n ⟶
        fundObj hq' n n ⊗ fundObj hq' n (1 + k),
        (qExtMul hq' n 1 k ▷ fundObj hq' n n) ≫ f =
        (qExtMul hq' n 1 k ▷ fundObj hq' n n) ≫ g → f = g := by
      intro f g h
      have h2 := congrArg ((qExtComul hq' n 1 k ▷ fundObj hq' n n) ≫ ·) h
      simp only [← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        qExtComul_comp_qExtMul hq' n 1 k, MonoidalLinear.smul_whiskerRight,
        MonoidalCategory.id_whiskerRight, Linear.smul_comp, Category.id_comp] at h2
      have hqb := quantumBinomial_one_add_ne_zero hq k
      have h3 := congrArg ((quantumBinomial q (1 + k) k)⁻¹ • ·) h2
      simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3
    have h1k : (fundBraid hq v n (1 + k) n).hom =
        (fundObj hq' n (1 + k) ◁ (fundObjTopIso hq' n).hom) ≫
          (ρ_ (fundObj hq' n (1 + k))).hom ≫
          (λ_ (fundObj hq' n (1 + k))).inv ≫
          ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k)) := by
      apply hmul_epi
      rw [hnat, h1, ih]
      have hw1 := MonoidalCategory.whisker_exchange (qExtMul hq' n 1 k) (fundObjTopIso hq' n).hom
      have hw2 := MonoidalCategory.whisker_exchange (fundObjTopIso hq' n).inv (qExtMul hq' n 1 k)
      have hmid :
          (fundObj hq' n 1 ◁ ((fundObjTopIso hq' n).inv ▷ fundObj hq' n k)) ≫
            (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n k)).inv ≫
            ((fundObj hq' n 1 ◁ (fundObjTopIso hq' n).hom) ▷ fundObj hq' n k) =
          (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n k)).inv := by
        rw [← associator_inv_naturality_middle, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
          MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have hL :
          (α_ (fundObj hq' n 1) (fundObj hq' n k) (fundObj hq' n n)).hom ≫
            (fundObj hq' n 1 ◁ ((fundObj hq' n k ◁ (fundObjTopIso hq' n).hom) ≫
              (ρ_ (fundObj hq' n k)).hom ≫ (λ_ (fundObj hq' n k)).inv ≫
              ((fundObjTopIso hq' n).inv ▷ fundObj hq' n k))) ≫
            (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n k)).inv ≫
            (((fundObj hq' n 1 ◁ (fundObjTopIso hq' n).hom) ≫ (ρ_ (fundObj hq' n 1)).hom ≫
              (λ_ (fundObj hq' n 1)).inv ≫
              ((fundObjTopIso hq' n).inv ▷ fundObj hq' n 1)) ▷ fundObj hq' n k) ≫
            (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n k)).hom ≫
            (fundObj hq' n n ◁ qExtMul hq' n 1 k) =
          ((fundObj hq' n 1 ⊗ fundObj hq' n k) ◁ (fundObjTopIso hq' n).hom) ≫
            (ρ_ (fundObj hq' n 1 ⊗ fundObj hq' n k)).hom ≫
            (λ_ (fundObj hq' n 1 ⊗ fundObj hq' n k)).inv ≫
            ((𝟙_ _ ◁ qExtMul hq' n 1 k) ≫
              ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k))) := by
        calc _ = (α_ (fundObj hq' n 1) (fundObj hq' n k) (fundObj hq' n n)).hom ≫
              (fundObj hq' n 1 ◁ (fundObj hq' n k ◁ (fundObjTopIso hq' n).hom)) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n k)).hom) ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n k)).inv) ≫
              ((fundObj hq' n 1 ◁ ((fundObjTopIso hq' n).inv ▷ fundObj hq' n k)) ≫
                (α_ (fundObj hq' n 1) (fundObj hq' n n) (fundObj hq' n k)).inv ≫
                ((fundObj hq' n 1 ◁ (fundObjTopIso hq' n).hom) ▷ fundObj hq' n k)) ≫
              ((ρ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n k) ≫
              ((λ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n k) ≫
              (((fundObjTopIso hq' n).inv ▷ fundObj hq' n 1) ▷ fundObj hq' n k) ≫
              (α_ (fundObj hq' n n) (fundObj hq' n 1) (fundObj hq' n k)).hom ≫
              (fundObj hq' n n ◁ qExtMul hq' n 1 k) := by monoidal
          _ = (α_ (fundObj hq' n 1) (fundObj hq' n k) (fundObj hq' n n)).hom ≫
              (fundObj hq' n 1 ◁ (fundObj hq' n k ◁ (fundObjTopIso hq' n).hom)) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n k)).hom) ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n k)).inv) ≫
              (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n k)).inv ≫
              ((ρ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n k) ≫
              ((λ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n k) ≫
              (α_ (𝟙_ _) (fundObj hq' n 1) (fundObj hq' n k)).hom ≫
              (((fundObjTopIso hq' n).inv ▷ (fundObj hq' n 1 ⊗ fundObj hq' n k)) ≫
                (fundObj hq' n n ◁ qExtMul hq' n 1 k)) := by
                rw [hmid]; monoidal
          _ = (α_ (fundObj hq' n 1) (fundObj hq' n k) (fundObj hq' n n)).hom ≫
              (fundObj hq' n 1 ◁ (fundObj hq' n k ◁ (fundObjTopIso hq' n).hom)) ≫
              (fundObj hq' n 1 ◁ (ρ_ (fundObj hq' n k)).hom) ≫
              (fundObj hq' n 1 ◁ (λ_ (fundObj hq' n k)).inv) ≫
              (α_ (fundObj hq' n 1) (𝟙_ _) (fundObj hq' n k)).inv ≫
              ((ρ_ (fundObj hq' n 1)).hom ▷ fundObj hq' n k) ≫
              ((λ_ (fundObj hq' n 1)).inv ▷ fundObj hq' n k) ≫
              (α_ (𝟙_ _) (fundObj hq' n 1) (fundObj hq' n k)).hom ≫
              ((𝟙_ _ ◁ qExtMul hq' n 1 k) ≫
                ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k))) := by rw [← hw2]
          _ = _ := by monoidal
      rw [hL]
      calc ((fundObj hq' n 1 ⊗ fundObj hq' n k) ◁ (fundObjTopIso hq' n).hom) ≫
            (ρ_ (fundObj hq' n 1 ⊗ fundObj hq' n k)).hom ≫
            (λ_ (fundObj hq' n 1 ⊗ fundObj hq' n k)).inv ≫
            ((𝟙_ _ ◁ qExtMul hq' n 1 k) ≫
              ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k)))
          = (((fundObj hq' n 1 ⊗ fundObj hq' n k) ◁ (fundObjTopIso hq' n).hom) ≫
              (qExtMul hq' n 1 k ▷ 𝟙_ _)) ≫
            (ρ_ (fundObj hq' n (1 + k))).hom ≫
            (λ_ (fundObj hq' n (1 + k))).inv ≫
            ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k)) := by monoidal
        _ = ((qExtMul hq' n 1 k ▷ fundObj hq' n n) ≫
              (fundObj hq' n (1 + k) ◁ (fundObjTopIso hq' n).hom)) ≫
            (ρ_ (fundObj hq' n (1 + k))).hom ≫
            (λ_ (fundObj hq' n (1 + k))).inv ≫
            ((fundObjTopIso hq' n).inv ▷ fundObj hq' n (1 + k)) := by rw [← hw1]
        _ = _ := by simp only [Category.assoc]
    have htr : ∀ {a b : ℕ}, a = b →
        (fundBraid hq v n a n).hom =
          (fundObj hq' n a ◁ (fundObjTopIso hq' n).hom) ≫ (ρ_ (fundObj hq' n a)).hom ≫
            (λ_ (fundObj hq' n a)).inv ≫ ((fundObjTopIso hq' n).inv ▷ fundObj hq' n a) →
        (fundBraid hq v n b n).hom =
          (fundObj hq' n b ◁ (fundObjTopIso hq' n).hom) ≫ (ρ_ (fundObj hq' n b)).hom ≫
            (λ_ (fundObj hq' n b)).inv ≫ ((fundObjTopIso hq' n).inv ▷ fundObj hq' n b) := by
      intro a b hab h; subst hab; exact h
    exact htr (Nat.add_comm 1 k) h1k

end TopStrandBraiding

end Papers.arxiv_1210_6437

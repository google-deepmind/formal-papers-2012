/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingRep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split Embeddings and the $q$-Antisymmetrizer on $(\mathbb{C}_q^n)^{\otimes k}$

Constructs the split embedding $\iota_k : \bigwedge_q^k \mathbb{C}_q^n \hookrightarrow
(\mathbb{C}_q^n)^{\otimes k}$ (`qExtToTensor`) and projection $\pi_k :
(\mathbb{C}_q^n)^{\otimes k} \twoheadrightarrow \bigwedge_q^k \mathbb{C}_q^n$ (`tensorToQExt`),
and expresses the $q$-antisymmetrizer $\pi_k \gg \iota_k$ purely in the Hecke algebra generated
by `heckeR`:

1. Zero-strand multiplication and comultiplication identities
   (`qExtMul_zero_*`, `qExtComul_zero_*`).
2. `qExtToTensor`, `tensorToQExt`, splitting `qExtToTensor_comp_tensorToQExt`
   ($\iota_k \gg \pi_k = [k]_q! \cdot \mathrm{id}$), coassociativity `qExtToTensor_add`,
   and associativity `tensorToQExt_add`.
3. `heckeStep`, `heckeAntisym`, `tensorToQExt_comp_qExtToTensor`
   ($\pi_k \gg \iota_k = \mathrm{heckeAntisym}_k$) via `repLadder_switch_EF`.
4. YBE intertwining `heckeAntisym_comm_braidRight` and `heckeAntisym_comm_braidLeft`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section Antisymmetrizer

variable {K : Type u} [Field K] {q : K}

/-! ### 1. Zero-Strand Multiplication and Comultiplication -/

private theorem fundVec_eq_symm_basisVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    fundVec (hq := hq) S = (fundObjEquiv hq n k).symm (QExtMod.basisVec S) := by
  apply (fundObjEquiv hq n k).injective
  rw [fundObjEquiv_fundVec, LinearEquiv.apply_symm_apply]

private theorem eqToIso_fundObj_apply {hq : q - q⁻¹ ≠ 0} {n a b : ℕ} (h : a = b)
    (S : SubsetCard n a) :
    (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec S) =
      fundVec (hq := hq) ⟨S.1, S.2.trans h⟩ := by
  subst h; rfl

private theorem qExtMul_zero_left' {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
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
  erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [hom_hom_comp_apply, hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.tensorHom_tmul]
  rw [fundObjZeroIso_inv_apply, hom_hom_id_apply, ← fundVec_eq_symm_basisVec, qExtMul_fundVec]
  simp only [disjoint_empty_left, ↓reduceDIte, invCount_empty_left, pow_zero, one_smul]
  erw [FiniteHopfModuleCat.leftUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, one_smul,
    eqToIso_fundObj_apply (hq := hq) (Nat.zero_add l).symm S]
  congr 1; apply Subtype.ext; simp

private theorem qExtMul_zero_right' {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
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
  erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul]
  congr 1
  rw [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.tensorHom_tmul]
  rw [fundObjZeroIso_inv_apply, hom_hom_id_apply, ← fundVec_eq_symm_basisVec, qExtMul_fundVec]
  simp only [disjoint_empty_right, ↓reduceDIte, invCount_empty_right, pow_zero, one_smul]
  erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
  rw [LinearEquiv.apply_symm_apply, one_smul]
  congr 1; apply Subtype.ext; simp

private theorem qExtComul_zero_left' {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    qExtComul hq n 0 l =
      (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
        (λ_ (fundObj hq n l)).inv ≫
        ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l)) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [zero_mul, pow_zero, one_smul]
  rw [sum_eq_single_of_mem ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩⟩ (mem_attach _ _)]
  · simp only [sdiff_empty, invCount_empty_right, Nat.cast_zero, neg_zero, zpow_zero, one_smul]
    rw [hom_hom_comp_apply, hom_hom_comp_apply, eqToIso_fundObj_apply (hq := hq) (Nat.zero_add l) S]
    erw [FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.tensorHom_tmul,
      hom_hom_id_apply]
    change BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) ⟨∅, card_empty⟩) _ =
      BialgebraModule.tmul K (UqSl K q n)
        ((fundObjZeroIso hq n).inv.hom.hom ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1))
        (fundVec (hq := hq) ⟨S.1, S.2.trans (Nat.zero_add l)⟩)
    rw [fundObjZeroIso_inv_apply, ← fundVec_eq_symm_basisVec]
  · intro T _ hne
    exfalso; exact hne (Subtype.ext (card_eq_zero.mp (mem_powersetCard.mp T.2).2))

private theorem qExtComul_zero_right' {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    qExtComul hq n k 0 =
      (ρ_ (fundObj hq n k)).inv ≫ (𝟙 (fundObj hq n k) ⊗ₘ (fundObjZeroIso hq n).inv) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [mul_zero, pow_zero, one_smul]
  have hmem : (⟨S.1, mem_powersetCard.mpr ⟨Subset.rfl, S.2⟩⟩ :
      { T // T ∈ powersetCard k S.1 }) ∈ (powersetCard k S.1).attach := mem_attach _ _
  rw [sum_eq_single_of_mem _ hmem]
  · simp only [sdiff_self, Finset.bot_eq_empty]
    rw [invCount_empty_left, Nat.cast_zero, neg_zero, zpow_zero, one_smul]
    rw [hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.rightUnitor_inv_apply, FiniteHopfModuleCat.tensorHom_tmul,
      hom_hom_id_apply]
    change BialgebraModule.tmul K (UqSl K q n) (fundVec S)
        (fundVec (hq := hq) ⟨∅, card_empty⟩) =
      BialgebraModule.tmul K (UqSl K q n) (fundVec S)
        ((fundObjZeroIso hq n).inv.hom.hom ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1))
    rw [fundObjZeroIso_inv_apply, ← fundVec_eq_symm_basisVec]
  · intro T _ hne
    exfalso
    have h := mem_powersetCard.mp T.2
    exact hne (Subtype.ext (eq_of_subset_of_card_le h.1 (by rw [h.2, S.2]; omega)))

private theorem qExtMul_zero_left_eq {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    qExtMul hq n 0 l =
      ((fundObjZeroIso hq n).hom ▷ fundObj hq n l) ≫ (λ_ (fundObj hq n l)).hom ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l).symm)).hom := by
  have h := congrArg (((fundObjZeroIso hq n).hom ▷ fundObj hq n l) ≫ ·) (qExtMul_zero_left' n l)
  simpa only [tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp] using h

private theorem qExtMul_zero_right_eq {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    qExtMul hq n k 0 =
      (fundObj hq n k ◁ (fundObjZeroIso hq n).hom) ≫ (ρ_ (fundObj hq n k)).hom := by
  have h := congrArg ((fundObj hq n k ◁ (fundObjZeroIso hq n).hom) ≫ ·) (qExtMul_zero_right' n k)
  simpa only [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] using h

/-! ### 2. Split Embedding $\iota_k : \bigwedge_q^k \hookrightarrow V^{\otimes k}$ and $\pi_k$ -/

/-- Canonical embedding $\iota_k : \bigwedge_q^k \mathbb{C}_q^n \to (\mathbb{C}_q^n)^{\otimes k}$
defined by iterating `qExtComul 1 _`. -/
def qExtToTensor (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k : ℕ, fundObj hq n k ⟶ monTensPow (fundObj hq n 1) k
  | 0 => (fundObjZeroIso hq n).hom
  | k + 1 =>
    (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
      qExtComul hq n 1 k ≫
      (fundObj hq n 1 ◁ qExtToTensor hq n k)

/-- Canonical projection $\pi_k : (\mathbb{C}_q^n)^{\otimes k} \to \bigwedge_q^k \mathbb{C}_q^n$
defined by iterating `qExtMul 1 _`. -/
def tensorToQExt (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k : ℕ, monTensPow (fundObj hq n 1) k ⟶ fundObj hq n k
  | 0 => (fundObjZeroIso hq n).inv
  | k + 1 =>
    (fundObj hq n 1 ◁ tensorToQExt hq n k) ≫
      qExtMul hq n 1 k ≫
      (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom

theorem qExtToTensor_zero (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    qExtToTensor hq n 0 = (fundObjZeroIso hq n).hom := by
  rw [qExtToTensor]

theorem qExtToTensor_succ (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    qExtToTensor hq n (k + 1) =
      (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
        qExtComul hq n 1 k ≫ (fundObj hq n 1 ◁ qExtToTensor hq n k) := by
  rw [qExtToTensor]

theorem tensorToQExt_zero (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    tensorToQExt hq n 0 = (fundObjZeroIso hq n).inv := by
  rw [tensorToQExt]

theorem qExtToTensor_one (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    qExtToTensor hq n 1 = (ρ_ (fundObj hq n 1)).inv := by
  simp only [qExtToTensor, qExtComul_zero_right', eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.assoc, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem tensorToQExt_one (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    tensorToQExt hq n 1 = (ρ_ (fundObj hq n 1)).hom := by
  simp only [tensorToQExt, qExtMul_zero_right_eq, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

private theorem quantumBinomial_one_add_self (hq : q - q⁻¹ ≠ 0) (k : ℕ) :
    quantumBinomial q (1 + k) k = quantumInteger q ((k + 1 : ℕ) : ℤ) := by
  have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [h1, ← quantumBinomial_symm q (Nat.le_succ k)]
  have h2 : k + 1 - k = 1 := by omega
  rw [h2, quantumBinomial_one_right hq]

/-- Splitting identity $\iota_k \gg \pi_k = [k]_q! \cdot \mathrm{id}$ on $\bigwedge_q^k$. -/
theorem qExtToTensor_comp_tensorToQExt (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k : ℕ, qExtToTensor hq n k ≫ tensorToQExt hq n k =
      quantumFactorial q k • 𝟙 (fundObj hq n k)
  | 0 => by
    simp [qExtToTensor, tensorToQExt, quantumFactorial_def]
  | k + 1 => by
    have ih := qExtToTensor_comp_tensorToQExt hq n k
    have hqbin := quantumBinomial_one_add_self hq k
    have hstep :
        qExtComul hq n 1 k ≫ (fundObj hq n 1 ◁ (qExtToTensor hq n k ≫ tensorToQExt hq n k)) ≫
          qExtMul hq n 1 k =
        (quantumFactorial q k * quantumInteger q ((k + 1 : ℕ) : ℤ)) •
          𝟙 (fundObj hq n (1 + k)) := by
      rw [ih, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        qExtComul_comp_qExtMul hq n 1 k, hqbin, smul_smul]
    calc qExtToTensor hq n (k + 1) ≫ tensorToQExt hq n (k + 1)
        = (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
          (qExtComul hq n 1 k ≫ (fundObj hq n 1 ◁ (qExtToTensor hq n k ≫ tensorToQExt hq n k)) ≫
            qExtMul hq n 1 k) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom := by
            simp only [qExtToTensor, tensorToQExt, Category.assoc,
              ← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
          ((quantumFactorial q k * quantumInteger q ((k + 1 : ℕ) : ℤ)) •
            𝟙 (fundObj hq n (1 + k))) ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom := by rw [hstep]
      _ = quantumFactorial q (k + 1) • 𝟙 (fundObj hq n (k + 1)) := by
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, quantumFactorial_succ]
          have hcomp :
              (eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
                (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom =
              𝟙 (fundObj hq n (k + 1)) := by simp
          rw [hcomp]
          push_cast; rfl

private theorem qExtComul_eqToIso_left {hq : q - q⁻¹ ≠ 0} (n : ℕ) {a b l : ℕ} (h : a = b) :
    qExtComul hq n a l ≫ ((eqToIso (congrArg (fundObj hq n) h)).hom ▷ fundObj hq n l) =
      (eqToIso (congrArg (fundObj hq n) (congrArg (· + l) h))).hom ≫ qExtComul hq n b l := by
  subst h; simp

private theorem qExtMul_eqToIso_left {hq : q - q⁻¹ ≠ 0} (n : ℕ) {a b l : ℕ} (h : a = b) :
    ((eqToIso (congrArg (fundObj hq n) h)).hom ▷ fundObj hq n l) ≫ qExtMul hq n b l =
      qExtMul hq n a l ≫ (eqToIso (congrArg (fundObj hq n) (congrArg (· + l) h))).hom := by
  subst h; simp

private theorem qExtToTensor_eqToIso {hq : q - q⁻¹ ≠ 0} (n : ℕ) {a b : ℕ} (h : a = b) :
    (eqToIso (congrArg (fundObj hq n) h)).hom ≫ qExtToTensor hq n b =
      qExtToTensor hq n a ≫ (eqToIso (congrArg (monTensPow (fundObj hq n 1)) h)).hom := by
  subst h; simp

private theorem tensorToQExt_eqToIso {hq : q - q⁻¹ ≠ 0} (n : ℕ) {a b : ℕ} (h : a = b) :
    (eqToIso (congrArg (monTensPow (fundObj hq n 1)) h)).hom ≫ tensorToQExt hq n b =
      tensorToQExt hq n a ≫ (eqToIso (congrArg (fundObj hq n) h)).hom := by
  subst h; simp

/-- Coassociativity of `qExtToTensor`:
$\Delta_{k,l} \gg (\iota_k \otimes \iota_l) \gg \mathrm{append} = \iota_{k+l}$. -/
theorem qExtToTensor_add (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k l : ℕ,
      qExtComul hq n k l ≫ (qExtToTensor hq n k ⊗ₘ qExtToTensor hq n l) ≫
          (monTensPowAppend (fundObj hq n 1) k l).hom =
        qExtToTensor hq n (k + l)
  | 0, l => by
    rw [qExtComul_zero_left' n l]
    have hmid :
        ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l)) ≫
          (qExtToTensor hq n 0 ⊗ₘ qExtToTensor hq n l) =
        𝟙_ _ ◁ qExtToTensor hq n l := by
      rw [qExtToTensor_zero, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id, Category.id_comp, id_tensorHom]
    have h1 :
        ((eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
          (λ_ (fundObj hq n l)).inv ≫
          ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l))) ≫
          (qExtToTensor hq n 0 ⊗ₘ qExtToTensor hq n l) ≫
          (monTensPowAppend (fundObj hq n 1) 0 l).hom =
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
          qExtToTensor hq n l ≫
          (eqToIso (congrArg (monTensPow (fundObj hq n 1)) (Nat.zero_add l).symm)).hom := by
      rw [monTensPowAppend_zero]
      simp only [Iso.trans_hom, Category.assoc]
      rw [← Category.assoc ((fundObjZeroIso hq n).inv ⊗ₘ _), hmid,
        leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    rw [h1, ← Category.assoc, qExtToTensor_eqToIso n (Nat.zero_add l), Category.assoc]
    simp
  | k + 1, l => by
    have ih := qExtToTensor_add hq n k l
    have hco := qExtComul_coassoc hq n 1 k l
    have h1 :
        qExtComul hq n (k + 1) l ≫
          (((eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
              qExtComul hq n 1 k) ▷ fundObj hq n l) =
        (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom ≫
          qExtComul hq n 1 (k + l) ≫
          (fundObj hq n 1 ◁ qExtComul hq n k l) ≫
          (α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).inv := by
      rw [MonoidalCategory.comp_whiskerRight, ← Category.assoc,
        qExtComul_eqToIso_left n (Nat.add_comm k 1), Category.assoc, hco]
      rw [← Category.assoc (eqToIso _).hom]
      have htr :
          (eqToIso (congrArg (fundObj hq n) (congrArg (· + l) (Nat.add_comm k 1)))).hom ≫
            (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc 1 k l))).hom =
          (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom :=
        eqToHom_trans (congrArg (fundObj hq n) (congrArg (· + l) (Nat.add_comm k 1)))
          (congrArg (fundObj hq n) (Nat.add_assoc 1 k l))
      rw [htr]
    have h2 :
        (qExtToTensor hq n (k + 1) ⊗ₘ qExtToTensor hq n l) =
        (((eqToIso (congrArg (fundObj hq n) (Nat.add_comm k 1))).hom ≫
            qExtComul hq n 1 k) ▷ fundObj hq n l) ≫
          ((fundObj hq n 1 ◁ qExtToTensor hq n k) ⊗ₘ qExtToTensor hq n l) := by
      rw [qExtToTensor, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.assoc]
    have h3 :
        (α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).inv ≫
          ((fundObj hq n 1 ◁ qExtToTensor hq n k) ⊗ₘ qExtToTensor hq n l) ≫
          (α_ (fundObj hq n 1) (monTensPow (fundObj hq n 1) k)
            (monTensPow (fundObj hq n 1) l)).hom ≫
          (fundObj hq n 1 ◁ (monTensPowAppend (fundObj hq n 1) k l).hom) =
        fundObj hq n 1 ◁ ((qExtToTensor hq n k ⊗ₘ qExtToTensor hq n l) ≫
          (monTensPowAppend (fundObj hq n 1) k l).hom) := by
      rw [MonoidalCategory.whiskerLeft_comp]
      have hnat :
          (α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).inv ≫
            ((fundObj hq n 1 ◁ qExtToTensor hq n k) ⊗ₘ qExtToTensor hq n l) ≫
            (α_ (fundObj hq n 1) (monTensPow (fundObj hq n 1) k)
              (monTensPow (fundObj hq n 1) l)).hom =
          fundObj hq n 1 ◁ (qExtToTensor hq n k ⊗ₘ qExtToTensor hq n l) := by
        have h := associator_inv_naturality (𝟙 (fundObj hq n 1)) (qExtToTensor hq n k)
          (qExtToTensor hq n l)
        simp only [id_tensorHom] at h
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (α_ _ _ _).inv, hnat]
    have h4 :
        qExtComul hq n (k + 1) l ≫ (qExtToTensor hq n (k + 1) ⊗ₘ qExtToTensor hq n l) ≫
          (monTensPowAppend (fundObj hq n 1) (k + 1) l).hom =
        (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom ≫
          qExtComul hq n 1 (k + l) ≫ (fundObj hq n 1 ◁ qExtToTensor hq n (k + l)) ≫
          (eqToIso (by simp [monTensPow, Nat.succ_add] :
            fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l) =
              monTensPow (fundObj hq n 1) (k + 1 + l))).hom := by
      rw [h2, ← Category.assoc, ← Category.assoc (qExtComul hq n (k + 1) l), h1]
      rw [monTensPowAppend_succ]
      simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom, Category.assoc]
      calc _ = (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom ≫
            qExtComul hq n 1 (k + l) ≫ (fundObj hq n 1 ◁ qExtComul hq n k l) ≫
            ((α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).inv ≫
              ((fundObj hq n 1 ◁ qExtToTensor hq n k) ⊗ₘ qExtToTensor hq n l) ≫
              (α_ (fundObj hq n 1) (monTensPow (fundObj hq n 1) k)
                (monTensPow (fundObj hq n 1) l)).hom ≫
              (fundObj hq n 1 ◁ (monTensPowAppend (fundObj hq n 1) k l).hom)) ≫
            (eqToIso (by simp [monTensPow, Nat.succ_add] :
              fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l) =
                monTensPow (fundObj hq n 1) (k + 1 + l))).hom := by simp only [Category.assoc]
        _ = (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom ≫
            qExtComul hq n 1 (k + l) ≫ (fundObj hq n 1 ◁ qExtComul hq n k l) ≫
            (fundObj hq n 1 ◁ ((qExtToTensor hq n k ⊗ₘ qExtToTensor hq n l) ≫
              (monTensPowAppend (fundObj hq n 1) k l).hom)) ≫
            (eqToIso (by simp [monTensPow, Nat.succ_add] :
              fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l) =
                monTensPow (fundObj hq n 1) (k + 1 + l))).hom := by rw [h3]
        _ = _ := by
            rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    rw [h4]
    have hsucc : k + 1 + l = (k + l) + 1 := Nat.succ_add k l
    have h5 := qExtToTensor_eqToIso (hq := hq) n hsucc
    have h6 :
        (eqToIso (congrArg (fundObj hq n) (by omega : k + 1 + l = 1 + (k + l)))).hom ≫
          qExtComul hq n 1 (k + l) ≫ (fundObj hq n 1 ◁ qExtToTensor hq n (k + l)) =
        (eqToIso (congrArg (fundObj hq n) hsucc)).hom ≫ qExtToTensor hq n ((k + l) + 1) := by
      rw [qExtToTensor]
      simp only [← Category.assoc]
      congr 2
      simp
    simp only [← Category.assoc]
    rw [Category.assoc (eqToIso _).hom, h6, h5, Category.assoc]
    simp

/-- Associativity of `tensorToQExt`: $\mathrm{append}^{-1} \gg (\pi_k \otimes \pi_l) \gg
\mathrm{mul}_{k,l} = \pi_{k+l}$. -/
theorem tensorToQExt_add (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k l : ℕ,
      (monTensPowAppend (fundObj hq n 1) k l).inv ≫
          (tensorToQExt hq n k ⊗ₘ tensorToQExt hq n l) ≫ qExtMul hq n k l =
        tensorToQExt hq n (k + l)
  | 0, l => by
    have hfac :
        (tensorToQExt hq n 0 ⊗ₘ tensorToQExt hq n l) ≫ qExtMul hq n 0 l =
        (𝟙_ _ ◁ tensorToQExt hq n l) ≫
          ((fundObjZeroIso hq n).inv ⊗ₘ 𝟙 (fundObj hq n l)) ≫ qExtMul hq n 0 l := by
      rw [tensorToQExt_zero, ← Category.assoc, ← id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have h1 :
        (monTensPowAppend (fundObj hq n 1) 0 l).inv ≫
          (tensorToQExt hq n 0 ⊗ₘ tensorToQExt hq n l) ≫ qExtMul hq n 0 l =
        (eqToIso (congrArg (monTensPow (fundObj hq n 1)) (Nat.zero_add l))).hom ≫
          tensorToQExt hq n l ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l).symm)).hom := by
      rw [monTensPowAppend_zero]
      simp only [Iso.trans_inv]
      rw [hfac, qExtMul_zero_left' n l]
      simp only [Category.assoc]
      rw [leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      rfl
    rw [h1, ← Category.assoc, tensorToQExt_eqToIso n (Nat.zero_add l), Category.assoc]
    simp
  | k + 1, l => by
    have ih := tensorToQExt_add hq n k l
    have hass := qExtMul_assoc hq n 1 k l
    have h2 :
        (tensorToQExt hq n (k + 1) ⊗ₘ tensorToQExt hq n l) ≫ qExtMul hq n (k + 1) l =
        ((fundObj hq n 1 ◁ tensorToQExt hq n k) ⊗ₘ tensorToQExt hq n l) ≫
          (qExtMul hq n 1 k ▷ fundObj hq n l) ≫ qExtMul hq n (1 + k) l ≫
          (eqToIso (congrArg (fundObj hq n) (by omega : 1 + k + l = k + 1 + l))).hom := by
      rw [tensorToQExt]
      have hfac :
          ((fundObj hq n 1 ◁ tensorToQExt hq n k) ≫ qExtMul hq n 1 k ≫
              (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom) ⊗ₘ
            tensorToQExt hq n l =
          ((fundObj hq n 1 ◁ tensorToQExt hq n k) ⊗ₘ tensorToQExt hq n l) ≫
            ((qExtMul hq n 1 k ≫ (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 k))).hom) ▷
              fundObj hq n l) := by
        rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      rw [hfac, Category.assoc, MonoidalCategory.comp_whiskerRight, Category.assoc,
        qExtMul_eqToIso_left n (Nat.add_comm 1 k)]
    have h3 :
        (fundObj hq n 1 ◁ (monTensPowAppend (fundObj hq n 1) k l).inv) ≫
          (α_ (fundObj hq n 1) (monTensPow (fundObj hq n 1) k)
            (monTensPow (fundObj hq n 1) l)).inv ≫
          ((fundObj hq n 1 ◁ tensorToQExt hq n k) ⊗ₘ tensorToQExt hq n l) ≫
          (α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).hom =
        fundObj hq n 1 ◁ ((monTensPowAppend (fundObj hq n 1) k l).inv ≫
          (tensorToQExt hq n k ⊗ₘ tensorToQExt hq n l)) := by
      rw [MonoidalCategory.whiskerLeft_comp]
      have hnat := associator_inv_naturality (𝟙 (fundObj hq n 1)) (tensorToQExt hq n k)
        (tensorToQExt hq n l)
      simp only [id_tensorHom] at hnat
      rw [← Category.assoc (α_ _ _ _).inv, ← hnat, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have h4 :
        (monTensPowAppend (fundObj hq n 1) (k + 1) l).inv ≫
          (tensorToQExt hq n (k + 1) ⊗ₘ tensorToQExt hq n l) ≫ qExtMul hq n (k + 1) l =
        (eqToIso (by simp [monTensPow, Nat.succ_add] :
            monTensPow (fundObj hq n 1) (k + 1 + l) =
              fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l))).hom ≫
          (fundObj hq n 1 ◁ tensorToQExt hq n (k + l)) ≫ qExtMul hq n 1 (k + l) ≫
          (eqToIso (congrArg (fundObj hq n) (by omega : 1 + (k + l) = k + 1 + l))).hom := by
      rw [h2, ← Category.assoc (qExtMul hq n 1 k ▷ _), hass]
      rw [monTensPowAppend_succ]
      simp only [Iso.trans_inv, tensorIso_inv, Iso.refl_inv, id_tensorHom, Category.assoc]
      have htr :
          (eqToIso (congrArg (fundObj hq n) (Nat.add_assoc 1 k l).symm)).hom ≫
            (eqToIso (congrArg (fundObj hq n) (by omega : 1 + k + l = k + 1 + l))).hom =
          (eqToIso (congrArg (fundObj hq n) (by omega : 1 + (k + l) = k + 1 + l))).hom := by
        simp
      have heq_inv :
          (eqToIso (by simp [monTensPow, Nat.succ_add] :
            fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l) =
              monTensPow (fundObj hq n 1) (k + 1 + l))).inv =
          (eqToIso (by simp [monTensPow, Nat.succ_add] :
            monTensPow (fundObj hq n 1) (k + 1 + l) =
              fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l))).hom := rfl
      rw [heq_inv]
      calc _ = (eqToIso (by simp [monTensPow, Nat.succ_add] :
              monTensPow (fundObj hq n 1) (k + 1 + l) =
                fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l))).hom ≫
            ((fundObj hq n 1 ◁ (monTensPowAppend (fundObj hq n 1) k l).inv) ≫
              (α_ (fundObj hq n 1) (monTensPow (fundObj hq n 1) k)
                (monTensPow (fundObj hq n 1) l)).inv ≫
              ((fundObj hq n 1 ◁ tensorToQExt hq n k) ⊗ₘ tensorToQExt hq n l) ≫
              (α_ (fundObj hq n 1) (fundObj hq n k) (fundObj hq n l)).hom) ≫
            (fundObj hq n 1 ◁ qExtMul hq n k l) ≫ qExtMul hq n 1 (k + l) ≫
            ((eqToIso (congrArg (fundObj hq n) (Nat.add_assoc 1 k l).symm)).hom ≫
              (eqToIso (congrArg (fundObj hq n) (by omega : 1 + k + l = k + 1 + l))).hom) := by
              simp only [Category.assoc]
        _ = (eqToIso (by simp [monTensPow, Nat.succ_add] :
              monTensPow (fundObj hq n 1) (k + 1 + l) =
                fundObj hq n 1 ⊗ monTensPow (fundObj hq n 1) (k + l))).hom ≫
            (fundObj hq n 1 ◁ ((monTensPowAppend (fundObj hq n 1) k l).inv ≫
              (tensorToQExt hq n k ⊗ₘ tensorToQExt hq n l))) ≫
            (fundObj hq n 1 ◁ qExtMul hq n k l) ≫ qExtMul hq n 1 (k + l) ≫
            (eqToIso (congrArg (fundObj hq n) (by omega : 1 + (k + l) = k + 1 + l))).hom := by
              rw [h3, htr]
        _ = _ := by
            rw [← Category.assoc (fundObj hq n 1 ◁ _), ← MonoidalCategory.whiskerLeft_comp,
              Category.assoc, ih]
    rw [h4]
    have hsucc : k + 1 + l = (k + l) + 1 := Nat.succ_add k l
    have h5 := tensorToQExt_eqToIso (hq := hq) n hsucc
    have h6 :
        (fundObj hq n 1 ◁ tensorToQExt hq n (k + l)) ≫ qExtMul hq n 1 (k + l) ≫
          (eqToIso (congrArg (fundObj hq n) (by omega : 1 + (k + l) = k + 1 + l))).hom =
        tensorToQExt hq n ((k + l) + 1) ≫
          (eqToIso (congrArg (fundObj hq n) hsucc.symm)).hom := by
      rw [tensorToQExt]
      simp only [Category.assoc]
      congr 2
      simp
    rw [h6, ← Category.assoc, h5, Category.assoc]
    simp

/-! ### 3. The $q$-Antisymmetrizer in the Hecke Algebra -/

/-- Recursive step operator $C_{m+1} = q^m \cdot \mathrm{id} -
\tilde{R}_1 \gg (V \triangleleft C_m)$ on $V^{\otimes (m+1)}$. -/
def heckeStep (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ m : ℕ, monTensPow (fundObj hq n 1) (m + 1) ⟶ monTensPow (fundObj hq n 1) (m + 1)
  | 0 => 𝟙 _
  | m + 1 =>
    q ^ (m + 1) • 𝟙 _ -
      ((α_ (fundObj hq n 1) (fundObj hq n 1) (monTensPow (fundObj hq n 1) m)).inv ≫
        (heckeR hq n ▷ monTensPow (fundObj hq n 1) m) ≫
        (α_ (fundObj hq n 1) (fundObj hq n 1) (monTensPow (fundObj hq n 1) m)).hom) ≫
      (fundObj hq n 1 ◁ heckeStep hq n m)

/-- The $q$-antisymmetrizer $A_m = \pi_m \gg \iota_m$ on $V^{\otimes m}$, built purely from
`heckeR`. -/
def heckeAntisym (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ m : ℕ, monTensPow (fundObj hq n 1) m ⟶ monTensPow (fundObj hq n 1) m
  | 0 => 𝟙 _
  | m + 1 => (fundObj hq n 1 ◁ heckeAntisym hq n m) ≫ heckeStep hq n m

private theorem repLadderE_one_comp_repLadderF_zero (hq : q - q⁻¹ ≠ 0) (n m : ℕ) :
    repLadderE hq n 1 m 1 ≫ repLadderF hq n 0 (m + 1) 1 =
      qExtMul hq n 1 m ≫ qExtComul hq n 1 m := by
  rw [repLadderE_of_le hq (le_refl 1), repLadderF_of_le hq (by omega : 1 ≤ m + 1)]
  have h1 : (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 m))).hom ≫
      (eqToIso (congrArg (fundObj hq n) (Nat.add_comm m 1))).hom = 𝟙 _ := by simp
  change (((eqToIso (congrArg (fundObj hq n) (Nat.zero_add 1).symm)).hom ≫
      qExtComul hq n 0 1) ▷ fundObj hq n m) ≫
    (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).hom ≫
    (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫
      (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 m))).hom)) ≫
    (fundObj hq n 0 ◁ ((eqToIso (congrArg (fundObj hq n) (Nat.add_comm m 1))).hom ≫
      qExtComul hq n 1 m)) ≫
    (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).inv ≫
    (qExtMul hq n 0 1 ▷ fundObj hq n m) =
    qExtMul hq n 1 m ≫ qExtComul hq n 1 m
  rw [qExtComul_zero_left' n 1, qExtMul_zero_left_eq n 1]
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, tensorHom_id]
  have hmid :
      (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 m))).hom)) ≫
      (fundObj hq n 0 ◁ ((eqToIso (congrArg (fundObj hq n) (Nat.add_comm m 1))).hom ≫
        qExtComul hq n 1 m)) =
      fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← Category.assoc (eqToIso _).hom, h1, Category.id_comp]
  have hmid_step :
      (((λ_ (fundObj hq n 1)).inv ≫ ((fundObjZeroIso hq n).inv ▷ fundObj hq n 1)) ▷
          fundObj hq n m) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫
          (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 m))).hom)) ≫
        (fundObj hq n 0 ◁ ((eqToIso (congrArg (fundObj hq n) (Nat.add_comm m 1))).hom ≫
          qExtComul hq n 1 m)) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        (((fundObjZeroIso hq n).hom ▷ fundObj hq n 1) ≫ (λ_ (fundObj hq n 1)).hom) ▷
          fundObj hq n m =
      (((λ_ (fundObj hq n 1)).inv ≫ ((fundObjZeroIso hq n).inv ▷ fundObj hq n 1)) ▷
          fundObj hq n m) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m)) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        (((fundObjZeroIso hq n).hom ▷ fundObj hq n 1) ≫ (λ_ (fundObj hq n 1)).hom) ▷
          fundObj hq n m := by
    congr 2
    rw [← Category.assoc, ← Category.assoc, hmid, Category.assoc]
  rw [hmid_step]
  have hnat := MonoidalCategory.whisker_exchange (fundObjZeroIso hq n).inv
    (qExtMul hq n 1 m ≫ qExtComul hq n 1 m)
  calc (((λ_ (fundObj hq n 1)).inv ≫ ((fundObjZeroIso hq n).inv ▷ fundObj hq n 1)) ▷
          fundObj hq n m) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m)) ≫
        (α_ (fundObj hq n 0) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        (((fundObjZeroIso hq n).hom ▷ fundObj hq n 1) ≫ (λ_ (fundObj hq n 1)).hom) ▷
          fundObj hq n m
      = ((λ_ (fundObj hq n 1)).inv ▷ fundObj hq n m) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        (((fundObjZeroIso hq n).inv ▷ (fundObj hq n 1 ⊗ fundObj hq n m)) ≫
          (fundObj hq n 0 ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m))) ≫
        ((fundObjZeroIso hq n).hom ▷ (fundObj hq n 1 ⊗ fundObj hq n m)) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        ((λ_ (fundObj hq n 1)).hom ▷ fundObj hq n m) := by monoidal
    _ = ((λ_ (fundObj hq n 1)).inv ▷ fundObj hq n m) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        ((𝟙_ _ ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m)) ≫
          ((fundObjZeroIso hq n).inv ▷ (fundObj hq n 1 ⊗ fundObj hq n m))) ≫
        ((fundObjZeroIso hq n).hom ▷ (fundObj hq n 1 ⊗ fundObj hq n m)) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        ((λ_ (fundObj hq n 1)).hom ▷ fundObj hq n m) := by rw [← hnat]
    _ = ((λ_ (fundObj hq n 1)).inv ▷ fundObj hq n m) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).hom ≫
        (𝟙_ _ ◁ (qExtMul hq n 1 m ≫ qExtComul hq n 1 m)) ≫
        (α_ (𝟙_ _) (fundObj hq n 1) (fundObj hq n m)).inv ≫
        ((λ_ (fundObj hq n 1)).hom ▷ fundObj hq n m) := by
          simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
            Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = qExtMul hq n 1 m ≫ qExtComul hq n 1 m := by monoidal

private theorem qExtToTensor_comp_heckeStep (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ m : ℕ,
      (fundObj hq.sub_inv_ne_zero n 1 ◁ qExtToTensor hq.sub_inv_ne_zero n m) ≫
          heckeStep hq.sub_inv_ne_zero n m =
        qExtMul hq.sub_inv_ne_zero n 1 m ≫ qExtComul hq.sub_inv_ne_zero n 1 m ≫
          (fundObj hq.sub_inv_ne_zero n 1 ◁ qExtToTensor hq.sub_inv_ne_zero n m)
  | 0 => by
    let hq' := hq.sub_inv_ne_zero
    rw [heckeStep, Category.comp_id, qExtToTensor_zero, qExtMul_zero_right_eq,
      qExtComul_zero_right']
    simp only [Category.assoc, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id, Iso.hom_inv_id]
  | m + 1 => by
    let hq' := hq.sub_inv_ne_zero
    let V := fundObj hq' n 1
    have ih := qExtToTensor_comp_heckeStep hq n m
    have hq0 : q ≠ 0 := hq.ne_zero
    have hR : heckeR hq' n = q • 𝟙 _ - (qExtMul hq' n 1 1 ≫ qExtComul hq' n 1 1) := by
      rw [heckeR_def, qExtMul_comp_qExtComul_one_one]
    have hpow_qint :
        q ^ (m + 1) - q * quantumInteger q ((m + 1 : ℕ) : ℤ) =
          -quantumInteger q (m : ℤ) := by
      have h1 : quantumInteger q ((m + 1 : ℕ) : ℤ) =
          (q ^ (m + 1) - (q ^ (m + 1))⁻¹) / (q - q⁻¹) := by
        rw [quantumInteger_def, zpow_natCast, zpow_neg, zpow_natCast]
      have h2 : quantumInteger q (m : ℤ) =
          (q ^ m - (q ^ m)⁻¹) / (q - q⁻¹) := by
        rw [quantumInteger_def, zpow_natCast, zpow_neg, zpow_natCast]
      apply mul_left_cancel₀ hq'
      rw [mul_sub, mul_neg, mul_left_comm (q - q⁻¹) q, h1, h2,
        mul_div_cancel₀ _ hq', mul_div_cancel₀ _ hq', pow_succ, mul_inv]
      have hqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
      linear_combination ((q ^ m)⁻¹ - q ^ m) * hqi
    have hsw :
        (repLadderF hq' n 1 (m + 1) 1 ≫ repLadderE hq' n (1 + 1) ((m + 1) - 1) 1 :
            V ⊗ fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n (m + 1)) =
          (repLadderE hq' n 1 (m + 1) 1 ≫ repLadderF hq' n 0 (m + 2) 1 :
            V ⊗ fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n (m + 1)) +
            quantumInteger q (m : ℤ) • 𝟙 (V ⊗ fundObj hq' n (m + 1)) := by
      have h := repLadder_switch_EF hq n 1 (m + 1) 1 1 (by omega) (by omega)
      have hmin : min 1 1 + 1 = 2 := rfl
      rw [hmin, Finset.sum_range_succ, Finset.sum_range_one] at h
      have h0 : 0 ≤ min 1 1 ∧ 1 - 0 ≤ 1 := by omega
      have h1 : 1 ≤ min 1 1 ∧ 1 - 1 ≤ 1 := by omega
      simp only [h0, h1, and_self, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
        qBinom_zero_right, one_smul, eqToIso_refl, Iso.refl_hom, tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.comp_id] at h
      have hqb : qBinom q (((m + 1 : ℕ) : ℤ) - (1 : ℕ) + (1 : ℕ) - (1 : ℕ)) 1 =
          quantumInteger q (m : ℤ) := by
        have hm : (((m + 1 : ℕ) : ℤ) - (1 : ℕ) + (1 : ℕ) - (1 : ℕ)) = (m : ℤ) := by
          push_cast; ring
        rw [hm, qBinom_one_right hq']
      rw [hqb] at h
      have hzero :
          repLadderE hq' n 1 (m + 1) (1 - 1) ≫
            repLadderF hq' n (1 - (1 - 1)) (m + 1 + (1 - 1)) (1 - 1) =
            𝟙 (V ⊗ fundObj hq' n (m + 1)) := by
        change repLadderE hq' n 1 (m + 1) 0 ≫ repLadderF hq' n 1 (m + 1) 0 = _
        rw [repLadderE_zero, repLadderF_zero, Category.id_comp]
      rw [hzero] at h
      exact h
    have hmid_eq :
        (V ◁ ((eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom ≫
            qExtComul hq' n 1 m)) ≫
          ((α_ V V (fundObj hq' n m)).inv ≫
            ((qExtMul hq' n 1 1 ≫ qExtComul hq' n 1 1) ▷ fundObj hq' n m) ≫
            (α_ V V (fundObj hq' n m)).hom) ≫
          (V ◁ (qExtMul hq' n 1 m ≫
            (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom)) =
        (repLadderF hq' n 1 (m + 1) 1 ≫ repLadderE hq' n (1 + 1) ((m + 1) - 1) 1 :
            V ⊗ fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n (m + 1)) := by
      rw [repLadderF_of_le hq' (by omega : 1 ≤ m + 1),
        repLadderE_of_le hq' (by omega : 1 ≤ 1 + 1)]
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp,
        MonoidalCategory.comp_whiskerRight, Category.assoc]
      congr 2
    let ιm := qExtToTensor hq' n m
    let c1 : fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n m :=
      (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom ≫ qExtComul hq' n 1 m
    let m1 : V ⊗ fundObj hq' n m ⟶ fundObj hq' n (m + 1) :=
      qExtMul hq' n 1 m ≫ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom
    have hcm : c1 ≫ m1 = quantumInteger q ((m + 1 : ℕ) : ℤ) • 𝟙 (fundObj hq' n (m + 1)) := by
      dsimp only [c1, m1]
      rw [Category.assoc, ← Category.assoc (qExtComul hq' n 1 m),
        qExtComul_comp_qExtMul hq' n 1 m, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
      have htr : (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom ≫
          (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom = 𝟙 _ := by simp
      rw [quantumBinomial_one_add_self hq' m, htr]
    have hι : qExtToTensor hq' n (m + 1) = c1 ≫ (V ◁ ιm) := by
      rw [qExtToTensor, Category.assoc]
    have hslide :
        (V ◁ (V ◁ ιm)) ≫
          ((α_ V V (monTensPow V m)).inv ≫ (heckeR hq' n ▷ monTensPow V m) ≫
            (α_ V V (monTensPow V m)).hom) =
        ((α_ V V (fundObj hq' n m)).inv ≫ (heckeR hq' n ▷ fundObj hq' n m) ≫
            (α_ V V (fundObj hq' n m)).hom) ≫
          (V ◁ (V ◁ ιm)) := by
      have hw := MonoidalCategory.whisker_exchange (heckeR hq' n) ιm
      have hA :
          (V ◁ (V ◁ ιm)) ≫
            ((α_ V V (monTensPow V m)).inv ≫ (heckeR hq' n ▷ monTensPow V m) ≫
              (α_ V V (monTensPow V m)).hom) =
          (α_ V V (fundObj hq' n m)).inv ≫
            (((V ⊗ V) ◁ ιm) ≫ (heckeR hq' n ▷ monTensPow V m)) ≫
            (α_ V V (monTensPow V m)).hom := by monoidal
      rw [hA, hw]
      monoidal
    let midFE : V ⊗ fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n (m + 1) :=
      repLadderF hq' n 1 (m + 1) 1 ≫ repLadderE hq' n (1 + 1) ((m + 1) - 1) 1
    let midEF : V ⊗ fundObj hq' n (m + 1) ⟶ V ⊗ fundObj hq' n (m + 1) :=
      repLadderE hq' n 1 (m + 1) 1 ≫ repLadderF hq' n 0 (m + 2) 1
    have hterm2 :
        (V ◁ qExtToTensor hq' n (m + 1)) ≫
          (((α_ V V (monTensPow V m)).inv ≫ (heckeR hq' n ▷ monTensPow V m) ≫
              (α_ V V (monTensPow V m)).hom) ≫
            (V ◁ heckeStep hq' n m)) =
        ((q * quantumInteger q ((m + 1 : ℕ) : ℤ)) • 𝟙 (V ⊗ fundObj hq' n (m + 1)) - midFE) ≫
          (V ◁ qExtToTensor hq' n (m + 1)) := by
      have hfactor :
          (V ◁ c1) ≫
            ((α_ V V (fundObj hq' n m)).inv ≫ (heckeR hq' n ▷ fundObj hq' n m) ≫
              (α_ V V (fundObj hq' n m)).hom) ≫
            (V ◁ (qExtMul hq' n 1 m ≫ qExtComul hq' n 1 m)) ≫ (V ◁ (V ◁ ιm)) =
          ((V ◁ c1) ≫
            ((α_ V V (fundObj hq' n m)).inv ≫ (heckeR hq' n ▷ fundObj hq' n m) ≫
              (α_ V V (fundObj hq' n m)).hom) ≫
            (V ◁ m1)) ≫ (V ◁ (c1 ≫ (V ◁ ιm))) := by
        simp only [c1, m1, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        have htr : (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom ≫
            (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom = 𝟙 _ := by simp
        have htr_w :
            (V ◁ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom) ≫
              (V ◁ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom) = 𝟙 _ := by
          rw [← MonoidalCategory.whiskerLeft_comp, htr, MonoidalCategory.whiskerLeft_id]
        rw [← Category.assoc (V ◁ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom),
          htr_w, Category.id_comp]
      have hmid_w :
          (V ◁ c1) ≫
            ((α_ V V (fundObj hq' n m)).inv ≫ (heckeR hq' n ▷ fundObj hq' n m) ≫
              (α_ V V (fundObj hq' n m)).hom) ≫
            (V ◁ (qExtMul hq' n 1 m ≫ qExtComul hq' n 1 m ≫ (V ◁ ιm))) =
          ((V ◁ c1) ≫
            ((α_ V V (fundObj hq' n m)).inv ≫ (heckeR hq' n ▷ fundObj hq' n m) ≫
              (α_ V V (fundObj hq' n m)).hom) ≫
            (V ◁ m1)) ≫ (V ◁ (c1 ≫ (V ◁ ιm))) := by
        simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
        simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using hfactor
      rw [hι, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← Category.assoc (V ◁ (V ◁ ιm)), hslide, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ih, hmid_w,
        MonoidalCategory.whiskerLeft_comp V c1 (V ◁ ιm)]
      congr 1
      have hnegR : ∀ {X Y Z : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ Y),
          (-f) ▷ Z = -(f ▷ Z) := fun f ↦ by
        rw [← neg_one_smul K f, MonoidalLinear.smul_whiskerRight, neg_one_smul]
      rw [hR, sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, hnegR,
        MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
        Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
        hcm, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, smul_smul,
        hmid_eq, ← sub_eq_add_neg]
    calc (V ◁ qExtToTensor hq' n (m + 1)) ≫ heckeStep hq' n (m + 1)
        = (V ◁ qExtToTensor hq' n (m + 1)) ≫
            (q ^ (m + 1) • 𝟙 _ -
              ((α_ V V (monTensPow V m)).inv ≫ (heckeR hq' n ▷ monTensPow V m) ≫
                (α_ V V (monTensPow V m)).hom) ≫ (V ◁ heckeStep hq' n m)) := rfl
      _ = q ^ (m + 1) • (V ◁ qExtToTensor hq' n (m + 1)) -
            ((q * quantumInteger q ((m + 1 : ℕ) : ℤ)) • 𝟙 _ - midFE) ≫
              (V ◁ qExtToTensor hq' n (m + 1)) := by
            rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, hterm2]
      _ = ((q ^ (m + 1) - q * quantumInteger q ((m + 1 : ℕ) : ℤ)) • 𝟙 _ + midFE) ≫
            (V ◁ qExtToTensor hq' n (m + 1)) := by
            rw [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
              Category.id_comp, sub_smul]
            abel
      _ = midEF ≫ (V ◁ qExtToTensor hq' n (m + 1)) := by
            rw [hpow_qint, show midFE = midEF + quantumInteger q (m : ℤ) • 𝟙 _ from hsw, neg_smul]
            have hcancel : -(quantumInteger q (m : ℤ) • 𝟙 (V ⊗ fundObj hq' n (m + 1))) +
                (midEF + quantumInteger q (m : ℤ) • 𝟙 (V ⊗ fundObj hq' n (m + 1))) = midEF := by
              abel
            rw [hcancel]
      _ = qExtMul hq' n 1 (m + 1) ≫ qExtComul hq' n 1 (m + 1) ≫
            (V ◁ qExtToTensor hq' n (m + 1)) := by
            rw [show midEF = qExtMul hq' n 1 (m + 1) ≫ qExtComul hq' n 1 (m + 1) from
              repLadderE_one_comp_repLadderF_zero hq' n (m + 1), Category.assoc]

/-- Exact Hecke-algebra formula for the $q$-antisymmetrizer:
$\pi_m \gg \iota_m = \mathrm{heckeAntisym}_m$. -/
theorem tensorToQExt_comp_qExtToTensor (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ m : ℕ,
      tensorToQExt hq.sub_inv_ne_zero n m ≫ qExtToTensor hq.sub_inv_ne_zero n m =
        heckeAntisym hq.sub_inv_ne_zero n m
  | 0 => by simp [tensorToQExt, qExtToTensor, heckeAntisym]
  | m + 1 => by
    let hq' := hq.sub_inv_ne_zero
    let V := fundObj hq' n 1
    have ih := tensorToQExt_comp_qExtToTensor hq n m
    have htr : (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm 1 m))).hom ≫
        (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm m 1))).hom = 𝟙 _ := by simp
    calc tensorToQExt hq' n (m + 1) ≫ qExtToTensor hq' n (m + 1)
        = (V ◁ tensorToQExt hq' n m) ≫
            (qExtMul hq' n 1 m ≫ qExtComul hq' n 1 m ≫ (V ◁ qExtToTensor hq' n m)) := by
            simp only [tensorToQExt, qExtToTensor, Category.assoc]
            rw [← Category.assoc (eqToIso _).hom, htr, Category.id_comp]
      _ = (V ◁ tensorToQExt hq' n m) ≫ (V ◁ qExtToTensor hq' n m) ≫ heckeStep hq' n m := by
            rw [← qExtToTensor_comp_heckeStep hq n m]
      _ = (V ◁ heckeAntisym hq' n m) ≫ heckeStep hq' n m := by
            rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih]

/-! ### 4. YBE Intertwining for `heckeAntisym` -/

private theorem commutesWithBraidOne_sub {hq : q - q⁻¹ ≠ 0} {v : Kˣ} {n m : ℕ}
    {f g : monTensPow (fundObj hq n 1) m ⟶ monTensPow (fundObj hq n 1) m}
    (hf : CommutesWithBraidOne (jimboRIso hq v n) f)
    (hg : CommutesWithBraidOne (jimboRIso hq v n) g) :
    CommutesWithBraidOne (jimboRIso hq v n) (f - g) := by
  unfold CommutesWithBraidOne at *
  have hL : fundObj hq n 1 ◁ (-g) = -(fundObj hq n 1 ◁ g) := by
    rw [← neg_one_smul K g, MonoidalLinear.whiskerLeft_smul, neg_one_smul]
  have hR : (-g) ▷ fundObj hq n 1 = -(g ▷ fundObj hq n 1) := by
    rw [← neg_one_smul K g, MonoidalLinear.smul_whiskerRight, neg_one_smul]
  rw [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, hL,
    Preadditive.add_comp, Preadditive.neg_comp, hf, hg, ← Preadditive.comp_neg,
    ← Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight, hR]

private theorem commutesWithBraidOne_smul {hq : q - q⁻¹ ≠ 0} {v : Kˣ} {n m : ℕ} (c : K)
    {f : monTensPow (fundObj hq n 1) m ⟶ monTensPow (fundObj hq n 1) m}
    (hf : CommutesWithBraidOne (jimboRIso hq v n) f) :
    CommutesWithBraidOne (jimboRIso hq v n) (c • f) := by
  unfold CommutesWithBraidOne at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, ← Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight]

private theorem commutesWithBraidLeft_sub {hq : q - q⁻¹ ≠ 0} {v : Kˣ} {n m : ℕ}
    {f g : monTensPow (fundObj hq n 1) m ⟶ monTensPow (fundObj hq n 1) m}
    (hf : CommutesWithBraidLeft (jimboRIso hq v n) f)
    (hg : CommutesWithBraidLeft (jimboRIso hq v n) g) :
    CommutesWithBraidLeft (jimboRIso hq v n) (f - g) := by
  intro p
  have hR : (-g) ▷ monTensPow (fundObj hq n 1) p = -(g ▷ monTensPow (fundObj hq n 1) p) := by
    rw [← neg_one_smul K g, MonoidalLinear.smul_whiskerRight, neg_one_smul]
  have hL : monTensPow (fundObj hq n 1) p ◁ (-g) = -(monTensPow (fundObj hq n 1) p ◁ g) := by
    rw [← neg_one_smul K g, MonoidalLinear.whiskerLeft_smul, neg_one_smul]
  rw [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, hR,
    Preadditive.add_comp, Preadditive.neg_comp, hf p, hg p, ← Preadditive.comp_neg,
    ← Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add, hL]

private theorem commutesWithBraidLeft_smul {hq : q - q⁻¹ ≠ 0} {v : Kˣ} {n m : ℕ} (c : K)
    {f : monTensPow (fundObj hq n 1) m ⟶ monTensPow (fundObj hq n 1) m}
    (hf : CommutesWithBraidLeft (jimboRIso hq v n) f) :
    CommutesWithBraidLeft (jimboRIso hq v n) (c • f) := by
  intro p
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf p, ← Linear.comp_smul,
    MonoidalLinear.whiskerLeft_smul]

private theorem heckeR_eq_smul_jimboRIso (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    heckeR hq n = (v : K) • (jimboRIso hq v n).hom := by
  rw [jimboRIso_hom, jimboR_def, smul_smul, mul_inv_cancel₀ v.ne_zero, one_smul]

private theorem heckeStep_comm_braidOne (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    ∀ m : ℕ, CommutesWithBraidOne (jimboRIso hq v n) (heckeStep hq n m)
  | 0 => commutesWithBraidOne_id _ 1
  | m + 1 => by
    unfold heckeStep
    refine commutesWithBraidOne_sub
      (commutesWithBraidOne_smul _ (commutesWithBraidOne_id _ (m + 2)))
      (commutesWithBraidOne_comp ?_
        (commutesWithBraidOne_whiskerLeft (heckeStep_comm_braidOne hq v n m)))
    rw [heckeR_eq_smul_jimboRIso hq v n, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    exact commutesWithBraidOne_smul (v : K)
      (commutesWithBraidOne_R (jimboRIso hq v n)
        (jimboRIso_hom hq v n ▸ jimboR_braid hq v n) m)

private theorem heckeStep_comm_braidLeft (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    ∀ m : ℕ, CommutesWithBraidLeft (jimboRIso hq v n) (heckeStep hq n m)
  | 0 => commutesWithBraidLeft_id _ 1
  | m + 1 => by
    unfold heckeStep
    refine commutesWithBraidLeft_sub
      (commutesWithBraidLeft_smul _ (commutesWithBraidLeft_id _ (m + 2)))
      (commutesWithBraidLeft_comp ?_
        (commutesWithBraidLeft_whiskerLeft (heckeStep_comm_braidLeft hq v n m)))
    rw [heckeR_eq_smul_jimboRIso hq v n, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    exact commutesWithBraidLeft_smul (v : K)
      (commutesWithBraidLeft_R (jimboRIso hq v n)
        (jimboRIso_hom hq v n ▸ jimboR_braid hq v n) m)

theorem heckeAntisym_comm_braidRight (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    ∀ m : ℕ, CommutesWithBraidRight (jimboRIso hq v n) (heckeAntisym hq n m) := by
  intro m
  apply commutesWithBraidRight_of_braidOne
  induction m with
  | zero => exact commutesWithBraidOne_id _ 0
  | succ m ih =>
    exact commutesWithBraidOne_comp (commutesWithBraidOne_whiskerLeft ih)
      (heckeStep_comm_braidOne hq v n m)

theorem heckeAntisym_comm_braidLeft (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    ∀ m : ℕ, CommutesWithBraidLeft (jimboRIso hq v n) (heckeAntisym hq n m)
  | 0 => commutesWithBraidLeft_id _ 0
  | m + 1 =>
    commutesWithBraidLeft_comp
      (commutesWithBraidLeft_whiskerLeft (heckeAntisym_comm_braidLeft hq v n m))
      (heckeStep_comm_braidLeft hq v n m)

end Antisymmetrizer

end Papers.arxiv_1210_6437

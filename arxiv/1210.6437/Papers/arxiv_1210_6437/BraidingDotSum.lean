/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotDiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identification of $\Phi_m^n(T_i \mathbf{1}_{\underline{k}})$ with `fundBraid` (Lemma 6.2.2)

Proves `fundBraidSum_eq_fundBraid` (including Lemma 6.2.2 `le:standardbraid`) and
`phiTruncFunctor_map_braidGenT` for all $m$, $i : \mathrm{Fin}(m - 1)$, and $n$-bounded weights.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotSumBridge

variable {K : Type u} [Field K]

/-- Helper: `fundTensorObj` of a length-2 tuple `![a, b]` is canonically isomorphic to
`fundObj a ⊗ fundObj b`. -/
def fundTensorTwoIso {q : K} (hq : q - q⁻¹ ≠ 0) (n a b : ℕ) :
    fundTensorObj hq n ![a, b] ≅ fundObj hq n a ⊗ fundObj hq n b :=
  (Iso.refl (fundObj hq n a) ⊗ᵢ ρ_ (fundObj hq n b))

/-- Helper: 3-tuple defined by direct pattern match on `j.1` so `natWeightAddR`,
`swapNatWeight`, and `fundTensorObj` reduce definitionally in $O(1)$ steps. -/
private abbrev finTriple (a b c : ℕ) : Fin 3 → ℕ :=
  fun j ↦ match j.1 with | 0 => a | 1 => b | _ => c

/-- Helper: integer 3-tuple defined by direct pattern match on `j.1`. -/
private abbrev intTriple (a b c : ℤ) : GlWeight 3 :=
  fun j ↦ match j.1 with | 0 => a | 1 => b | _ => c

/-- Helper: `fundTensorObj` of any length-3 weight `w : Fin 3 → ℕ` is canonically isomorphic to
`fundObj (w 0) ⊗ (fundObj (w 1) ⊗ fundObj (w 2))`. -/
private def fundTensorThreeIso' {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) (w : Fin 3 → ℕ) :
    fundTensorObj hq n w ≅ fundObj hq n (w 0) ⊗ (fundObj hq n (w 1) ⊗ fundObj hq n (w 2)) :=
  Iso.refl (fundObj hq n (w 0)) ⊗ᵢ (Iso.refl (fundObj hq n (w 1)) ⊗ᵢ ρ_ (fundObj hq n (w 2)))

private def fundTensorThreeIsoTo {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {a b c : ℕ} (w : Fin 3 → ℕ)
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c) :
    fundTensorObj hq n w ≅ fundObj hq n a ⊗ (fundObj hq n b ⊗ fundObj hq n c) :=
  fundTensorThreeIso' hq n w ≪≫
    (eqToIso (congrArg (fundObj hq n) h0) ⊗ᵢ
      (eqToIso (congrArg (fundObj hq n) h1) ⊗ᵢ eqToIso (congrArg (fundObj hq n) h2)))

private theorem eqToIso_fundTensorThreeIsoTo {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {a b c : ℕ}
    {w₁ w₂ : Fin 3 → ℕ} (h : w₁ = w₂)
    (h10 : w₁ 0 = a) (h11 : w₁ 1 = b) (h12 : w₁ 2 = c)
    (h20 : w₂ 0 = a) (h21 : w₂ 1 = b) (h22 : w₂ 2 = c) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom ≫
        (fundTensorThreeIsoTo hq n w₂ h20 h21 h22).hom =
      (fundTensorThreeIsoTo hq n w₁ h10 h11 h12).hom := by
  subst h; simp

private theorem fundVec_eq_symm_basisVec {q : K} {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (S : SubsetCard n k) :
    fundVec (hq := hq) S = (fundObjEquiv hq n k).symm (QExtMod.basisVec S) := by
  apply (fundObjEquiv hq n k).injective
  rw [fundObjEquiv_fundVec, LinearEquiv.apply_symm_apply]

private theorem map_eqToHom_sum {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

private theorem qExtMul_zero_left' {q : K} {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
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
  rw [LinearEquiv.apply_symm_apply, one_smul]
  have hcast : ∀ {a b : ℕ} (h : a = b) (T : SubsetCard n a),
      (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec T) =
        fundVec (hq := hq) ⟨T.1, T.2.trans h⟩ := fun h T ↦ by subst h; rfl
  rw [hcast (Nat.zero_add l).symm]
  congr 1; apply Subtype.ext; simp

private theorem qExtMul_zero_right' {q : K} {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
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

private theorem qExtMul_zero_left_id {q : K} {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    qExtMul hq n 0 l =
      ((fundObjZeroIso hq n).hom ▷ fundObj hq n l) ≫ (λ_ (fundObj hq n l)).hom ≫
        (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l).symm)).hom := by
  have h := congrArg (((fundObjZeroIso hq n).hom ▷ fundObj hq n l) ≫ ·)
    (qExtMul_zero_left' (hq := hq) n l)
  simpa only [tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp] using h

private theorem qExtMul_zero_right_id {q : K} {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    qExtMul hq n k 0 =
      (fundObj hq n k ◁ (fundObjZeroIso hq n).hom) ≫ (ρ_ (fundObj hq n k)).hom := by
  have h := congrArg ((fundObj hq n k ◁ (fundObjZeroIso hq n).hom) ≫ ·)
    (qExtMul_zero_right' (hq := hq) n k)
  simpa only [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] using h

private theorem qExtComul_zero_left_id {q : K} {hq : q - q⁻¹ ≠ 0} (n l : ℕ) :
    qExtComul hq n 0 l =
      (eqToIso (congrArg (fundObj hq n) (Nat.zero_add l))).hom ≫
        (λ_ (fundObj hq n l)).inv ≫ ((fundObjZeroIso hq n).inv ▷ fundObj hq n l) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [zero_mul, pow_zero, one_smul]
  rw [sum_eq_single_of_mem ⟨∅, mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩⟩ (mem_attach _ _)]
  · simp only [sdiff_empty, invCount_empty_right, Nat.cast_zero, neg_zero, zpow_zero, one_smul]
    rw [hom_hom_comp_apply, hom_hom_comp_apply]
    have hcast : ∀ {a b : ℕ} (h : a = b) (T : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec T) =
          fundVec (hq := hq) ⟨T.1, T.2.trans h⟩ := fun h T ↦ by subst h; rfl
    rw [hcast (Nat.zero_add l)]
    erw [FiniteHopfModuleCat.leftUnitor_inv_apply, FiniteHopfModuleCat.whiskerRight_tmul]
    rw [fundObjZeroIso_inv_apply, ← fundVec_eq_symm_basisVec]
  · intro T _ hne
    exact False.elim (hne (Subtype.ext (card_eq_zero.mp (mem_powersetCard.mp T.2).2)))

private theorem qExtComul_zero_right_id {q : K} {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    qExtComul hq n k 0 =
      (ρ_ (fundObj hq n k)).inv ≫ (fundObj hq n k ◁ (fundObjZeroIso hq n).inv) := by
  apply fundObj_ext; intro S
  rw [qExtComul_fundVec]
  simp only [mul_zero, pow_zero, one_smul]
  have hmem : (⟨S.1, mem_powersetCard.mpr ⟨Subset.rfl, S.2⟩⟩ :
      { T // T ∈ powersetCard k S.1 }) ∈ (powersetCard k S.1).attach := mem_attach _ _
  rw [sum_eq_single_of_mem _ hmem]
  · simp only [sdiff_self, Finset.bot_eq_empty]
    rw [invCount_empty_left, Nat.cast_zero, neg_zero, zpow_zero, one_smul, hom_hom_comp_apply]
    erw [FiniteHopfModuleCat.rightUnitor_inv_apply, FiniteHopfModuleCat.whiskerLeft_tmul]
    rw [fundObjZeroIso_inv_apply, ← fundVec_eq_symm_basisVec]
    congr 2
  · intro T _ hne
    have h := mem_powersetCard.mp T.2
    exact False.elim (hne (Subtype.ext (eq_of_subset_of_card_le h.1 (by rw [h.2, S.2]; omega))))

private theorem repLadderF_zero_left_eq_fundBraid {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) (n l : ℕ) :
    repLadderF hq.sub_inv_ne_zero n 0 l l ≫
        ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) (Nat.zero_add l))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) (Nat.sub_self l))).hom) =
      (fundBraid hq v n 0 l).hom := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderF_of_le hq' (le_refl l), fundBraid_zero_left]
  have hz : l - l = 0 := Nat.sub_self l
  have haux :
      ∀ {z : ℕ} (hz : z = 0),
        (fundObj hq' n 0 ◁
            ((eqToIso (congrArg (fundObj hq' n) (show l = l + z by omega))).hom ≫
              qExtComul hq' n l z)) ≫
          (α_ (fundObj hq' n 0) (fundObj hq' n l) (fundObj hq' n z)).inv ≫
          (qExtMul hq' n 0 l ▷ fundObj hq' n z) ≫
          ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add l))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) hz)).hom) =
        ((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l) ≫ (λ_ (fundObj hq' n l)).hom ≫
          (ρ_ (fundObj hq' n l)).inv ≫ (fundObj hq' n l ◁ (fundObjZeroIso hq' n).inv) := by
    intro z hz; subst hz
    rw [qExtComul_zero_right_id (hq := hq'), qExtMul_zero_left_id (hq := hq')]
    have h00 : (eqToIso (congrArg (fundObj hq' n) (show l = l + 0 by omega))).hom =
        𝟙 (fundObj hq' n l) := by simp
    rw [h00, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h1 : (fundObj hq' n 0 ◁ (fundObj hq' n l ◁ (fundObjZeroIso hq' n).inv)) ≫
        (α_ (fundObj hq' n 0) (fundObj hq' n l) (fundObj hq' n 0)).inv =
        (α_ (fundObj hq' n 0) (fundObj hq' n l) (𝟙_ _)).inv ≫
          ((fundObj hq' n 0 ⊗ fundObj hq' n l) ◁ (fundObjZeroIso hq' n).inv) :=
      associator_inv_naturality_right (fundObj hq' n 0) (fundObj hq' n l)
        (fundObjZeroIso hq' n).inv
    rw [← Category.assoc (fundObj hq' n 0 ◁ (_ ◁ _)), h1, Category.assoc]
    rw [← Category.assoc ((_ ⊗ _) ◁ _), whisker_exchange, Category.assoc]
    simp only [comp_whiskerRight, Category.assoc]
    have h2 :
        ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add l).symm)).hom ▷ 𝟙_ _) ≫
          (fundObj hq' n (0 + l) ◁ (fundObjZeroIso hq' n).inv) ≫
          ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add l))).hom ⊗ₘ
            (eqToIso (rfl : fundObj hq' n 0 = _)).hom) =
        fundObj hq' n l ◁ (fundObjZeroIso hq' n).inv := by
      rw [← tensorHom_id, ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp,
        id_tensorHom]
    rw [h2]
    have h3 :
        (fundObj hq' n 0 ◁ (ρ_ (fundObj hq' n l)).inv) ≫
          (α_ (fundObj hq' n 0) (fundObj hq' n l) (𝟙_ _)).inv ≫
          (((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l) ▷ 𝟙_ _) ≫
          ((λ_ (fundObj hq' n l)).hom ▷ 𝟙_ _) =
        ((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l) ≫
          (λ_ (fundObj hq' n l)).hom ≫ (ρ_ (fundObj hq' n l)).inv := by
      rw [← Category.assoc, ← rightUnitor_tensor_inv, ← Category.assoc,
        ← rightUnitor_inv_naturality, Category.assoc, ← rightUnitor_inv_naturality]
    rw [reassoc_of% h3]
  simpa only [Category.assoc] using haux hz

private theorem repLadderE_zero_right_eq_fundBraid {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) (n k : ℕ) :
    repLadderE hq.sub_inv_ne_zero n k 0 k ≫
        ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) (Nat.sub_self k))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) (Nat.zero_add k))).hom) =
      (fundBraid hq v n k 0).hom := by
  let hq' := hq.sub_inv_ne_zero
  rw [repLadderE_of_le hq' (le_refl k), fundBraid_zero_right]
  have hz : k - k = 0 := Nat.sub_self k
  have haux :
      ∀ {z : ℕ} (hz : z = 0),
        (((eqToIso (congrArg (fundObj hq' n) (show k = z + k by omega))).hom ≫
              qExtComul hq' n z k) ▷ fundObj hq' n 0) ≫
          (α_ (fundObj hq' n z) (fundObj hq' n k) (fundObj hq' n 0)).hom ≫
          (fundObj hq' n z ◁
            (qExtMul hq' n k 0 ≫
              (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm k 0))).hom)) ≫
          ((eqToIso (congrArg (fundObj hq' n) hz)).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (Nat.zero_add k))).hom) =
        (fundObj hq' n k ◁ (fundObjZeroIso hq' n).hom) ≫ (ρ_ (fundObj hq' n k)).hom ≫
          (λ_ (fundObj hq' n k)).inv ≫ ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k) := by
    intro z hz; subst hz
    rw [qExtComul_zero_left_id (hq := hq'), qExtMul_zero_right_id (hq := hq')]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h1 : (((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k) ▷ fundObj hq' n 0) ≫
        (α_ (fundObj hq' n 0) (fundObj hq' n k) (fundObj hq' n 0)).hom =
        (α_ (𝟙_ _) (fundObj hq' n k) (fundObj hq' n 0)).hom ≫
          ((fundObjZeroIso hq' n).inv ▷ (fundObj hq' n k ⊗ fundObj hq' n 0)) :=
      associator_naturality_left (fundObjZeroIso hq' n).inv (fundObj hq' n k)
        (fundObj hq' n 0)
    rw [← Category.assoc (((_ ▷ _) ▷ _)), h1, Category.assoc]
    rw [← Category.assoc (_ ▷ (_ ⊗ _)), ← whisker_exchange, Category.assoc]
    have h2 :
        ((fundObjZeroIso hq' n).inv ▷ (fundObj hq' n k ⊗ 𝟙_ _)) ≫
          (fundObj hq' n 0 ◁ (ρ_ (fundObj hq' n k)).hom) ≫
          (fundObj hq' n 0 ◁ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm k 0))).hom) ≫
          ((eqToIso (rfl : fundObj hq' n 0 = _)).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (Nat.zero_add k))).hom) =
        (𝟙_ _ ◁ (ρ_ (fundObj hq' n k)).hom) ≫ ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k) := by
      rw [← whisker_exchange_assoc]
      have hcast :
          (fundObj hq' n 0 ◁ (eqToIso (congrArg (fundObj hq' n) (Nat.add_comm k 0))).hom) ≫
            ((eqToIso (rfl : fundObj hq' n 0 = _)).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (Nat.zero_add k))).hom) =
            𝟙 (fundObj hq' n 0 ⊗ fundObj hq' n k) := by
        rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
        simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id,
          MonoidalCategory.id_tensorHom_id]
        rfl
      rw [hcast, Category.comp_id]
    rw [h2]
    have h3 :
        ((eqToIso (congrArg (fundObj hq' n) (show k = 0 + k by omega))).hom ▷
            fundObj hq' n 0) ≫
          ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add k))).hom ▷ fundObj hq' n 0) ≫
          ((λ_ (fundObj hq' n k)).inv ▷ fundObj hq' n 0) ≫
          (α_ (𝟙_ _) (fundObj hq' n k) (fundObj hq' n 0)).hom ≫
          (𝟙_ _ ◁ (fundObj hq' n k ◁ (fundObjZeroIso hq' n).hom)) ≫
          (𝟙_ _ ◁ (ρ_ (fundObj hq' n k)).hom) =
        (fundObj hq' n k ◁ (fundObjZeroIso hq' n).hom) ≫
          (ρ_ (fundObj hq' n k)).hom ≫ (λ_ (fundObj hq' n k)).inv := by
      rw [← comp_whiskerRight_assoc]
      simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, id_whiskerRight, Category.id_comp]
      have htri : ((λ_ (fundObj hq' n k)).inv ▷ fundObj hq' n 0) ≫
          (α_ (𝟙_ _) (fundObj hq' n k) (fundObj hq' n 0)).hom =
          (λ_ (fundObj hq' n k ⊗ fundObj hq' n 0)).inv :=
        (leftUnitor_tensor_inv (fundObj hq' n k) (fundObj hq' n 0)).symm
      rw [← Category.assoc ((λ_ _).inv ▷ _), htri, ← MonoidalCategory.whiskerLeft_comp,
        ← leftUnitor_inv_naturality]
      simp only [Category.assoc]
    rw [reassoc_of% h3]
  simpa only [Category.assoc] using haux hz

private theorem conj_rightUnitor {q : K} {n : ℕ}
    {A B C D : FiniteHopfModuleCat K (UqSl K q n)} (f : A ⊗ B ⟶ C ⊗ D) :
    (A ◁ (ρ_ B).inv) ≫ (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ C D (𝟙_ _)).hom ≫
        (C ◁ (ρ_ D).hom) = f := by
  rw [← Category.assoc, ← rightUnitor_tensor_inv, ← Category.assoc,
    ← rightUnitor_inv_naturality, Category.assoc, ← rightUnitor_tensor_hom, Iso.inv_hom_id,
    Category.comp_id]

private theorem push_rightUnitor {q : K} {n : ℕ}
    {A B C D : FiniteHopfModuleCat K (UqSl K q n)} (f : A ⊗ B ⟶ C ⊗ D) :
    (A ◁ (ρ_ B).inv) ≫ (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ C D (𝟙_ _)).hom =
      f ≫ (C ◁ (ρ_ D).inv) := by
  rw [← Category.assoc, ← rightUnitor_tensor_inv, ← Category.assoc,
    ← rightUnitor_inv_naturality, Category.assoc, rightUnitor_tensor_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem push_right_iso {q : K} {n : ℕ}
    {A B C D E F : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ C ⊗ D) (g : E ⟶ F) :
    (A ◁ (B ◁ g)) ≫ (α_ A B F).inv ≫ (f ▷ F) ≫ (α_ C D F).hom =
      ((α_ A B E).inv ≫ (f ▷ E) ≫ (α_ C D E).hom) ≫ (C ◁ (D ◁ g)) := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]
  simp only [Category.assoc]

private theorem cancel_right_iso {q : K} {n : ℕ}
    {A B C D E F : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ C ⊗ D) (e : E ≅ F) :
    (A ◁ (B ◁ e.inv)) ≫ (α_ A B E).inv ≫ (f ▷ E) ≫ (α_ C D E).hom ≫ (C ◁ (D ◁ e.hom)) =
      (α_ A B F).inv ≫ (f ▷ F) ≫ (α_ C D F).hom := by
  rw [reassoc_of% push_right_iso f e.inv, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

private theorem fundTensorTwoIso_conj_braidSum {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) (n a b : ℕ) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorTwoIso hq' n a b).inv ≫
      repTensorBraidSumAdj hq v n ![a, b] ⟨0, Nat.succ_pos _⟩ ≫
      (eqToIso (congrArg (fundTensorObj hq' n)
        (show swapNatWeight ![a, b] ⟨0, Nat.succ_pos _⟩ = ![b, a] by
          ext j; fin_cases j <;> simp [swapNatWeight, finCons_zero]))).hom ≫
      (fundTensorTwoIso hq' n b a).hom =
    fundBraidSum hq v n a b := by
  let hq' := hq.sub_inv_ne_zero
  have hsw : swapNatWeight ![a, b] ⟨0, Nat.succ_pos _⟩ = ![b, a] := by
    ext j; fin_cases j <;> simp [swapNatWeight, finCons_zero]
  refine (congrArg (fun g ↦ (fundTensorTwoIso hq' n a b).inv ≫
    repTensorBraidSumAdj hq v n ![a, b] ⟨0, Nat.succ_pos _⟩ ≫ g ≫
    (fundTensorTwoIso hq' n b a).hom) (eqToIso_fundTensorObj_succ2 hq' hsw)).trans ?_
  rw [repTensorBraidSumAdj_zero_idx]
  change (fundObj hq' n a ◁ (ρ_ (fundObj hq' n b)).inv) ≫
    ((α_ (fundObj hq' n a) (fundObj hq' n b) (𝟙_ _)).inv ≫
      (fundBraidSum hq v n a b ▷ 𝟙_ _) ≫
      (α_ (fundObj hq' n b) (fundObj hq' n a) (𝟙_ _)).hom) ≫
    (𝟙 (fundObj hq' n b) ⊗ₘ (𝟙 (fundObj hq' n a) ⊗ₘ 𝟙 (𝟙_ _))) ≫
    (fundObj hq' n b ◁ (ρ_ (fundObj hq' n a)).hom) = fundBraidSum hq v n a b
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.assoc]
  exact conj_rightUnitor (fundBraidSum hq v n a b)

private theorem conj_repTensorLadderFDiv {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) (i : Fin (m - 1)) (r : ℕ) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).inv ≫
      repTensorLadderFDiv hq n w₁ i r ≫
      (eqToIso (congrArg (fundTensorObj hq n) (congrArg (fun z ↦ natWeightAddR z i r) h))).hom =
    repTensorLadderFDiv hq n w₂ i r := by subst h; simp

private theorem conj_repTensorLadderEDiv {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) (i : Fin (m - 1)) (r : ℕ) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).inv ≫
      repTensorLadderEDiv hq n w₁ i r ≫
      (eqToIso (congrArg (fundTensorObj hq n) (congrArg (fun z ↦ natWeightSubR z i r) h))).hom =
    repTensorLadderEDiv hq n w₂ i r := by subst h; simp

private theorem conj_repTensorBraidSumAdj {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n m : ℕ} {w₁ w₂ : Fin m → ℕ} (h : w₁ = w₂) (i : Fin (m - 1)) :
    (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).inv ≫
      repTensorBraidSumAdj hq v n w₁ i ≫
      (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
        (congrArg (fun z ↦ swapNatWeight z i) h))).hom =
    repTensorBraidSumAdj hq v n w₂ i := by subst h; simp

private theorem eqToIso_trans_conj2 {C : Type*} [Category C]
    {A B A' B₁ B' : C} {eA : A = A'} {eB₁ : B = B₁} {eB₂ : B₁ = B'} {f : A ⟶ B} {g : A' ⟶ B'}
    (h : (eqToIso eA).inv ≫ f ≫ (eqToIso eB₁).hom ≫ (eqToIso eB₂).hom = g)
    {A'' B'' : C} {eA' : A' = A''} {eB' : B' = B''} {g' : A'' ⟶ B''}
    (h' : (eqToIso eA').inv ≫ g ≫ (eqToIso eB').hom = g') :
    (eqToIso (eA.trans eA')).inv ≫ f ≫ (eqToIso ((eB₁.trans eB₂).trans eB')).hom = g' := by
  subst eA eB₁ eB₂ eA' eB'; simp_all

private theorem eqToIso_comp3 {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : C}
    {e₀ : A₀ = B₀} {e₁ e₁' : A₁ = B₁} {e₂ e₂' : A₂ = B₂} {e₃ : A₃ = B₃}
    {f₁ : A₀ ⟶ A₁} {f₂ : A₁ ⟶ A₂} {f₃ : A₂ ⟶ A₃}
    {g₁ : B₀ ⟶ B₁} {g₂ : B₁ ⟶ B₂} {g₃ : B₂ ⟶ B₃}
    (h₁ : (eqToIso e₀).inv ≫ f₁ ≫ (eqToIso e₁).hom = g₁)
    (h₂ : (eqToIso e₁').inv ≫ f₂ ≫ (eqToIso e₂).hom = g₂)
    (h₃ : (eqToIso e₂').inv ≫ f₃ ≫ (eqToIso e₃).hom = g₃) :
    (eqToIso e₀).inv ≫ (f₁ ≫ f₂ ≫ f₃) ≫ (eqToIso e₃).hom = g₁ ≫ g₂ ≫ g₃ := by
  subst e₀ e₁ e₂ e₃; simp_all

private theorem eqToIso_comp3_eqToHom {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ A₃' B₀ B₁ B₂ B₃ B₃' : C}
    {e₀ : A₀ = B₀} {e₁ e₁' : A₁ = B₁} {e₂ e₂' : A₂ = B₂}
    {e₃ : A₃ = B₃} {e₃' : A₃ = A₃'} {e₃'' : A₃' = B₃'} {eB₃ : B₃ = B₃'}
    {f₁ : A₀ ⟶ A₁} {f₂ : A₁ ⟶ A₂} {f₃ : A₂ ⟶ A₃}
    {g₁ : B₀ ⟶ B₁} {g₂ : B₁ ⟶ B₂} {g₃ : B₂ ⟶ B₃}
    (h₁ : (eqToIso e₀).inv ≫ f₁ ≫ (eqToIso e₁).hom = g₁)
    (h₂ : (eqToIso e₁').inv ≫ f₂ ≫ (eqToIso e₂).hom = g₂)
    (h₃ : (eqToIso e₂').inv ≫ f₃ ≫ (eqToIso e₃).hom = g₃) :
    (eqToIso e₀).inv ≫ (f₁ ≫ f₂ ≫ f₃ ≫ eqToHom e₃') ≫ (eqToIso e₃'').hom =
      g₁ ≫ g₂ ≫ g₃ ≫ (eqToIso eB₃).hom := by
  subst e₀ e₁ e₂ e₃ e₃' eB₃; simp_all

/-- Base case $k = 0$: `fundBraidSum 0 l = (fundBraid 0 l).hom` for all $l \le n$. -/
theorem fundBraidSum_zero_left {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {n l : ℕ} (hl : l ≤ n) :
    fundBraidSum hq v n 0 l = (fundBraid hq v n 0 l).hom := by
  let hq' := hq.sub_inv_ne_zero
  let k : GlWeight 2 := ![0, (l : ℤ)]
  have hk : IsNBounded n k := by
    intro j; fin_cases j <;> simp [k, hl]
  have hphi := phiTruncFunctor_map_braidGenT_eq_sum hq v ⟨0, Nat.succ_pos _⟩ k hk
  have hzero := braidGenT_zero_left hq v (n := n) ⟨0, Nat.succ_pos _⟩ k hk (by simp [k])
  rw [hzero] at hphi
  have hE := phiTruncFunctor_map_dotTruncE hq ⟨0, Nat.succ_pos _⟩ l k hk (by
    have hk' := (isNBounded_swapWeight ⟨0, Nat.succ_pos _⟩ k).mpr hk
    convert hk' using 1
    ext j; fin_cases j <;>
      simp [k, swapWeight, simpleRoot, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply])
  have htoNat : (fun j : Fin 2 ↦ (k j).toNat) = ![0, l] := by
    ext j; fin_cases j <;> simp [k]
  have hconj :
      (fundTensorTwoIso hq' n 0 l).inv ≫
        (eqToIso (congrArg (fundTensorObj hq' n) htoNat.symm)).hom ≫
        repTensorBraidSumAdj hq v n (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (show swapNatWeight (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ = ![l, 0] by
            rw [htoNat]; ext j; fin_cases j <;>
              simp [swapNatWeight, finCons_zero]))).hom ≫
        (fundTensorTwoIso hq' n l 0).hom =
      fundBraidSum hq v n 0 l := by
    generalize htoNat = hh
    revert hh; generalize (fun j : Fin 2 ↦ (k j).toNat) = w; intro hh; subst hh
    simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using
      fundTensorTwoIso_conj_braidSum hq v n 0 l
  rw [← hconj, ← hphi]
  have hk1_toNat : (k ⟨1, by omega⟩).toNat = l := by simp [k]
  have hwt_sw : k + (k ⟨1, by omega⟩).toNat • simpleRoot ⟨0, Nat.succ_pos _⟩ =
      swapWeight ⟨0, Nat.succ_pos _⟩ k := by
    have hl_nn : 0 ≤ k ⟨1, by omega⟩ := (hk ⟨1, by omega⟩).1
    have hpair : -((k ⟨1, by omega⟩).toNat : ℤ) + ((0 : ℕ) : ℤ) =
        weightPairing k ⟨0, Nat.succ_pos _⟩ := by
      simp [weightPairing, k]
    simpa only [zero_smul, sub_zero] using swapWeight_eq_add_sub ⟨0, Nat.succ_pos _⟩ k hpair
  have hfm : (phiTruncFunctor hq 2 n).map (eqToHom (congrArg (dotTruncObj 2 n) hwt_sw)) =
      eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) :=
    map_eqToHom_sum (phiTruncFunctor hq 2 n) _
  simp only [CategoryTheory.Functor.map_comp, hfm, Category.assoc]
  have hsub : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq 2 n).map (dotTruncE ⟨0, Nat.succ_pos _⟩ (k ⟨1, by omega⟩).toNat k) ≫
      eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq
        ((isNBounded_swapWeight ⟨0, Nat.succ_pos _⟩ k).mpr hk))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight ⟨0, Nat.succ_pos _⟩ k))).hom =
      repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ l ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (by
          ext j; rw [natWeightAddR_apply, swapNatWeight_apply]
          fin_cases j <;> simp [k]))).hom := by
    have heq : (phiTruncFunctor hq 2 n).map
        (dotTruncE ⟨0, Nat.succ_pos _⟩ (k ⟨1, by omega⟩).toNat k) ≫
        eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) =
      (phiTruncFunctor hq 2 n).map (dotTruncE ⟨0, Nat.succ_pos _⟩ l k) ≫
        eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n)
          (hk1_toNat ▸ hwt_sw))) := by
      cases hk1_toNat; rfl
    rw [← Category.assoc ((phiTruncFunctor hq 2 n).map _), heq]
    have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n) (show
      natWeightAddR (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ l =
        swapNatWeight (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ by
      ext j; rw [natWeightAddR_apply, swapNatWeight_apply]
      fin_cases j <;> simp [k]))).hom) hE
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans] at hpost ⊢
    exact hpost
  rw [reassoc_of% hsub]
  rw [← repLadderF_zero_left_eq_fundBraid hq v n l]
  have hwt2 : natWeightAddR ![0, l] ⟨0, Nat.succ_pos _⟩ l = ![l, 0] := by
    ext j; fin_cases j <;> simp [natWeightAddR, finCons_zero]
  have htrans : (eqToIso (congrArg (fundTensorObj hq' n) htoNat.symm)).hom ≫
      repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ l ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (show
        natWeightAddR (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ l =
          swapNatWeight (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ by
        ext j; rw [natWeightAddR_apply, swapNatWeight_apply]
        fin_cases j <;> simp [k]))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (show
        swapNatWeight (fun j ↦ (k j).toNat) ⟨0, Nat.succ_pos _⟩ = ![l, 0] by
        rw [htoNat]; ext j; fin_cases j <;> simp [swapNatWeight, finCons_zero]))).hom =
      repTensorLadderFDiv hq' n ![0, l] ⟨0, Nat.succ_pos _⟩ l ≫
        (eqToIso (congrArg (fundTensorObj hq' n) hwt2)).hom := by
    have hc := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n) hwt2)).hom)
      (conj_repTensorLadderFDiv hq' htoNat ⟨0, Nat.succ_pos _⟩ l)
    simpa only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans] using hc
  rw [reassoc_of% htrans]
  refine (congrArg (fun g ↦ (fundTensorTwoIso hq' n 0 l).inv ≫
    repTensorLadderFDiv hq' n ![0, l] ⟨0, Nat.succ_pos _⟩ l ≫ g ≫
    (fundTensorTwoIso hq' n l 0).hom) (eqToIso_fundTensorObj_succ2 hq' hwt2)).trans ?_
  rw [repTensorLadderFDiv_zero_idx]
  change (fundObj hq' n 0 ◁ (ρ_ (fundObj hq' n l)).inv) ≫
    ((α_ (fundObj hq' n 0) (fundObj hq' n l) (𝟙_ _)).inv ≫
      (repLadderF hq' n 0 l l ▷ 𝟙_ _) ≫
      (α_ (fundObj hq' n (0 + l)) (fundObj hq' n (l - l)) (𝟙_ _)).hom) ≫
    ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add l))).hom ⊗ₘ
      ((eqToIso (congrArg (fundObj hq' n) (Nat.sub_self l))).hom ⊗ₘ 𝟙 (𝟙_ _))) ≫
    (fundObj hq' n l ◁ (ρ_ (fundObj hq' n 0)).hom) = _
  simp only [Category.assoc]
  rw [← associator_naturality_assoc, ← Category.assoc (_ ▷ _), tensorHom_id,
    ← comp_whiskerRight]
  exact conj_rightUnitor _

/-- Base case $l = 0$: `fundBraidSum k 0 = (fundBraid k 0).hom` for all $k \le n$. -/
theorem fundBraidSum_zero_right {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {n k : ℕ} (hk_le : k ≤ n) :
    fundBraidSum hq v n k 0 = (fundBraid hq v n k 0).hom := by
  let hq' := hq.sub_inv_ne_zero
  let w : GlWeight 2 := ![(k : ℤ), 0]
  have hw : IsNBounded n w := by
    intro j; fin_cases j <;> simp [w, hk_le]
  have hphi := phiTruncFunctor_map_braidGenT_eq_sum hq v ⟨0, Nat.succ_pos _⟩ w hw
  have hzero := braidGenT_zero_right hq v (n := n) ⟨0, Nat.succ_pos _⟩ w hw (by simp [w])
  rw [hzero] at hphi
  have hF := phiTruncFunctor_map_dotTruncF hq ⟨0, Nat.succ_pos _⟩ k w hw (by
    have hw' := (isNBounded_swapWeight ⟨0, Nat.succ_pos _⟩ w).mpr hw
    convert hw' using 1
    ext j; fin_cases j <;>
      simp [w, swapWeight, simpleRoot, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply])
  have htoNat : (fun j : Fin 2 ↦ (w j).toNat) = ![k, 0] := by
    ext j; fin_cases j <;> simp [w]
  have hconj :
      (fundTensorTwoIso hq' n k 0).inv ≫
        (eqToIso (congrArg (fundTensorObj hq' n) htoNat.symm)).hom ≫
        repTensorBraidSumAdj hq v n (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (show swapNatWeight (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ = ![0, k] by
            rw [htoNat]; ext j; fin_cases j <;>
              simp [swapNatWeight, finCons_zero]))).hom ≫
        (fundTensorTwoIso hq' n 0 k).hom =
      fundBraidSum hq v n k 0 := by
    generalize htoNat = hh
    revert hh; generalize (fun j : Fin 2 ↦ (w j).toNat) = w'; intro hh; subst hh
    simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using
      fundTensorTwoIso_conj_braidSum hq v n k 0
  rw [← hconj, ← hphi]
  have hw0_toNat : (w ⟨0, by omega⟩).toNat = k := by simp [w]
  have hwt_sw : w - (w ⟨0, by omega⟩).toNat • simpleRoot ⟨0, Nat.succ_pos _⟩ =
      swapWeight ⟨0, Nat.succ_pos _⟩ w := by
    have ha_nn : 0 ≤ w ⟨0, by omega⟩ := (hw ⟨0, by omega⟩).1
    have hpair : -((0 : ℕ) : ℤ) + ((w ⟨0, by omega⟩).toNat : ℤ) =
        weightPairing w ⟨0, Nat.succ_pos _⟩ := by
      simp [weightPairing, w]
    simpa only [zero_smul, add_zero] using swapWeight_eq_sub_add ⟨0, Nat.succ_pos _⟩ w hpair
  have hfm : (phiTruncFunctor hq 2 n).map (eqToHom (congrArg (dotTruncObj 2 n) hwt_sw)) =
      eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) :=
    map_eqToHom_sum (phiTruncFunctor hq 2 n) _
  simp only [CategoryTheory.Functor.map_comp, hfm, Category.assoc]
  have hsub : (eqToIso (phiTruncFunctor_obj_eq hq hw)).inv ≫
      (phiTruncFunctor hq 2 n).map (dotTruncF ⟨0, Nat.succ_pos _⟩ (w ⟨0, by omega⟩).toNat w) ≫
      eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq
        ((isNBounded_swapWeight ⟨0, Nat.succ_pos _⟩ w).mpr hw))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight ⟨0, Nat.succ_pos _⟩ w))).hom =
      repTensorLadderEDiv hq' n (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ k ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (by
          ext j; rw [natWeightSubR_apply, swapNatWeight_apply]
          fin_cases j <;> simp [w]))).hom := by
    have heq : (phiTruncFunctor hq 2 n).map
        (dotTruncF ⟨0, Nat.succ_pos _⟩ (w ⟨0, by omega⟩).toNat w) ≫
        eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n) hwt_sw)) =
      (phiTruncFunctor hq 2 n).map (dotTruncF ⟨0, Nat.succ_pos _⟩ k w) ≫
        eqToHom (congrArg (phiTruncFunctor hq 2 n).obj (congrArg (dotTruncObj 2 n)
          (hw0_toNat ▸ hwt_sw))) := by
      cases hw0_toNat; rfl
    rw [← Category.assoc ((phiTruncFunctor hq 2 n).map _), heq]
    have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n) (show
      natWeightSubR (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ k =
        swapNatWeight (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ by
      ext j; rw [natWeightSubR_apply, swapNatWeight_apply]
      fin_cases j <;> simp [w]))).hom) hF
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans] at hpost ⊢
    exact hpost
  rw [reassoc_of% hsub]
  rw [← repLadderE_zero_right_eq_fundBraid hq v n k]
  have hwt2 : natWeightSubR ![k, 0] ⟨0, Nat.succ_pos _⟩ k = ![0, k] := by
    ext j; fin_cases j <;> simp [natWeightSubR, finCons_zero]
  have htrans : (eqToIso (congrArg (fundTensorObj hq' n) htoNat.symm)).hom ≫
      repTensorLadderEDiv hq' n (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ k ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (show
        natWeightSubR (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ k =
          swapNatWeight (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ by
        ext j; rw [natWeightSubR_apply, swapNatWeight_apply]
        fin_cases j <;> simp [w]))).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (show
        swapNatWeight (fun j ↦ (w j).toNat) ⟨0, Nat.succ_pos _⟩ = ![0, k] by
        rw [htoNat]; ext j; fin_cases j <;> simp [swapNatWeight, finCons_zero]))).hom =
      repTensorLadderEDiv hq' n ![k, 0] ⟨0, Nat.succ_pos _⟩ k ≫
        (eqToIso (congrArg (fundTensorObj hq' n) hwt2)).hom := by
    have hc := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n) hwt2)).hom)
      (conj_repTensorLadderEDiv hq' htoNat ⟨0, Nat.succ_pos _⟩ k)
    simpa only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans] using hc
  rw [reassoc_of% htrans]
  refine (congrArg (fun g ↦ (fundTensorTwoIso hq' n k 0).inv ≫
    repTensorLadderEDiv hq' n ![k, 0] ⟨0, Nat.succ_pos _⟩ k ≫ g ≫
    (fundTensorTwoIso hq' n 0 k).hom) (eqToIso_fundTensorObj_succ2 hq' hwt2)).trans ?_
  rw [repTensorLadderEDiv_zero_idx]
  change (fundObj hq' n k ◁ (ρ_ (fundObj hq' n 0)).inv) ≫
    ((α_ (fundObj hq' n k) (fundObj hq' n 0) (𝟙_ _)).inv ≫
      (repLadderE hq' n k 0 k ▷ 𝟙_ _) ≫
      (α_ (fundObj hq' n (k - k)) (fundObj hq' n (0 + k)) (𝟙_ _)).hom) ≫
    ((eqToIso (congrArg (fundObj hq' n) (Nat.sub_self k))).hom ⊗ₘ
      ((eqToIso (congrArg (fundObj hq' n) (Nat.zero_add k))).hom ⊗ₘ 𝟙 (𝟙_ _))) ≫
    (fundObj hq' n 0 ◁ (ρ_ (fundObj hq' n k)).hom) = _
  simp only [Category.assoc]
  rw [← associator_naturality_assoc, ← Category.assoc (_ ▷ _), tensorHom_id,
    ← comp_whiskerRight]
  exact conj_rightUnitor _

/-- **Lemma 6.2.2 (`le:standardbraid`)**: on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$,
$\Phi_2^n(T_0 \mathbf{1}_{(1, 1)}) = \mathrm{fundBraid}_{1, 1} = \mathrm{jimboR}$. -/
theorem fundBraidSum_one_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {n : ℕ} (hn : 1 ≤ n) :
    fundBraidSum hq v n 1 1 = (fundBraid hq v n 1 1).hom := by
  let hq' := hq.sub_inv_ne_zero
  rw [fundBraid_one_one, jimboR_def, heckeR_def, fundBraidSum_def]
  have hsc : (-1 : K) ^ (((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) *
      (u : K) ^ ((1 : ℕ) : ℤ) * (v : K) ^ (-(((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ))) =
      (u : K) * (v : K)⁻¹ := by
    simp
  rw [hsc]
  have hinner : ∀ A ∈ range (n + 1),
      (∑ B ∈ range (n + 1),
        if h : -(A : ℤ) + (B : ℤ) = ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) ∧ B ≤ 1 then
          (-(u : K)) ^ (-(B : ℤ)) •
            (repLadderE hq' n 1 1 B ≫ repLadderF hq' n (1 - B) (1 + B) A ≫
              ((eqToIso (congrArg (fundObj hq' n) (show 1 - B + A = 1 by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n) (show 1 + B - A = 1 by omega))).hom))
        else 0) =
      if hA : A ≤ 1 then
        (-(u : K)) ^ (-(A : ℤ)) •
          (repLadderE hq' n 1 1 A ≫ repLadderF hq' n (1 - A) (1 + A) A ≫
            ((eqToIso (congrArg (fundObj hq' n) (show 1 - A + A = 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (show 1 + A - A = 1 by omega))).hom))
      else 0 := by
    intro A hA
    simp only [mem_range] at hA
    by_cases hA1 : A ≤ 1
    · rw [Finset.sum_eq_single A]
      · simp [hA1]
      · intro B _ hBA
        split_ifs with hc
        · omega
        · rfl
      · intro hnot; exact False.elim (hnot (mem_range.mpr (by omega)))
    · rw [dite_eq_right_of_eq_false (eq_false hA1)]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      split_ifs with hc
      · omega
      · rfl
  rw [Finset.sum_congr rfl hinner,
    ← Finset.sum_subset (Finset.range_mono (show 2 ≤ n + 1 by omega))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_le, le_refl, ↓reduceDIte, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
      Nat.cast_one, zpow_neg_one, inv_neg, neg_smul, ← sub_eq_add_neg,
      repLadderE_zero, repLadderF_zero, eqToIso_refl, Iso.refl_hom,
      MonoidalCategory.id_tensorHom_id, Category.comp_id, smul_sub, smul_smul]
    congr 1
    · congr 1; ring
    · congr 1
      have hu : (u : K) ≠ 0 := u.ne_zero
      field_simp [hu]
  · intro A _ hA
    simp only [mem_range, not_lt] at hA
    simp [show ¬ (A ≤ 1) by omega]

/-- Helper: `repLadderF a 1 1` is `qExtMul a 1` up to `fundObjZeroIso` on the right. -/
private theorem repLadderF_one_right {q : K} (hq : q - q⁻¹ ≠ 0) (n a : ℕ) :
    repLadderF hq n a 1 1 =
      qExtMul hq n a 1 ≫ (ρ_ (fundObj hq n (a + 1))).inv ≫
        (fundObj hq n (a + 1) ◁ (fundObjZeroIso hq n).inv) := by
  rw [repLadderF_of_le hq (le_refl 1), qExtComul_zero_right_id (hq := hq)]
  have h00 : (eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le (le_refl 1)).symm)).hom =
      𝟙 (fundObj hq n 1) := by simp
  rw [h00, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h1 : (fundObj hq n a ◁ (fundObj hq n 1 ◁ (fundObjZeroIso hq n).inv)) ≫
      (α_ (fundObj hq n a) (fundObj hq n 1) (fundObj hq n 0)).inv =
      (α_ (fundObj hq n a) (fundObj hq n 1) (𝟙_ _)).inv ≫
        ((fundObj hq n a ⊗ fundObj hq n 1) ◁ (fundObjZeroIso hq n).inv) :=
    associator_inv_naturality_right (fundObj hq n a) (fundObj hq n 1)
      (fundObjZeroIso hq n).inv
  rw [← Category.assoc (fundObj hq n a ◁ (_ ◁ _)), h1, Category.assoc]
  have h10 : (fundObj hq n a ⊗ fundObj hq n 1) ◁ (fundObjZeroIso hq n).inv ≫
      qExtMul hq n a 1 ▷ fundObj hq n (1 - 1) =
      (qExtMul hq n a 1 ▷ 𝟙_ _) ≫ (fundObj hq n (a + 1) ◁ (fundObjZeroIso hq n).inv) :=
    whisker_exchange (qExtMul hq n a 1) (fundObjZeroIso hq n).inv
  rw [h10]
  have htri : (fundObj hq n a ◁ (ρ_ (fundObj hq n 1)).inv) ≫
      (α_ (fundObj hq n a) (fundObj hq n 1) (𝟙_ _)).inv =
      (ρ_ (fundObj hq n a ⊗ fundObj hq n 1)).inv :=
    (rightUnitor_tensor_inv (fundObj hq n a) (fundObj hq n 1)).symm
  rw [← Category.assoc, ← Category.assoc, htri, Category.assoc,
    ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality, Category.assoc]

private theorem fundTensorThree_braid_i0 {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n : ℕ} (w : Fin 3 → ℕ) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorThreeIso' hq' n w).inv ≫
      repTensorBraidSumAdj hq v n w ⟨0, by omega⟩ ≫
      (fundTensorThreeIso' hq' n (swapNatWeight w ⟨0, by omega⟩)).hom =
    (α_ (fundObj hq' n (w 0)) (fundObj hq' n (w 1)) (fundObj hq' n (w 2))).inv ≫
      (fundBraidSum hq v n (w 0) (w 1) ▷ fundObj hq' n (w 2)) ≫
      (α_ (fundObj hq' n (w 1)) (fundObj hq' n (w 0)) (fundObj hq' n (w 2))).hom := by
  let hq' := hq.sub_inv_ne_zero
  dsimp only
  rw [repTensorBraidSumAdj_zero_idx]
  change (fundObj hq' n (w 0) ◁ (fundObj hq' n (w 1) ◁ (ρ_ (fundObj hq' n (w 2))).inv)) ≫
      ((α_ (fundObj hq' n (w 0)) (fundObj hq' n (w 1)) (fundObj hq' n (w 2) ⊗ 𝟙_ _)).inv ≫
        (fundBraidSum hq v n (w 0) (w 1) ▷ (fundObj hq' n (w 2) ⊗ 𝟙_ _)) ≫
        (α_ (fundObj hq' n (w 1)) (fundObj hq' n (w 0)) (fundObj hq' n (w 2) ⊗ 𝟙_ _)).hom) ≫
      (fundObj hq' n (w 1) ◁ (fundObj hq' n (w 0) ◁ (ρ_ (fundObj hq' n (w 2))).hom)) = _
  simp only [Category.assoc]
  exact cancel_right_iso (fundBraidSum hq v n (w 0) (w 1)) (ρ_ (fundObj hq' n (w 2)))

private theorem fundTensorThree_braid_i1 {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n : ℕ} (w : Fin 3 → ℕ) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorThreeIso' hq' n w).inv ≫
      repTensorBraidSumAdj hq v n w ⟨1, by omega⟩ ≫
      (fundTensorThreeIso' hq' n (swapNatWeight w ⟨1, by omega⟩)).hom =
    fundObj hq' n (w 0) ◁ fundBraidSum hq v n (w 1) (w 2) := by
  let hq' := hq.sub_inv_ne_zero
  dsimp only
  rw [repTensorBraidSumAdj_succ_idx, repTensorBraidSumAdj_zero_idx]
  change (fundObj hq' n (w 0) ◁ (fundObj hq' n (w 1) ◁ (ρ_ (fundObj hq' n (w 2))).inv)) ≫
      (fundObj hq' n (w 0) ◁ ((α_ (fundObj hq' n (w 1)) (fundObj hq' n (w 2)) (𝟙_ _)).inv ≫
        (fundBraidSum hq v n (w 1) (w 2) ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n (w 2)) (fundObj hq' n (w 1)) (𝟙_ _)).hom)) ≫
      (fundObj hq' n (w 0) ◁ (fundObj hq' n (w 2) ◁ (ρ_ (fundObj hq' n (w 1))).hom)) = _
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fundObj hq' n (w 0) ◁ ·) (conj_rightUnitor (fundBraidSum hq v n (w 1) (w 2)))

private theorem fundTensorThree_ladderF_i0 {q : K} (hq : q - q⁻¹ ≠ 0) {n : ℕ} (w : Fin 3 → ℕ)
    (r : ℕ) :
    (fundTensorThreeIso' hq n w).inv ≫
      repTensorLadderFDiv hq n w ⟨0, by omega⟩ r ≫
      (fundTensorThreeIso' hq n (natWeightAddR w ⟨0, by omega⟩ r)).hom =
    (α_ (fundObj hq n (w 0)) (fundObj hq n (w 1)) (fundObj hq n (w 2))).inv ≫
      (repLadderF hq n (w 0) (w 1) r ▷ fundObj hq n (w 2)) ≫
      (α_ (fundObj hq n (w 0 + r)) (fundObj hq n (w 1 - r)) (fundObj hq n (w 2))).hom := by
  rw [repTensorLadderFDiv_zero_idx]
  change (fundObj hq n (w 0) ◁ (fundObj hq n (w 1) ◁ (ρ_ (fundObj hq n (w 2))).inv)) ≫
      ((α_ (fundObj hq n (w 0)) (fundObj hq n (w 1)) (fundObj hq n (w 2) ⊗ 𝟙_ _)).inv ≫
        (repLadderF hq n (w 0) (w 1) r ▷ (fundObj hq n (w 2) ⊗ 𝟙_ _)) ≫
        (α_ (fundObj hq n (w 0 + r)) (fundObj hq n (w 1 - r)) (fundObj hq n (w 2) ⊗ 𝟙_ _)).hom) ≫
      (fundObj hq n (w 0 + r) ◁ (fundObj hq n (w 1 - r) ◁ (ρ_ (fundObj hq n (w 2))).hom)) = _
  simp only [Category.assoc]
  exact cancel_right_iso (repLadderF hq n (w 0) (w 1) r) (ρ_ (fundObj hq n (w 2)))

private theorem fundTensorThree_ladderF_i1 {q : K} (hq : q - q⁻¹ ≠ 0) {n : ℕ} (w : Fin 3 → ℕ)
    (r : ℕ) :
    (fundTensorThreeIso' hq n w).inv ≫
      repTensorLadderFDiv hq n w ⟨1, by omega⟩ r ≫
      (fundTensorThreeIso' hq n (natWeightAddR w ⟨1, by omega⟩ r)).hom =
    fundObj hq n (w 0) ◁ repLadderF hq n (w 1) (w 2) r := by
  rw [repTensorLadderFDiv_succ_idx, repTensorLadderFDiv_zero_idx]
  change (fundObj hq n (w 0) ◁ (fundObj hq n (w 1) ◁ (ρ_ (fundObj hq n (w 2))).inv)) ≫
      (fundObj hq n (w 0) ◁ ((α_ (fundObj hq n (w 1)) (fundObj hq n (w 2)) (𝟙_ _)).inv ≫
        (repLadderF hq n (w 1) (w 2) r ▷ 𝟙_ _) ≫
        (α_ (fundObj hq n (w 1 + r)) (fundObj hq n (w 2 - r)) (𝟙_ _)).hom)) ≫
      (fundObj hq n (w 0) ◁ (fundObj hq n (w 1 + r) ◁ (ρ_ (fundObj hq n (w 2 - r))).hom)) = _
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fundObj hq n (w 0) ◁ ·) (conj_rightUnitor (repLadderF hq n (w 1) (w 2) r))

private theorem comp_tensor_eqToIso_rfl {C : Type*} [Category C] [MonoidalCategory C]
    {A X Y Z : C} (f : A ⟶ X ⊗ (Y ⊗ Z)) :
    f ≫ ((eqToIso (rfl : X = X)).hom ⊗ₘ
        ((eqToIso (rfl : Y = Y)).hom ⊗ₘ (eqToIso (rfl : Z = Z)).hom)) = f := by
  simp

private theorem fundTensorThreeTo_braid_i0 {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n a b c : ℕ} {w : Fin 3 → ℕ}
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c)
    (h0' : swapNatWeight w ⟨0, by omega⟩ 0 = b)
    (h1' : swapNatWeight w ⟨0, by omega⟩ 1 = a)
    (h2' : swapNatWeight w ⟨0, by omega⟩ 2 = c) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorThreeIsoTo hq' n w h0 h1 h2).inv ≫
      repTensorBraidSumAdj hq v n w ⟨0, by omega⟩ ≫
      (fundTensorThreeIsoTo hq' n (swapNatWeight w ⟨0, by omega⟩) h0' h1' h2').hom =
    (α_ (fundObj hq' n a) (fundObj hq' n b) (fundObj hq' n c)).inv ≫
      (fundBraidSum hq v n a b ▷ fundObj hq' n c) ≫
      (α_ (fundObj hq' n b) (fundObj hq' n a) (fundObj hq' n c)).hom := by
  subst h0 h1 h2
  dsimp only [fundTensorThreeIsoTo]
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, eqToIso_refl,
    Iso.refl_inv, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (fundTensorThreeIso' _ n w).inv,
    fundTensorThree_braid_i0 hq v (n := n) w]
  exact comp_tensor_eqToIso_rfl _

private theorem fundTensorThreeTo_braid_i1 {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n a b c : ℕ} {w : Fin 3 → ℕ}
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c)
    (h0' : swapNatWeight w ⟨1, by omega⟩ 0 = a)
    (h1' : swapNatWeight w ⟨1, by omega⟩ 1 = c)
    (h2' : swapNatWeight w ⟨1, by omega⟩ 2 = b) :
    let hq' := hq.sub_inv_ne_zero
    (fundTensorThreeIsoTo hq' n w h0 h1 h2).inv ≫
      repTensorBraidSumAdj hq v n w ⟨1, by omega⟩ ≫
      (fundTensorThreeIsoTo hq' n (swapNatWeight w ⟨1, by omega⟩) h0' h1' h2').hom =
    fundObj hq' n a ◁ fundBraidSum hq v n b c := by
  subst h0 h1 h2
  dsimp only [fundTensorThreeIsoTo]
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, eqToIso_refl,
    Iso.refl_inv, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (fundTensorThreeIso' _ n w).inv,
    fundTensorThree_braid_i1 hq v (n := n) w]
  exact comp_tensor_eqToIso_rfl _

private theorem fundTensorThreeTo_ladderF_i0 {q : K} (hq : q - q⁻¹ ≠ 0) {n a b c : ℕ}
    {w : Fin 3 → ℕ} (r : ℕ)
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c)
    (h0' : natWeightAddR w ⟨0, by omega⟩ r 0 = a + r)
    (h1' : natWeightAddR w ⟨0, by omega⟩ r 1 = b - r)
    (h2' : natWeightAddR w ⟨0, by omega⟩ r 2 = c) :
    (fundTensorThreeIsoTo hq n w h0 h1 h2).inv ≫
      repTensorLadderFDiv hq n w ⟨0, by omega⟩ r ≫
      (fundTensorThreeIsoTo hq n (natWeightAddR w ⟨0, by omega⟩ r) h0' h1' h2').hom =
    (α_ (fundObj hq n a) (fundObj hq n b) (fundObj hq n c)).inv ≫
      (repLadderF hq n a b r ▷ fundObj hq n c) ≫
      (α_ (fundObj hq n (a + r)) (fundObj hq n (b - r)) (fundObj hq n c)).hom := by
  subst h0 h1 h2
  dsimp only [fundTensorThreeIsoTo]
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, eqToIso_refl,
    Iso.refl_inv, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (fundTensorThreeIso' _ n w).inv,
    fundTensorThree_ladderF_i0 hq w r]
  exact comp_tensor_eqToIso_rfl _

private theorem fundTensorThreeTo_ladderF_i1 {q : K} (hq : q - q⁻¹ ≠ 0) {n a b c : ℕ}
    {w : Fin 3 → ℕ} (r : ℕ)
    (h0 : w 0 = a) (h1 : w 1 = b) (h2 : w 2 = c)
    (h0' : natWeightAddR w ⟨1, by omega⟩ r 0 = a)
    (h1' : natWeightAddR w ⟨1, by omega⟩ r 1 = b + r)
    (h2' : natWeightAddR w ⟨1, by omega⟩ r 2 = c - r) :
    (fundTensorThreeIsoTo hq n w h0 h1 h2).inv ≫
      repTensorLadderFDiv hq n w ⟨1, by omega⟩ r ≫
      (fundTensorThreeIsoTo hq n (natWeightAddR w ⟨1, by omega⟩ r) h0' h1' h2').hom =
    fundObj hq n a ◁ repLadderF hq n b c r := by
  subst h0 h1 h2
  dsimp only [fundTensorThreeIsoTo]
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, eqToIso_refl,
    Iso.refl_inv, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (fundTensorThreeIso' _ n w).inv,
    fundTensorThree_ladderF_i1 hq w r]
  exact comp_tensor_eqToIso_rfl _

private theorem conj_iso_comp3 {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : C}
    (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (f₁ : A₀ ⟶ A₁) (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) :
    e₀.inv ≫ (f₁ ≫ f₂ ≫ f₃) ≫ e₃.hom =
      (e₀.inv ≫ f₁ ≫ e₁.hom) ≫ (e₁.inv ≫ f₂ ≫ e₂.hom) ≫ (e₂.inv ≫ f₃ ≫ e₃.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem repTensor_braid_E_generic {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    (w : GlWeight m) (hw : IsNBounded n w) (hw1 : IsNBounded n (w + 1 • simpleRoot i))
    {w₀ : Fin m → ℕ} (hn0 : (fun x ↦ (w x).toNat) = w₀)
    (hw3_eq : natWeightAddR (swapNatWeight (swapNatWeight w₀ j) i) j 1 =
      swapNatWeight (swapNatWeight (natWeightAddR w₀ i 1) j) i) :
    let hq' := hq.sub_inv_ne_zero
    repTensorLadderFDiv hq' n w₀ i 1 ≫
      repTensorBraidSumAdj hq v n (natWeightAddR w₀ i 1) j ≫
      repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i 1) j) i =
    repTensorBraidSumAdj hq v n w₀ j ≫
      repTensorBraidSumAdj hq v n (swapNatWeight w₀ j) i ≫
      repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ j) i) j 1 ≫
      (eqToIso (congrArg (fundTensorObj hq' n) hw3_eq)).hom := by
  subst hn0
  let hq' := hq.sub_inv_ne_zero
  have hrel := braidGenT_braid_E (u := u) hq v (n := n) hadj w
  have hmap := congrArg (phiTruncFunctor hq m n).map hrel
  simp only [CategoryTheory.Functor.map_comp] at hmap
  have hw2 : IsNBounded n (swapWeight j (w + 1 • simpleRoot i)) :=
    (isNBounded_swapWeight j _).mpr hw1
  have hw3 : IsNBounded n (swapWeight i (swapWeight j (w + 1 • simpleRoot i))) :=
    (isNBounded_swapWeight i _).mpr hw2
  have hwR1 : IsNBounded n (swapWeight j w) := (isNBounded_swapWeight j _).mpr hw
  have hwR2 : IsNBounded n (swapWeight i (swapWeight j w)) :=
    (isNBounded_swapWeight i _).mpr hwR1
  have hwR3 : IsNBounded n (swapWeight i (swapWeight j w) + 1 • simpleRoot j) :=
    (swapWeight_braid_add_simpleRoot hadj w).symm ▸ hw3
  have hn1 : (fun x ↦ ((w + 1 • simpleRoot i) x).toNat) =
      natWeightAddR (fun x ↦ (w x).toNat) i 1 :=
    toNat_add_nsmul_simpleRoot hw hw1
  have hn2 : (fun x ↦ (swapWeight j (w + 1 • simpleRoot i) x).toNat) =
      swapNatWeight (natWeightAddR (fun x ↦ (w x).toNat) i 1) j := by
    rw [toNat_swapWeight, hn1]
  have hnR1 : (fun x ↦ (swapWeight j w x).toNat) =
      swapNatWeight (fun x ↦ (w x).toNat) j := toNat_swapWeight j w
  have hnR2 : (fun x ↦ (swapWeight i (swapWeight j w) x).toNat) =
      swapNatWeight (swapNatWeight (fun x ↦ (w x).toNat) j) i := by
    rw [toNat_swapWeight, hnR1]
  have h1L := eqToIso_trans_conj2
    (phiTruncFunctor_map_dotTruncE hq i 1 w hw hw1) (conj_repTensorLadderFDiv hq' rfl i 1)
  have h2L := eqToIso_trans_conj2
    (phiTruncFunctor_map_braidGenT_eq_sum hq v j (w + 1 • simpleRoot i) hw1)
    (conj_repTensorBraidSumAdj hq v hn1 j)
  have h3L := eqToIso_trans_conj2
    (phiTruncFunctor_map_braidGenT_eq_sum hq v i (swapWeight j (w + 1 • simpleRoot i)) hw2)
    (conj_repTensorBraidSumAdj hq v hn2 i)
  have h1R := eqToIso_trans_conj2
    (phiTruncFunctor_map_braidGenT_eq_sum hq v j w hw) (conj_repTensorBraidSumAdj hq v rfl j)
  have h2R := eqToIso_trans_conj2
    (phiTruncFunctor_map_braidGenT_eq_sum hq v i (swapWeight j w) hwR1)
    (conj_repTensorBraidSumAdj hq v hnR1 i)
  have h3R := eqToIso_trans_conj2
    (phiTruncFunctor_map_dotTruncE hq j 1 (swapWeight i (swapWeight j w)) hwR2 hwR3)
    (conj_repTensorLadderFDiv hq' hnR2 j 1)
  have hL := eqToIso_comp3 h1L h2L h3L
  have hR := eqToIso_comp3_eqToHom
    (e₃' := congrArg (phiTruncFunctor hq m n).obj
      (congrArg (dotTruncObj m n) (swapWeight_braid_add_simpleRoot hadj w)))
    (e₃'' := ((phiTruncFunctor_obj_eq hq hw3).trans
      (congrArg (fundTensorObj hq' n) (toNat_swapWeight i _))).trans
      (congrArg (fundTensorObj hq' n) (congrArg (fun z ↦ swapNatWeight z i) hn2)))
    (eB₃ := congrArg (fundTensorObj hq' n) hw3_eq)
    h1R h2R h3R
  rw [← map_eqToHom_sum (phiTruncFunctor hq m n)
    (congrArg (dotTruncObj m n) (swapWeight_braid_add_simpleRoot hadj w))] at hR
  exact hL.symm.trans ((congrArg (fun f ↦
    (eqToIso ((phiTruncFunctor_obj_eq hq hw).trans (congrArg (fundTensorObj hq' n) rfl))).inv ≫
      f ≫ (eqToIso (((phiTruncFunctor_obj_eq hq hw3).trans
        (congrArg (fundTensorObj hq' n) (toNat_swapWeight i _))).trans
        (congrArg (fundTensorObj hq' n) (congrArg (fun z ↦ swapNatWeight z i) hn2)))).hom)
    hmap).trans hR)

private theorem comp_right_eq {C : Type*} [Category C]
    {A B B' Y : C} {f : A ⟶ B} {g : A ⟶ B'} {r : B' ⟶ B} {p : B ⟶ Y} {q : B' ⟶ Y}
    (h1 : f = g ≫ r) (h2 : r ≫ p = q) :
    f ≫ p = g ≫ q := by
  rw [h1, Category.assoc, h2]

private theorem fundBraidSum_3eq_right_hw3 (k l : ℕ) :
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k l 1
    natWeightAddR (swapNatWeight (swapNatWeight w₀ i0) i1) i0 1 =
      swapNatWeight (swapNatWeight (natWeightAddR w₀ i1 1) i0) i1 := by
  ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl | 2 => rfl

private theorem fundBraidSum_3eq_right {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ}
    (hk : k ≤ n) (hl : l + 1 ≤ n) :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k l 1
    repTensorLadderFDiv hq' n w₀ i1 1 ≫
      repTensorBraidSumAdj hq v n (natWeightAddR w₀ i1 1) i0 ≫
      repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i1 1) i0) i1 =
    repTensorBraidSumAdj hq v n w₀ i0 ≫
      repTensorBraidSumAdj hq v n (swapNatWeight w₀ i0) i1 ≫
      repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i0) i1) i0 1 ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (fundBraidSum_3eq_right_hw3 k l))).hom :=
  repTensor_braid_E_generic hq v (i := (⟨1, by omega⟩ : Fin 2)) (j := (⟨0, by omega⟩ : Fin 2))
    (Or.inr rfl) (intTriple (k : ℤ) (l : ℤ) 1)
    (by
      rintro ⟨j, hj⟩; match j with
      | 0 => exact ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩
      | 1 => exact ⟨Int.natCast_nonneg l, Int.ofNat_le.mpr (by omega)⟩
      | 2 => change 0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ n; omega)
    (by
      rintro ⟨j, hj⟩; match j with
      | 0 => change 0 ≤ (k : ℤ) + 0 ∧ (k : ℤ) + 0 ≤ n; omega
      | 1 => change 0 ≤ (l : ℤ) + 1 ∧ (l : ℤ) + 1 ≤ n; omega
      | 2 => change 0 ≤ (1 : ℤ) + (-1) ∧ (1 : ℤ) + (-1) ≤ n; omega)
    (by ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fundBraidSum_3eq_right_hw3 k l)

private theorem fundBraidSum_natural_qExtMul_right_L {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ} (hk : k ≤ n) :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k l 1
    let w₃ := swapNatWeight (swapNatWeight (natWeightAddR w₀ i1 1) i0) i1
    (fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫
      (repTensorLadderFDiv hq' n w₀ i1 1 ≫
        repTensorBraidSumAdj hq v n (natWeightAddR w₀ i1 1) i0 ≫
        repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i1 1) i0) i1) ≫
      (fundTensorThreeIsoTo hq' n w₃ (a := l + 1) (b := 0) (c := k)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)).hom =
    (fundObj hq' n k ◁ qExtMul hq' n l 1) ≫ fundBraidSum hq v n k (l + 1) ≫
      (fundObj hq' n (l + 1) ◁ ((λ_ (fundObj hq' n k)).inv ≫
        ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k))) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k l 1
  dsimp only
  let e1 := fundTensorThreeIsoTo hq' n (natWeightAddR w₀ i1 1) (a := k) (b := l + 1) (c := 0)
    (by simp [natWeightAddR_apply]; rfl)
    (by simp [natWeightAddR_apply]; rfl)
    (by simp [natWeightAddR_apply]; rfl)
  let e2 := fundTensorThreeIsoTo hq' n (swapNatWeight (natWeightAddR w₀ i1 1) i0)
    (a := l + 1) (b := k) (c := 0)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
  rw [conj_iso_comp3 _ e1 e2 _,
    fundTensorThreeTo_ladderF_i1 hq' 1 (a := k) (b := l) (c := 1) rfl rfl rfl _ _ _,
    fundTensorThreeTo_braid_i0 hq v (a := k) (b := l + 1) (c := 0) _ _ _ _ _ _,
    fundTensorThreeTo_braid_i1 hq v (a := l + 1) (b := k) (c := 0) _ _ _ _ _ _]
  rw [repLadderF_one_right, fundBraidSum_zero_right hq v hk, fundBraid_zero_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% cancel_right_iso (fundBraidSum hq v n k (l + 1)) (fundObjZeroIso hq' n)]
  rw [reassoc_of% conj_rightUnitor (fundBraidSum hq v n k (l + 1))]

private theorem fundBraidSum_natural_qExtMul_right_R {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ} :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k l 1
    let wR₃ := natWeightAddR (swapNatWeight (swapNatWeight w₀ i0) i1) i0 1
    (fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫
      (repTensorBraidSumAdj hq v n w₀ i0 ≫
        repTensorBraidSumAdj hq v n (swapNatWeight w₀ i0) i1 ≫
        repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i0) i1) i0 1) ≫
      (fundTensorThreeIsoTo hq' n wR₃ (a := l + 1) (b := 0) (c := k)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)).hom =
    ((α_ (fundObj hq' n k) (fundObj hq' n l) (fundObj hq' n 1)).inv ≫
      (fundBraidSum hq v n k l ▷ fundObj hq' n 1) ≫
      (α_ (fundObj hq' n l) (fundObj hq' n k) (fundObj hq' n 1)).hom ≫
      (fundObj hq' n l ◁ fundBraidSum hq v n k 1) ≫
      (α_ (fundObj hq' n l) (fundObj hq' n 1) (fundObj hq' n k)).inv ≫
      (qExtMul hq' n l 1 ▷ fundObj hq' n k)) ≫
      (fundObj hq' n (l + 1) ◁ ((λ_ (fundObj hq' n k)).inv ≫
        ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k))) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k l 1
  dsimp only
  let e1 := fundTensorThreeIsoTo hq' n (swapNatWeight w₀ i0) (a := l) (b := k) (c := 1)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
  let e2 := fundTensorThreeIsoTo hq' n (swapNatWeight (swapNatWeight w₀ i0) i1)
    (a := l) (b := 1) (c := k)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
  rw [conj_iso_comp3 _ e1 e2 _,
    fundTensorThreeTo_braid_i0 hq v (a := k) (b := l) (c := 1) rfl rfl rfl _ _ _,
    fundTensorThreeTo_braid_i1 hq v (a := l) (b := k) (c := 1) _ _ _ _ _ _,
    fundTensorThreeTo_ladderF_i0 hq' 1 (a := l) (b := 1) (c := k) _ _ _ _ _ _]
  rw [repLadderF_one_right]
  simp only [comp_whiskerRight, Category.assoc]
  have htri : ((ρ_ (fundObj hq' n (l + 1))).inv ▷ fundObj hq' n k) ≫
      ((fundObj hq' n (l + 1) ◁ (fundObjZeroIso hq' n).inv) ▷ fundObj hq' n k) ≫
      (α_ (fundObj hq' n (l + 1)) (fundObj hq' n 0) (fundObj hq' n k)).hom =
      fundObj hq' n (l + 1) ◁ ((λ_ (fundObj hq' n k)).inv ≫
        ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k)) := by
    rw [associator_naturality_middle, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc, triangle_assoc_comp_right_inv]
  rw [htri]

/-- Three-strand intertwining of `fundBraidSum` with `qExtMul` on the right, obtained by applying
`phiTruncFunctor hq 3 n` to `braidGenT_braid_E` with `i = 1, j = 0` on weight `(k, l, 1)`. -/
private theorem fundBraidSum_natural_qExtMul_right {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ}
    (hk : k ≤ n) (hl : l + 1 ≤ n) :
    (fundObj hq.sub_inv_ne_zero n k ◁ qExtMul hq.sub_inv_ne_zero n l 1) ≫
        fundBraidSum hq v n k (l + 1) =
      (α_ (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n l)
          (fundObj hq.sub_inv_ne_zero n 1)).inv ≫
        (fundBraidSum hq v n k l ▷ fundObj hq.sub_inv_ne_zero n 1) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n k)
          (fundObj hq.sub_inv_ne_zero n 1)).hom ≫
        (fundObj hq.sub_inv_ne_zero n l ◁ fundBraidSum hq v n k 1) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n 1)
          (fundObj hq.sub_inv_ne_zero n k)).inv ≫
        (qExtMul hq.sub_inv_ne_zero n l 1 ▷ fundObj hq.sub_inv_ne_zero n k) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k l 1
  have h1 :
      repTensorLadderFDiv hq' n w₀ i1 1 ≫
          repTensorBraidSumAdj hq v n (natWeightAddR w₀ i1 1) i0 ≫
          repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i1 1) i0) i1 =
        (repTensorBraidSumAdj hq v n w₀ i0 ≫
          repTensorBraidSumAdj hq v n (swapNatWeight w₀ i0) i1 ≫
          repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i0) i1) i0 1) ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (fundBraidSum_3eq_right_hw3 k l))).hom := by
    rw [Category.assoc, Category.assoc]
    exact fundBraidSum_3eq_right hq v hk hl
  have heq := eqToIso_fundTensorThreeIsoTo hq' n (fundBraidSum_3eq_right_hw3 k l)
    (a := l + 1) (b := 0) (c := k)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
  have h3c_mid := congrArg ((fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫ ·)
    (comp_right_eq h1 heq)
  have h3c' := (fundBraidSum_natural_qExtMul_right_L hq v hk).symm.trans
    (h3c_mid.trans (fundBraidSum_natural_qExtMul_right_R hq v))
  let e : fundObj hq' n (l + 1) ⊗ fundObj hq' n k ≅
      fundObj hq' n (l + 1) ⊗ (fundObj hq' n 0 ⊗ fundObj hq' n k) :=
    Iso.refl _ ⊗ᵢ ((λ_ _).symm ≪≫ ((fundObjZeroIso hq' n).symm ⊗ᵢ Iso.refl _))
  have he_hom : e.hom = fundObj hq' n (l + 1) ◁
      ((λ_ (fundObj hq' n k)).inv ≫ ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k)) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      tensorHom_id]
  rw [← he_hom] at h3c'
  exact (cancel_mono e.hom).mp ((Category.assoc _ _ _).trans h3c')

private theorem fundBraidSum_3eq_left_hw3 (k l : ℕ) :
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k 1 l
    natWeightAddR (swapNatWeight (swapNatWeight w₀ i1) i0) i1 1 =
      swapNatWeight (swapNatWeight (natWeightAddR w₀ i0 1) i1) i0 := by
  ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl | 2 => rfl

private theorem fundBraidSum_3eq_left {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ}
    (hk : k + 1 ≤ n) (hl : l ≤ n) :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k 1 l
    repTensorLadderFDiv hq' n w₀ i0 1 ≫
      repTensorBraidSumAdj hq v n (natWeightAddR w₀ i0 1) i1 ≫
      repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i0 1) i1) i0 =
    repTensorBraidSumAdj hq v n w₀ i1 ≫
      repTensorBraidSumAdj hq v n (swapNatWeight w₀ i1) i0 ≫
      repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i1) i0) i1 1 ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (fundBraidSum_3eq_left_hw3 k l))).hom :=
  repTensor_braid_E_generic hq v (i := (⟨0, by omega⟩ : Fin 2)) (j := (⟨1, by omega⟩ : Fin 2))
    (Or.inl rfl) (intTriple (k : ℤ) 1 (l : ℤ))
    (by
      rintro ⟨j, hj⟩; match j with
      | 0 => exact ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr (by omega)⟩
      | 1 => change 0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ n; omega
      | 2 => exact ⟨Int.natCast_nonneg l, Int.ofNat_le.mpr hl⟩)
    (by
      rintro ⟨j, hj⟩; match j with
      | 0 => change 0 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ n; omega
      | 1 => change 0 ≤ (1 : ℤ) + (-1) ∧ (1 : ℤ) + (-1) ≤ n; omega
      | 2 => change 0 ≤ (l : ℤ) + 0 ∧ (l : ℤ) + 0 ≤ n; omega)
    (by ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fundBraidSum_3eq_left_hw3 k l)

private theorem fundBraidSum_natural_qExtMul_left_L {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ} (hl : l ≤ n) :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k 1 l
    let w₃ := swapNatWeight (swapNatWeight (natWeightAddR w₀ i0 1) i1) i0
    (α_ (fundObj hq' n k) (fundObj hq' n 1) (fundObj hq' n l)).hom ≫
      (fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫
      (repTensorLadderFDiv hq' n w₀ i0 1 ≫
        repTensorBraidSumAdj hq v n (natWeightAddR w₀ i0 1) i1 ≫
        repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i0 1) i1) i0) ≫
      (fundTensorThreeIsoTo hq' n w₃ (a := l) (b := k + 1) (c := 0)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [w₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)).hom =
    (qExtMul hq' n k 1 ▷ fundObj hq' n l) ≫ fundBraidSum hq v n (k + 1) l ≫
      (ρ_ (fundObj hq' n l ⊗ fundObj hq' n (k + 1))).inv ≫
      (α_ (fundObj hq' n l) (fundObj hq' n (k + 1)) (𝟙_ _)).hom ≫
      (fundObj hq' n l ◁ (fundObj hq' n (k + 1) ◁ (fundObjZeroIso hq' n).inv)) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k 1 l
  dsimp only
  let e1 := fundTensorThreeIsoTo hq' n (natWeightAddR w₀ i0 1) (a := k + 1) (b := 0) (c := l)
    (by simp [natWeightAddR_apply]; rfl)
    (by simp [natWeightAddR_apply]; rfl)
    (by simp [natWeightAddR_apply]; rfl)
  let e2 := fundTensorThreeIsoTo hq' n (swapNatWeight (natWeightAddR w₀ i0 1) i1)
    (a := k + 1) (b := l) (c := 0)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
  rw [conj_iso_comp3 _ e1 e2 _,
    fundTensorThreeTo_ladderF_i0 hq' 1 (a := k) (b := 1) (c := l) rfl rfl rfl _ _ _,
    fundTensorThreeTo_braid_i1 hq v (a := k + 1) (b := 0) (c := l) _ _ _ _ _ _,
    fundTensorThreeTo_braid_i0 hq v (a := k + 1) (b := l) (c := 0) _ _ _ _ _ _]
  rw [repLadderF_one_right, fundBraidSum_zero_left hq v hl, fundBraid_zero_left]
  simp only [Iso.hom_inv_id_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have hmid_cancel :
      ((fundObj hq' n (k + 1) ◁ (fundObjZeroIso hq' n).inv) ▷ fundObj hq' n l) ≫
        (α_ (fundObj hq' n (k + 1)) (fundObj hq' n 0) (fundObj hq' n l)).hom ≫
        (fundObj hq' n (k + 1) ◁ ((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l)) =
      (α_ (fundObj hq' n (k + 1)) (𝟙_ _) (fundObj hq' n l)).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hmid_cancel]
  have htri : ((ρ_ (fundObj hq' n (k + 1))).inv ▷ fundObj hq' n l) ≫
      (α_ (fundObj hq' n (k + 1)) (𝟙_ _) (fundObj hq' n l)).hom ≫
      (fundObj hq' n (k + 1) ◁ (λ_ (fundObj hq' n l)).hom) =
      𝟙 (fundObj hq' n (k + 1) ⊗ fundObj hq' n l) := by
    rw [triangle_assoc_comp_right_inv_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  rw [reassoc_of% htri]
  rw [push_right_iso (fundBraidSum hq v n (k + 1) l) (fundObjZeroIso hq' n).inv]
  simp only [Category.assoc]
  rw [reassoc_of% push_rightUnitor (fundBraidSum hq v n (k + 1) l)]
  congr 2
  rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc]

private theorem fundBraidSum_natural_qExtMul_left_R {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ} :
    let hq' := hq.sub_inv_ne_zero
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    let w₀ := finTriple k 1 l
    let wR₃ := natWeightAddR (swapNatWeight (swapNatWeight w₀ i1) i0) i1 1
    (α_ (fundObj hq' n k) (fundObj hq' n 1) (fundObj hq' n l)).hom ≫
      (fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫
      (repTensorBraidSumAdj hq v n w₀ i1 ≫
        repTensorBraidSumAdj hq v n (swapNatWeight w₀ i1) i0 ≫
        repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i1) i0) i1 1) ≫
      (fundTensorThreeIsoTo hq' n wR₃ (a := l) (b := k + 1) (c := 0)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)
        (by simp [wR₃, swapNatWeight_apply, natWeightAddR_apply]; rfl)).hom =
    ((α_ (fundObj hq' n k) (fundObj hq' n 1) (fundObj hq' n l)).hom ≫
      (fundObj hq' n k ◁ fundBraidSum hq v n 1 l) ≫
      (α_ (fundObj hq' n k) (fundObj hq' n l) (fundObj hq' n 1)).inv ≫
      (fundBraidSum hq v n k l ▷ fundObj hq' n 1) ≫
      (α_ (fundObj hq' n l) (fundObj hq' n k) (fundObj hq' n 1)).hom ≫
      (fundObj hq' n l ◁ qExtMul hq' n k 1)) ≫
      (ρ_ (fundObj hq' n l ⊗ fundObj hq' n (k + 1))).inv ≫
      (α_ (fundObj hq' n l) (fundObj hq' n (k + 1)) (𝟙_ _)).hom ≫
      (fundObj hq' n l ◁ (fundObj hq' n (k + 1) ◁ (fundObjZeroIso hq' n).inv)) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k 1 l
  dsimp only
  let e1 := fundTensorThreeIsoTo hq' n (swapNatWeight w₀ i1) (a := k) (b := l) (c := 1)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
  let e2 := fundTensorThreeIsoTo hq' n (swapNatWeight (swapNatWeight w₀ i1) i0)
    (a := l) (b := k) (c := 1)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
    (by simp [swapNatWeight_apply]; rfl)
  rw [conj_iso_comp3 _ e1 e2 _,
    fundTensorThreeTo_braid_i1 hq v (a := k) (b := 1) (c := l) rfl rfl rfl _ _ _,
    fundTensorThreeTo_braid_i0 hq v (a := k) (b := l) (c := 1) _ _ _ _ _ _,
    fundTensorThreeTo_ladderF_i1 hq' 1 (a := l) (b := k) (c := 1) _ _ _ _ _ _]
  rw [repLadderF_one_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 6
  rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- Three-strand intertwining of `fundBraidSum` with `qExtMul` on the left, obtained by applying
`phiTruncFunctor hq 3 n` to `braidGenT_braid_E` with `i = 0, j = 1` on weight `(k, 1, l)`. -/
private theorem fundBraidSum_natural_qExtMul_left {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) {n k l : ℕ}
    (hk : k + 1 ≤ n) (hl : l ≤ n) :
    (qExtMul hq.sub_inv_ne_zero n k 1 ▷ fundObj hq.sub_inv_ne_zero n l) ≫
        fundBraidSum hq v n (k + 1) l =
      (α_ (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n 1)
          (fundObj hq.sub_inv_ne_zero n l)).hom ≫
        (fundObj hq.sub_inv_ne_zero n k ◁ fundBraidSum hq v n 1 l) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n l)
          (fundObj hq.sub_inv_ne_zero n 1)).inv ≫
        (fundBraidSum hq v n k l ▷ fundObj hq.sub_inv_ne_zero n 1) ≫
        (α_ (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n k)
          (fundObj hq.sub_inv_ne_zero n 1)).hom ≫
        (fundObj hq.sub_inv_ne_zero n l ◁ qExtMul hq.sub_inv_ne_zero n k 1) := by
  let hq' := hq.sub_inv_ne_zero
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let w₀ := finTriple k 1 l
  have h1 :
      repTensorLadderFDiv hq' n w₀ i0 1 ≫
          repTensorBraidSumAdj hq v n (natWeightAddR w₀ i0 1) i1 ≫
          repTensorBraidSumAdj hq v n (swapNatWeight (natWeightAddR w₀ i0 1) i1) i0 =
        (repTensorBraidSumAdj hq v n w₀ i1 ≫
          repTensorBraidSumAdj hq v n (swapNatWeight w₀ i1) i0 ≫
          repTensorLadderFDiv hq' n (swapNatWeight (swapNatWeight w₀ i1) i0) i1 1) ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (fundBraidSum_3eq_left_hw3 k l))).hom := by
    rw [Category.assoc, Category.assoc]
    exact fundBraidSum_3eq_left hq v hk hl
  have heq := eqToIso_fundTensorThreeIsoTo hq' n (fundBraidSum_3eq_left_hw3 k l)
    (a := l) (b := k + 1) (c := 0)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
    (by simp [swapNatWeight_apply, natWeightAddR_apply]; rfl)
  have h3c_mid := congrArg (fun g ↦
    (α_ (fundObj hq' n k) (fundObj hq' n 1) (fundObj hq' n l)).hom ≫
      (fundTensorThreeIsoTo hq' n w₀ rfl rfl rfl).inv ≫ g) (comp_right_eq h1 heq)
  have h3c' := (fundBraidSum_natural_qExtMul_left_L hq v hl).symm.trans
    (h3c_mid.trans (fundBraidSum_natural_qExtMul_left_R hq v))
  let e : fundObj hq' n l ⊗ fundObj hq' n (k + 1) ≅
      fundObj hq' n l ⊗ (fundObj hq' n (k + 1) ⊗ fundObj hq' n 0) :=
    (ρ_ _).symm ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (Iso.refl _ ⊗ᵢ (fundObjZeroIso hq' n).symm))
  have he_hom : e.hom = (ρ_ (fundObj hq' n l ⊗ fundObj hq' n (k + 1))).inv ≫
      (α_ (fundObj hq' n l) (fundObj hq' n (k + 1)) (𝟙_ _)).hom ≫
      (fundObj hq' n l ◁ (fundObj hq' n (k + 1) ◁ (fundObjZeroIso hq' n).inv)) := by
    simp [e, id_tensorHom]
  rw [← he_hom] at h3c'
  exact (cancel_mono e.hom).mp (by simpa only [Category.assoc] using h3c')

/-- Split-epi cancellation of `A ◁ qExtMul l 1` via `qExtComul_comp_qExtMul`. -/
private theorem cancel_whiskerLeft_qExtMul_one {q : K} (hq : IsGenericQuantumParameter q)
    {n l : ℕ} {A B : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : A ⊗ fundObj hq.sub_inv_ne_zero n (l + 1) ⟶ B}
    (h : (A ◁ qExtMul hq.sub_inv_ne_zero n l 1) ≫ f =
      (A ◁ qExtMul hq.sub_inv_ne_zero n l 1) ≫ g) : f = g := by
  let hq' := hq.sub_inv_ne_zero
  have h2 := congrArg ((A ◁ qExtComul hq' n l 1) ≫ ·) h
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    qExtComul_comp_qExtMul hq' n l 1, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp] at h2
  have hqb : quantumBinomial q (l + 1) 1 ≠ 0 := by
    rw [quantumBinomial_one_right hq']
    exact quantumInteger_ne_zero hq (by omega)
  have h3 := congrArg ((quantumBinomial q (l + 1) 1)⁻¹ • ·) h2
  simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3

/-- Split-epi cancellation of `qExtMul k 1 ▷ A` via `qExtComul_comp_qExtMul`. -/
private theorem cancel_whiskerRight_qExtMul_one {q : K} (hq : IsGenericQuantumParameter q)
    {n k : ℕ} {A B : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj hq.sub_inv_ne_zero n (k + 1) ⊗ A ⟶ B}
    (h : (qExtMul hq.sub_inv_ne_zero n k 1 ▷ A) ≫ f =
      (qExtMul hq.sub_inv_ne_zero n k 1 ▷ A) ≫ g) : f = g := by
  let hq' := hq.sub_inv_ne_zero
  have h2 := congrArg ((qExtComul hq' n k 1 ▷ A) ≫ ·) h
  simp only [← Category.assoc, ← comp_whiskerRight,
    qExtComul_comp_qExtMul hq' n k 1, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp] at h2
  have hqb : quantumBinomial q (k + 1) 1 ≠ 0 := by
    rw [quantumBinomial_one_right hq']
    exact quantumInteger_ne_zero hq (by omega)
  have h3 := congrArg ((quantumBinomial q (k + 1) 1)⁻¹ • ·) h2
  simpa only [smul_smul, inv_mul_cancel₀ hqb, one_smul] using h3

/-- Key identity: for all $0 \le k, l \le n$, the single-sum ladder operator `fundBraidSum`
equals the Jimbo $R$-matrix braiding `(fundBraid hq v n k l).hom`. -/
theorem fundBraidSum_eq_fundBraid {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {n : ℕ} :
    ∀ {k l : ℕ}, k ≤ n → l ≤ n → fundBraidSum hq v n k l = (fundBraid hq v n k l).hom := by
  have h1l : ∀ {l : ℕ}, 1 ≤ n → l ≤ n → fundBraidSum hq v n 1 l = (fundBraid hq v n 1 l).hom := by
    intro l hn1
    induction l with
    | zero => intro _; exact fundBraidSum_zero_right hq v hn1
    | succ l ih =>
      intro hl
      apply cancel_whiskerLeft_qExtMul_one hq
      rw [fundBraidSum_natural_qExtMul_right hq v hn1 hl,
        fundBraid_natural_qExtMul_right hq v n 1 l 1,
        ih (by omega), fundBraidSum_one_one hq v hn1]
  intro k
  induction k with
  | zero => intro l _ hl; exact fundBraidSum_zero_left hq v hl
  | succ k ih =>
    intro l hk hl
    apply cancel_whiskerRight_qExtMul_one hq
    rw [fundBraidSum_natural_qExtMul_left hq v hk hl,
      fundBraid_natural_qExtMul_left hq v n k 1 l,
      ih (by omega) hl, h1l (by omega) hl]

/-- **Main Bridge Theorem**: for all `m`, `i : Fin (m - 1)`, and `n`-bounded `k : GlWeight m`,
$\Phi_m^n(T_i \mathbf{1}_{\underline{k}}) = \mathrm{repTensorBraidAdj}$ (the Jimbo $R$-matrix
braiding on slots `(i, i + 1)`). -/
theorem phiTruncFunctor_map_braidGenT {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k) :
    let hq' := hq.sub_inv_ne_zero
    let hk' := (isNBounded_swapWeight i k).mpr hk
    (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (braidGenT v i k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hk')).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).hom =
      (repTensorBraidAdj hq v n (fun j ↦ (k j).toNat) i).hom := by
  refine (phiTruncFunctor_map_braidGenT_eq_sum hq v i k hk).trans ?_
  have hle : ∀ j : Fin m, (fun x ↦ (k x).toNat) j ≤ n := fun j ↦ by
    dsimp only; have := hk j; omega
  clear hk
  revert i hle; generalize (fun j : Fin m ↦ (k j).toNat) = w; clear k
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m' ih =>
    cases m' with
    | zero => intro i; exact Fin.elim0 i
    | succ m'' =>
      intro i hle
      cases i with
      | mk p hp =>
        cases p with
        | zero =>
          simp only [repTensorBraidSumAdj_zero_idx, repTensorBraidAdj_zero_idx, Iso.trans_hom,
            Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]
          rw [fundBraidSum_eq_fundBraid hq v (hle 0) (hle 1)]
        | succ p' =>
          simp only [repTensorBraidSumAdj_succ_idx, repTensorBraidAdj_succ_idx, tensorIso_hom,
            Iso.refl_hom, id_tensorHom]
          rw [ih (fun j ↦ w j.succ) ⟨p', by omega⟩ (fun j ↦ hle j.succ)]


end DotSumBridge

end Papers.arxiv_1210_6437

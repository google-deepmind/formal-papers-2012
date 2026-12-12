/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.RepSLn
public import Papers.arxiv_1210_6437.Spider

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generating Data for $\Gamma_n$ and Relation (2.3) in $\mathcal{R}ep(\mathrm{SL}_n)$

Constructs the generating data `gammaData` for the functor
$\Gamma_n : \mathcal{FS}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ (`arXiv:1210.6437v4`,
§3.2), establishes the uniform $0$/$n$-strand identification `strandIso`, and verifies Relation
(2.3) (`switch_up`, `switch_down`) in $\mathcal{R}ep(\mathrm{SL}_n)$.

The remaining relations are verified in `GammaRelations2.lean`, `GammaBigon.lean`,
`GammaTagMig1.lean`, `GammaTagMig2.lean`, `GammaLadder.lean`, `GammaSwitch.lean`, and
`GammaFunctor.lean`.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section GammaSetup

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-! ### 1. Basis and pairing helpers on `fundObj hq n k` -/

theorem hom_hom_id_apply {n : ℕ} {X : FiniteHopfModuleCat K (UqSl K q n)} (v : X) :
    (𝟙 X : X ⟶ X).hom.hom v = v := rfl

theorem hom_hom_comp_apply {n : ℕ} {X Y Z : FiniteHopfModuleCat K (UqSl K q n)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (v : X) :
    (f ≫ g).hom.hom v = g.hom.hom (f.hom.hom v) := rfl

theorem hom_hom_smul {n : ℕ} {X Y : FiniteHopfModuleCat K (UqSl K q n)}
    (f : X ⟶ Y) (c : K) (v : X) : f.hom.hom (c • v) = c • f.hom.hom v :=
  f.hom.hom.map_smul_of_tower c v

theorem hom_hom_tensor_smul {n : ℕ} {A B Y : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ Y) (c : K) (v : BialgebraModule.Tensor K (UqSl K q n) A B) :
    f.hom.hom (c • v) = c • f.hom.hom v :=
  f.hom.hom.map_smul_of_tower c v

theorem fundObjEquiv_smul {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (c : K) (v : fundObj hq n k) :
    fundObjEquiv hq n k (c • v) = c • fundObjEquiv hq n k v :=
  (fundObjEquiv hq n k).toLinearMap.map_smul_of_tower c v

theorem fundObjEquiv_symm_smul {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (c : K) (v : QExtMod hq n k) :
    (fundObjEquiv hq n k).symm (c • v) = c • (fundObjEquiv hq n k).symm v :=
  (fundObjEquiv hq n k).symm.toLinearMap.map_smul_of_tower c v

theorem fundObjTensorEquiv_smul {hq : q - q⁻¹ ≠ 0} {n k l : ℕ} (c : K)
    (v : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n k) (fundObj hq n l)) :
    fundObjTensorEquiv hq n k l (c • v) = c • fundObjTensorEquiv hq n k l v :=
  (fundObjTensorEquiv hq n k l).toLinearMap.map_smul_of_tower c v

theorem dualEquiv_smul_left {n : ℕ} {M : FiniteHopfModuleCat K (UqSl K q n)}
    (c : K) (φ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (v : M) :
    BialgebraModule.dualEquiv K (UqSl K q n) M (c • φ) v =
      c * BialgebraModule.dualEquiv K (UqSl K q n) M φ v := by
  let φ' : BialgebraModule.Dual K (UqSl K q n) M := φ
  -- Identify the `Mᘁ` carrier with `BialgebraModule.Dual` so `map_smul` matches.
  change BialgebraModule.dualEquiv K (UqSl K q n) M (c • φ') v = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem dualEquiv_add_left {n : ℕ} {M : FiniteHopfModuleCat K (UqSl K q n)}
    (φ ψ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (v : M) :
    BialgebraModule.dualEquiv K (UqSl K q n) M (φ + ψ) v =
      BialgebraModule.dualEquiv K (UqSl K q n) M φ v +
        BialgebraModule.dualEquiv K (UqSl K q n) M ψ v := by
  let φ' : BialgebraModule.Dual K (UqSl K q n) M := φ
  let ψ' : BialgebraModule.Dual K (UqSl K q n) M := ψ
  -- Identify the `Mᘁ` carrier with `BialgebraModule.Dual` so `map_add` matches.
  change BialgebraModule.dualEquiv K (UqSl K q n) M (φ' + ψ') v = _
  rw [map_add, LinearMap.add_apply]

theorem dualEquiv_sum_left {ι : Type*} {n : ℕ} {M : FiniteHopfModuleCat K (UqSl K q n)}
    (s : Finset ι) (f : ι → (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)))
    (v : M) :
    BialgebraModule.dualEquiv K (UqSl K q n) M (∑ i ∈ s, f i) v =
      ∑ i ∈ s, BialgebraModule.dualEquiv K (UqSl K q n) M (f i) v := by
  let f' : ι → BialgebraModule.Dual K (UqSl K q n) M := f
  -- Identify the `Mᘁ` carrier with `BialgebraModule.Dual` so `map_sum` matches.
  change BialgebraModule.dualEquiv K (UqSl K q n) M (∑ i ∈ s, f' i) v = _
  rw [map_sum, LinearMap.sum_apply]

/-- The basis vector $x_S \in \bigwedge_q^k \mathbb{C}_q^n$ inside `fundObj hq n k`. -/
def fundVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    (fundObj hq n k : Type u) :=
  (fundObjEquiv hq n k).symm (QExtMod.basisVec S)

/-- Dual basis functional $x_S^* \in (\bigwedge_q^k \mathbb{C}_q^n)^*$ inside
`(fundObj hq n k)ᘁ`. -/
def fundDualVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    (FiniteHopfModuleCat.dual (fundObj hq n k) : FiniteHopfModuleCat K (UqSl K q n)) :=
  (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)).symm <|
    ((Finsupp.lsum K fun T : SubsetCard n k ↦
        if T = S then LinearMap.id (R := K) else 0) ∘ₗ
      QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
      ((fundObjEquiv hq n k).restrictScalars K).toLinearMap)

theorem fundObjEquiv_fundVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    fundObjEquiv hq n k (fundVec (hq := hq) S) = QExtMod.basisVec S :=
  LinearEquiv.apply_symm_apply _ _

theorem dualEquiv_fundDualVec_apply {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (S T : SubsetCard n k) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
        (fundDualVec (hq := hq) S) (fundVec (hq := hq) T) =
      if T = S then 1 else 0 := by
  simp only [fundDualVec, fundVec, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, QExtMod.toFinsuppEquiv_basisVec]
  rw [show qExtBasis K T = Finsupp.single T (1 : K) from QExtMod.basisVec_eq_single (hq := hq) T,
    Finsupp.lsum_single]
  split_ifs <;> simp

theorem fundObj_basis_decomp {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (v : fundObj hq n k) :
    v = ∑ S : SubsetCard n k,
      (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
        (fundDualVec (hq := hq) S) v) • fundVec (hq := hq) S := by
  have h : ∀ w : QExtMod hq n k,
      (fundObjEquiv hq n k).symm w = ∑ S : SubsetCard n k,
        (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
          (fundDualVec (hq := hq) S) ((fundObjEquiv hq n k).symm w)) • fundVec (hq := hq) S := by
    refine qExtMod_induction (by simp) (fun x y hx hy ↦ by
      simp only [map_add, add_smul, sum_add_distrib, ← hx, ← hy])
      (fun c x hx ↦ by
        conv_lhs => rw [fundObjEquiv_symm_smul, hx, smul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [fundObjEquiv_symm_smul, map_smul, smul_eq_mul, smul_smul])
      fun T ↦ ?_
    -- Fold `(fundObjEquiv hq n k).symm (QExtMod.basisVec T)` into `fundVec T`.
    change fundVec (hq := hq) T = ∑ S : SubsetCard n k,
      (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
        (fundDualVec (hq := hq) S) (fundVec (hq := hq) T)) • fundVec (hq := hq) S
    rw [sum_eq_single T]
    · simp [dualEquiv_fundDualVec_apply]
    · intro S _ hST; simp [dualEquiv_fundDualVec_apply, Ne.symm hST]
    · intro hmem; exact absurd (mem_univ T) hmem
  simpa using h (fundObjEquiv hq n k v)

theorem fundObj_dual_decomp {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (φ : (FiniteHopfModuleCat.dual (fundObj hq n k) : FiniteHopfModuleCat K (UqSl K q n))) :
    φ = ∑ S : SubsetCard n k,
      (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec (hq := hq) S)) •
        fundDualVec (hq := hq) S := by
  let φ' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := φ
  apply (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)).injective
  ext v
  have hbas : ∀ T : SubsetCard n k,
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec (hq := hq) T) =
        BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
          (∑ S : SubsetCard n k,
            (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec (hq := hq) S)) •
              fundDualVec (hq := hq) S)
          (fundVec (hq := hq) T) := fun T ↦ by
    rw [dualEquiv_sum_left]
    rw [sum_eq_single T]
    · rw [dualEquiv_smul_left, dualEquiv_fundDualVec_apply]; simp
    · intro S _ hST
      rw [dualEquiv_smul_left, dualEquiv_fundDualVec_apply]; simp [Ne.symm hST]
    · intro hmem; exact absurd (mem_univ T) hmem
  conv_lhs => rw [fundObj_basis_decomp (hq := hq) v]
  conv_rhs => rw [fundObj_basis_decomp (hq := hq) v]
  simp only [map_sum, map_smul]
  exact sum_congr rfl fun T _ ↦ congrArg _ (hbas T)

theorem fundObj_ext {hq : q - q⁻¹ ≠ 0} {n k : ℕ} {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj hq n k ⟶ W}
    (h : ∀ S : SubsetCard n k, f.hom.hom (fundVec (hq := hq) S) = g.hom.hom (fundVec S)) :
    f = g := by
  apply FiniteHopfModuleCat.hom_ext
  ext v
  conv_lhs => rw [fundObj_basis_decomp (hq := hq) v]
  conv_rhs => rw [fundObj_basis_decomp (hq := hq) v]
  simp only [map_sum, hom_hom_smul]
  exact sum_congr rfl fun S _ ↦ by rw [h S]

theorem fundObj_tensor_ext {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj hq n k ⊗ fundObj hq n l ⟶ W}
    (h : ∀ (S : SubsetCard n k) (T : SubsetCard n l),
      f.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundVec T)) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundVec T))) :
    f = g := by
  apply FiniteHopfModuleCat.tensor_ext
  intro v w
  conv_lhs => rw [fundObj_basis_decomp (hq := hq) v, fundObj_basis_decomp (hq := hq) w]
  conv_rhs => rw [fundObj_basis_decomp (hq := hq) v, fundObj_basis_decomp (hq := hq) w]
  simp only [BialgebraModule.tmul_sum, BialgebraModule.sum_tmul,
    BialgebraModule.tmul_smul, map_sum, hom_hom_tensor_smul]
  refine sum_congr rfl fun T _ ↦ congrArg _ (sum_congr rfl fun S _ ↦ ?_)
  have hs : ∀ c : K, BialgebraModule.tmul K (UqSl K q n) (c • fundVec (hq := hq) S)
      (fundVec (hq := hq) T) =
      c • BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundVec T) :=
    fun c ↦ (BialgebraModule.smul_tmul' K (UqSl K q n) c (fundVec S) (fundVec T)).symm
  rw [hs, hom_hom_tensor_smul, hom_hom_tensor_smul, h S T]

theorem fundObj_dual_hom_ext {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {W : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : FiniteHopfModuleCat.dual (fundObj hq n k) ⟶ W}
    (h : ∀ S : SubsetCard n k,
      f.hom.hom (fundDualVec (hq := hq) S) = g.hom.hom (fundDualVec S)) :
    f = g := by
  apply FiniteHopfModuleCat.hom_ext
  ext φ
  conv_lhs => rw [fundObj_dual_decomp (hq := hq) φ]
  conv_rhs => rw [fundObj_dual_decomp (hq := hq) φ]
  simp only [map_sum, hom_hom_smul]
  exact sum_congr rfl fun S _ ↦ by rw [h S]

theorem fundObj_to_dual_eq {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {φ ψ : (FiniteHopfModuleCat.dual (fundObj hq n k) : FiniteHopfModuleCat K (UqSl K q n))}
    (h : ∀ T : SubsetCard n k,
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) φ (fundVec (hq := hq) T) =
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) ψ (fundVec T)) :
    φ = ψ := by
  rw [fundObj_dual_decomp (hq := hq) φ, fundObj_dual_decomp (hq := hq) ψ]
  exact sum_congr rfl fun T _ ↦ by rw [h T]

theorem fundObj_pivotal_smul {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    ((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) • fundVec (hq := hq) S =
      q ^ (2 * (invCount S.val (univ \ S.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) •
        fundVec (hq := hq) S := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply (fundObjEquiv hq n k).injective
  rw [map_smul, fundObjEquiv_smul, fundObjEquiv_fundVec]
  have hinv := QExtMod.pivotalUnit_inv_smul_basisVec (hq := hq) S
  have h1 := congrArg (((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) • ·) hinv
  rw [smul_smul, Units.mul_inv, one_smul, smul_comm] at h1
  have h2 := congrArg (q ^ (2 * (invCount S.val (univ \ S.val) : ℤ) -
      (k : ℤ) * ((n : ℤ) - k)) • ·) h1.symm
  rw [smul_smul, ← zpow_add₀ hq0] at h2
  have hexp : 2 * (invCount S.val (univ \ S.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k) +
      ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) = 0 := by ring
  rw [hexp, zpow_zero, one_smul] at h2
  exact h2

theorem fundObj_pivotal_inv_smul {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (S : SubsetCard n k) :
    (((pivotalUnit q n)⁻¹ : (UqSl K q n)ˣ) : UqSl K q n) • fundVec (hq := hq) S =
      q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) •
        fundVec (hq := hq) S := by
  apply (fundObjEquiv hq n k).injective
  rw [map_smul, fundObjEquiv_smul, fundObjEquiv_fundVec]
  exact QExtMod.pivotalUnit_inv_smul_basisVec (hq := hq) S

theorem qExtMul_fundVec {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    (S : SubsetCard n k) (T : SubsetCard n l) :
    (qExtMul hq n k l).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundVec T)) =
      if h : Disjoint S.val T.val then
        ((-q) ^ invCount S.val T.val) •
          fundVec (hq := hq)
            ⟨S.val ∪ T.val, by rw [card_union_of_disjoint h, S.property, T.property]⟩
      else 0 := by
  apply (fundObjEquiv hq n (k + l)).injective
  have htm : BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundVec T) =
      (fundObjTensorEquiv hq n k l).symm
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) := by
    apply (fundObjTensorEquiv hq n k l).injective
    rw [LinearEquiv.apply_symm_apply, fundObjTensorEquiv_tmul, fundObjEquiv_fundVec,
      fundObjEquiv_fundVec]
  rw [htm, qExtMul_tmul_basis]
  split_ifs with h
  · rw [fundObjEquiv_smul, fundObjEquiv_fundVec]
  · simp

theorem qExtComul_fundVec {hq : q - q⁻¹ ≠ 0} {n k l : ℕ} (S : SubsetCard n (k + l)) :
    (qExtComul hq n k l).hom.hom (fundVec (hq := hq) S) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.val).attach,
          ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
              (fundVec (hq := hq) ⟨S.val \ T.val, by
                have h := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩) := by
  apply (fundObjTensorEquiv hq n k l).injective
  have h := qExtComul_basis hq S
  -- Identify the tensor carrier `(fundObj _ k ⊗ fundObj _ l)` with `BialgebraModule.Tensor`.
  change fundObjTensorEquiv hq n k l ((qExtComul hq n k l).hom.hom (fundVec S)) = _
  rw [fundVec, h]
  symm
  simp only [fundObjTensorEquiv_smul, map_sum, fundObjTensorEquiv_tmul, fundObjEquiv_fundVec]

theorem qExtDual_fundVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (hkn : k ≤ n)
    (S : SubsetCard n k) (T : SubsetCard n (n - k)) :
    BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - k))
        ((qExtDual hq n k hkn).hom.hom (fundVec (hq := hq) S)) (fundVec T) =
      if Disjoint S.val T.val then (-q) ^ invCount S.val T.val else 0 := by
  have h := qExtDual_basis hq hkn S T
  rw [fundObjDualEquiv_apply] at h
  exact h

theorem qExtDualIso_inv_fundDualVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (hkn : k ≤ n)
    (T : SubsetCard n (n - k)) :
    (qExtDualIso hq n k hkn).inv.hom.hom (fundDualVec (hq := hq) T) =
      ((-q) ^ (-(invCount (univ \ T.val) T.val : ℤ))) •
        fundVec (hq := hq) ⟨univ \ T.val, by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.property]
          omega⟩ := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  let S₀ : SubsetCard n k := ⟨univ \ T.val, by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.property]; omega⟩
  have hD : (qExtDual hq n k hkn).hom.hom (fundVec (hq := hq) S₀) =
      ((-q) ^ invCount S₀.val T.val) • fundDualVec (hq := hq) T := by
    apply fundObj_to_dual_eq; intro U
    rw [qExtDual_fundVec hkn S₀ U, dualEquiv_smul_left, dualEquiv_fundDualVec_apply]
    have hdisj : Disjoint S₀.val U.val ↔ U = T := by
      constructor
      · intro hd
        apply Subtype.ext
        have hsub : U.val ⊆ T.val := fun x hx ↦ by
          by_contra hxT
          exact Finset.disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ x, hxT⟩) hx
        exact eq_of_subset_of_card_le hsub (by rw [U.property, T.property])
      · intro hUT; subst hUT; exact disjoint_sdiff_self_left
    by_cases hUT : U = T
    · subst hUT; simp [hdisj.mpr rfl]
    · simp [hUT, mt hdisj.mp hUT]
  have hinv_D : (qExtDualIso hq n k hkn).inv.hom.hom
      ((qExtDual hq n k hkn).hom.hom (fundVec (hq := hq) S₀)) = fundVec (hq := hq) S₀ := by
    have hcomp : qExtDual hq n k hkn ≫ (qExtDualIso hq n k hkn).inv = 𝟙 _ := by
      rw [← qExtDualIso_hom hq n k hkn]; exact (qExtDualIso hq n k hkn).hom_inv_id
    have h1 := congrArg (fun f : fundObj hq n k ⟶ fundObj hq n k ↦ f.hom.hom (fundVec S₀)) hcomp
    rw [FiniteHopfModuleCat.hom_hom_comp, LinearMap.comp_apply, hom_hom_id_apply] at h1
    exact h1
  rw [hD, hom_hom_smul] at hinv_D
  have hsc := congrArg (((-q) ^ (-(invCount S₀.val T.val : ℤ))) • ·) hinv_D
  rw [smul_smul, ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_smul] at hsc
  exact hsc

theorem coeval_fundObj_apply {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    (η_ (fundObj hq n k) (fundObj hq n k)ᘁ).hom.hom
        ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1) =
      ∑ S : SubsetCard n k,
        BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundDualVec S) := by
  let M := fundObj hq n k
  let c : BialgebraModule.Tensor K (UqSl K q n) M
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) :=
    (η_ M Mᘁ).hom.hom ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1)
  let c' : BialgebraModule.Tensor K (UqSl K q n) M
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) :=
    ∑ S : SubsetCard n k,
      BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundDualVec S)
  let coord (x : BialgebraModule.Tensor K (UqSl K q n) M
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (S T : SubsetCard n k) : K :=
    BialgebraModule.dualEquiv K (UqSl K q n) M
      (((α_ Mᘁ M Mᘁ).inv ≫ (ε_ M Mᘁ ▷ Mᘁ) ≫ (λ_ Mᘁ).hom).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) x))
      (fundVec (hq := hq) T)
  have hcoord_tmul : ∀ (v : M) (ψ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)))
      (S T : SubsetCard n k),
      coord (BialgebraModule.tmul K (UqSl K q n) v ψ) S T =
        BialgebraModule.dualEquiv K (UqSl K q n) M (fundDualVec (hq := hq) S) v *
          BialgebraModule.dualEquiv K (UqSl K q n) M ψ (fundVec (hq := hq) T) := by
    intro v ψ S T
    dsimp only [coord]
    rw [hom_hom_comp_apply, hom_hom_comp_apply, FiniteHopfModuleCat.associator_inv_tmul]
    erw [FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
      FiniteHopfModuleCat.leftUnitor_hom_tmul]
    rw [LinearEquiv.apply_symm_apply, dualEquiv_smul_left]
  have hdecomp : ∀ x : BialgebraModule.Tensor K (UqSl K q n) M
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)),
      x = ∑ S : SubsetCard n k, ∑ T : SubsetCard n k,
        coord x S T •
          BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundDualVec T) := by
    intro x
    have hlin : ∀ y : M ⊗[K] (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)),
        (BialgebraModule.tensorEquiv K (UqSl K q n) M
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y =
          ∑ S : SubsetCard n k, ∑ T : SubsetCard n k,
            coord ((BialgebraModule.tensorEquiv K (UqSl K q n) M
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y) S T •
              BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundDualVec T) := by
      intro y
      refine TensorProduct.inductionOn (motive := fun y ↦
        (BialgebraModule.tensorEquiv K (UqSl K q n) M
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y =
          ∑ S : SubsetCard n k, ∑ T : SubsetCard n k,
            coord ((BialgebraModule.tensorEquiv K (UqSl K q n) M
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y) S T •
              BialgebraModule.tmul K (UqSl K q n) (fundVec (hq := hq) S) (fundDualVec T))
        y ?_ ?_
      · intro v ψ
        have htm : (BialgebraModule.tensorEquiv K (UqSl K q n) M
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm (v ⊗ₜ[K] ψ) =
            BialgebraModule.tmul K (UqSl K q n) v ψ := by
          apply (BialgebraModule.tensorEquiv K (UqSl K q n) M
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).injective
          rw [LinearEquiv.apply_symm_apply, BialgebraModule.tensorEquiv_tmul]
        rw [htm]
        conv_lhs => rw [fundObj_basis_decomp (hq := hq) v, fundObj_dual_decomp (hq := hq) ψ]
        simp only [BialgebraModule.sum_tmul, BialgebraModule.tmul_sum,
          BialgebraModule.tmul_smul, smul_sum, hcoord_tmul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
        rw [← BialgebraModule.smul_tmul', smul_smul, mul_comm]
      · intro y₁ y₂ h₁ h₂
        have hadd : ∀ S T,
            coord ((BialgebraModule.tensorEquiv K (UqSl K q n) M
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm (y₁ + y₂)) S T =
            coord ((BialgebraModule.tensorEquiv K (UqSl K q n) M
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y₁) S T +
            coord ((BialgebraModule.tensorEquiv K (UqSl K q n) M
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))).symm y₂) S T := fun S T ↦ by
          dsimp only [coord]
          rw [map_add, BialgebraModule.tmul_add, map_add]
          exact dualEquiv_add_left _ _ _
        simp only [hadd, add_smul, sum_add_distrib]
        rw [map_add, ← h₁, ← h₂]
    simpa using hlin (BialgebraModule.tensorEquiv K (UqSl K q n) M
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) x)
  -- Fold both sides into `c` and `c'` to apply `hdecomp`.
  change c = c'
  rw [hdecomp c, hdecomp c']
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  congr 1
  have hzig : ((α_ Mᘁ M Mᘁ).inv ≫ (ε_ M Mᘁ ▷ Mᘁ) ≫ (λ_ Mᘁ).hom).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) c) =
      fundDualVec (hq := hq) S := by
    have hz : (ρ_ Mᘁ).inv ≫ (Mᘁ ◁ η_ M Mᘁ) ≫
        ((α_ Mᘁ M Mᘁ).inv ≫ (ε_ M Mᘁ ▷ Mᘁ) ≫ (λ_ Mᘁ).hom) = 𝟙 Mᘁ := by
      have hce := ExactPairing.coevaluation_evaluation' (X := M) (Y := Mᘁ)
      calc (ρ_ Mᘁ).inv ≫ (Mᘁ ◁ η_ M Mᘁ) ≫
            ((α_ Mᘁ M Mᘁ).inv ≫ (ε_ M Mᘁ ▷ Mᘁ) ≫ (λ_ Mᘁ).hom)
          = (ρ_ Mᘁ).inv ≫ ((Mᘁ ◁ η_ M Mᘁ) ≫ (α_ Mᘁ M Mᘁ).inv ≫ (ε_ M Mᘁ ▷ Mᘁ)) ≫
            (λ_ Mᘁ).hom := by simp only [Category.assoc]
        _ = (ρ_ Mᘁ).inv ≫ ((ρ_ Mᘁ).hom ≫ (λ_ Mᘁ).inv) ≫ (λ_ Mᘁ).hom := by erw [hce]
        _ = 𝟙 Mᘁ := by simp
    have h1 := congrArg (fun f : Mᘁ ⟶ Mᘁ ↦ f.hom.hom (fundDualVec (hq := hq) S)) hz
    rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_id_apply,
      FiniteHopfModuleCat.rightUnitor_inv_apply] at h1
    erw [FiniteHopfModuleCat.whiskerLeft_tmul] at h1
    exact h1
  have hc_val : coord c S T = if T = S then 1 else 0 := by
    dsimp only [coord]; rw [hzig]; exact dualEquiv_fundDualVec_apply S T
  have hc'_val : coord c' S T = if T = S then 1 else 0 := by
    dsimp only [c', coord]
    rw [BialgebraModule.tmul_sum, map_sum]
    erw [dualEquiv_sum_left]
    rw [sum_eq_single S]
    · have hc0 := hcoord_tmul (fundVec (hq := hq) S) (fundDualVec S) S T
      dsimp only [coord] at hc0
      rw [hc0, dualEquiv_fundDualVec_apply, dualEquiv_fundDualVec_apply]
      simp
    · intro U _ hUS
      have hc0 := hcoord_tmul (fundVec (hq := hq) U) (fundDualVec U) S T
      dsimp only [coord] at hc0
      rw [hc0, dualEquiv_fundDualVec_apply]
      simp [hUS]
    · intro hmem; exact absurd (mem_univ S) hmem
  rw [hc_val, hc'_val]

theorem pivotalEval_fundObj_tmul {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    (v : fundObj hq n k)
    (φ : ((fundObj hq n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n))) :
    let M := fundObj hq n k
    let piv := FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) M
    ((piv.hom ▷ Mᘁ) ≫ ε_ Mᘁ Mᘁᘁ).hom.hom (BialgebraModule.tmul K (UqSl K q n) v φ) =
      (BialgebraModule.trivialEquiv K (UqSl K q n)).symm
        (BialgebraModule.dualEquiv K (UqSl K q n) M φ
          (((pivotalUnit q n : (UqSl K q n)ˣ) : UqSl K q n) • v)) := by
  intro M piv
  rw [FiniteHopfModuleCat.hom_hom_comp, LinearMap.comp_apply,
    FiniteHopfModuleCat.whiskerRight_tmul, FiniteHopfModuleCat.evaluation_tmul,
    FiniteHopfModuleCat.dualEquiv_unitEvalIso_hom_apply]

theorem pivotalCoeval_fundObj_apply {hq : q - q⁻¹ ≠ 0} (n k : ℕ) :
    let M := fundObj hq n k
    let piv := FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
      (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n) M
    (η_ Mᘁ Mᘁᘁ ≫ (Mᘁ ◁ piv.inv)).hom.hom
        ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1) =
      ∑ S : SubsetCard n k,
        q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) (fundVec S) := by
  intro M piv
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let evP : M ⊗ Mᘁ ⟶ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := (piv.hom ▷ Mᘁ) ≫ ε_ Mᘁ Mᘁᘁ
  let coevP : 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) ⟶ Mᘁ ⊗ M := η_ Mᘁ Mᘁᘁ ≫ (Mᘁ ◁ piv.inv)
  let c : BialgebraModule.Tensor K (UqSl K q n) (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M :=
    coevP.hom.hom ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1)
  let c' : BialgebraModule.Tensor K (UqSl K q n) (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M :=
    ∑ S : SubsetCard n k,
      q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) (fundVec S)
  let evalST (S T : SubsetCard n k) :
      BialgebraModule.Tensor K (UqSl K q n)
        (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M →ₗ[K] K :=
    TensorProduct.lift
      { toFun := fun φ ↦
          (BialgebraModule.dualEquiv K (UqSl K q n) M φ (fundVec (hq := hq) S)) •
            (BialgebraModule.dualEquiv K (UqSl K q n) M (fundDualVec (hq := hq) T))
        map_add' := fun φ₁ φ₂ ↦ by ext m; simp [add_mul]
        map_smul' := fun r φ ↦ by ext m; simp [mul_assoc] } ∘ₗ
      (BialgebraModule.tensorEquiv K (UqSl K q n)
        (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).toLinearMap
  have heval_tmul : ∀ (φ : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n))) (v : M)
      (S T : SubsetCard n k),
      evalST S T (BialgebraModule.tmul K (UqSl K q n) φ v) =
        BialgebraModule.dualEquiv K (UqSl K q n) M φ (fundVec (hq := hq) S) *
          BialgebraModule.dualEquiv K (UqSl K q n) M (fundDualVec (hq := hq) T) v := by
    intro φ v S T
    dsimp only [evalST]
    -- Unfold `LinearMap.comp_apply` and `LinearEquiv.coe_coe` to expose `tensorEquiv` on `tmul`.
    change TensorProduct.lift _
      (BialgebraModule.tensorEquiv K (UqSl K q n) (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M
        (BialgebraModule.tmul K (UqSl K q n) φ v)) = _
    rw [BialgebraModule.tensorEquiv_tmul]
    rfl
  have hdecomp : ∀ x : BialgebraModule.Tensor K (UqSl K q n)
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M,
      x = ∑ S : SubsetCard n k, ∑ T : SubsetCard n k,
        evalST S T x •
          BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) (fundVec T) := by
    intro x
    have hlin : ∀ y : (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) ⊗[K] M,
        (BialgebraModule.tensorEquiv K (UqSl K q n)
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).symm y =
          ∑ S, ∑ T,
            evalST S T ((BialgebraModule.tensorEquiv K (UqSl K q n)
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).symm y) •
              BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) (fundVec T) := by
      intro y
      refine TensorProduct.inductionOn (motive := fun y ↦
        (BialgebraModule.tensorEquiv K (UqSl K q n)
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).symm y =
          ∑ S, ∑ T,
            evalST S T ((BialgebraModule.tensorEquiv K (UqSl K q n)
              (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).symm y) •
              BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) S) (fundVec T))
        y ?_ ?_
      · intro φ v
        have htm : (BialgebraModule.tensorEquiv K (UqSl K q n)
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).symm (φ ⊗ₜ[K] v) =
            BialgebraModule.tmul K (UqSl K q n) φ v := by
          apply (BialgebraModule.tensorEquiv K (UqSl K q n)
            (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M).injective
          rw [LinearEquiv.apply_symm_apply, BialgebraModule.tensorEquiv_tmul]
        rw [htm]
        conv_lhs => rw [fundObj_dual_decomp (hq := hq) φ, fundObj_basis_decomp (hq := hq) v]
        simp only [BialgebraModule.sum_tmul, BialgebraModule.tmul_sum,
          BialgebraModule.tmul_smul, smul_sum, heval_tmul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
        rw [← BialgebraModule.smul_tmul', smul_smul, mul_comm]
      · intro y₁ y₂ h₁ h₂
        simp only [map_add, add_smul, sum_add_distrib]
        rw [← h₁, ← h₂]
    simpa using hlin (BialgebraModule.tensorEquiv K (UqSl K q n)
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M x)
  have hpair : ∀ (x : BialgebraModule.Tensor K (UqSl K q n)
      (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)) M) (S T : SubsetCard n k),
      BialgebraModule.dualEquiv K (UqSl K q n) M
        (((α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom).hom.hom
          (BialgebraModule.tmul K (UqSl K q n) x (fundDualVec (hq := hq) T)))
        (fundVec (hq := hq) S) =
      q ^ (2 * (invCount T.val (univ \ T.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) * evalST S T x := by
    intro x S T
    have hstep : ∀ (U V : SubsetCard n k),
        BialgebraModule.dualEquiv K (UqSl K q n) M
          (((α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom).hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              (BialgebraModule.tmul K (UqSl K q n) (fundDualVec (hq := hq) U) (fundVec V))
              (fundDualVec (hq := hq) T)))
          (fundVec (hq := hq) S) =
        if S = U ∧ V = T then
          q ^ (2 * (invCount T.val (univ \ T.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k))
        else 0 := fun U V ↦ by
      rw [hom_hom_comp_apply, hom_hom_comp_apply, FiniteHopfModuleCat.associator_hom_tmul]
      erw [FiniteHopfModuleCat.whiskerLeft_tmul]
      dsimp only [evP, M]
      rw [pivotalEval_fundObj_tmul, fundObj_pivotal_smul, map_smul, smul_eq_mul]
      erw [FiniteHopfModuleCat.rightUnitor_hom_tmul]
      rw [LinearEquiv.apply_symm_apply, dualEquiv_smul_left, dualEquiv_fundDualVec_apply,
        dualEquiv_fundDualVec_apply]
      by_cases h1 : S = U <;> by_cases h2 : V = T
      · subst h1; subst h2; simp
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    conv_lhs => rw [hdecomp x]
    simp only [BialgebraModule.sum_tmul, map_sum]
    erw [dualEquiv_sum_left]
    rw [sum_eq_single S]
    · erw [dualEquiv_sum_left]
      rw [sum_eq_single T]
      · erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, dualEquiv_smul_left]
        rw [hstep]
        simp [mul_comm]
      · intro U _ hUT
        erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, dualEquiv_smul_left]
        rw [hstep]
        simp [hUT]
      · intro hmem; exact absurd (mem_univ T) hmem
    · intro U _ hUS
      erw [dualEquiv_sum_left]
      refine sum_eq_zero fun V _ ↦ ?_
      erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, dualEquiv_smul_left]
      rw [hstep]
      simp [Ne.symm hUS]
    · intro hmem; exact absurd (mem_univ S) hmem
  have hzig_cat : (λ_ Mᘁ).inv ≫ (coevP ▷ Mᘁ) ≫ (α_ Mᘁ M Mᘁ).hom ≫
      (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom = 𝟙 Mᘁ := by
    have h1 : (coevP ▷ Mᘁ) ≫ (α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) =
        (η_ Mᘁ Mᘁᘁ ▷ Mᘁ) ≫ (α_ Mᘁ Mᘁᘁ Mᘁ).hom ≫ (Mᘁ ◁ ε_ Mᘁ Mᘁᘁ) := by
      dsimp only [coevP, evP]
      rw [MonoidalCategory.comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    have hec := ExactPairing.evaluation_coevaluation'
      (X := (Mᘁ : FiniteHopfModuleCat K (UqSl K q n)))
      (Y := ((Mᘁ : FiniteHopfModuleCat K (UqSl K q n))ᘁ : FiniteHopfModuleCat K (UqSl K q n)))
    calc (λ_ Mᘁ).inv ≫ (coevP ▷ Mᘁ) ≫ (α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom
        = (λ_ Mᘁ).inv ≫ ((coevP ▷ Mᘁ) ≫ (α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP)) ≫
          (ρ_ Mᘁ).hom := by simp only [Category.assoc]
      _ = (λ_ Mᘁ).inv ≫ ((λ_ Mᘁ).hom ≫ (ρ_ Mᘁ).inv) ≫ (ρ_ Mᘁ).hom := by rw [h1]; erw [hec]
      _ = 𝟙 Mᘁ := by simp
  have heval_c : ∀ S T : SubsetCard n k,
      evalST S T c =
        if T = S then q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount S.val (univ \ S.val) : ℤ))
        else 0 := by
    intro S T
    have hzig : ((α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) c (fundDualVec (hq := hq) T)) =
        fundDualVec (hq := hq) T := by
      have hz : (λ_ Mᘁ).inv ≫ (coevP ▷ Mᘁ) ≫
          ((α_ Mᘁ M Mᘁ).hom ≫ (Mᘁ ◁ evP) ≫ (ρ_ Mᘁ).hom) = 𝟙 Mᘁ := by
        simpa only [Category.assoc] using hzig_cat
      have h1 := congrArg (fun f : Mᘁ ⟶ Mᘁ ↦ f.hom.hom (fundDualVec (hq := hq) T)) hz
      rw [hom_hom_comp_apply, hom_hom_comp_apply, hom_hom_id_apply,
        FiniteHopfModuleCat.leftUnitor_inv_apply] at h1
      erw [FiniteHopfModuleCat.whiskerRight_tmul] at h1
      exact h1
    have hp := hpair c S T
    rw [hzig] at hp
    dsimp only [M] at hp
    rw [dualEquiv_fundDualVec_apply] at hp
    have hmul := congrArg
      (q ^ ((k : ℤ) * ((n : ℤ) - k) - 2 * (invCount T.val (univ \ T.val) : ℤ)) * ·)
      hp.symm
    rw [← mul_assoc, ← zpow_add₀ hq0] at hmul
    have hexp : (k : ℤ) * ((n : ℤ) - k) - 2 * (invCount T.val (univ \ T.val) : ℤ) +
        (2 * (invCount T.val (univ \ T.val) : ℤ) - (k : ℤ) * ((n : ℤ) - k)) = 0 := by ring
    rw [hexp, zpow_zero, one_mul] at hmul
    rw [hmul]
    by_cases hTS : T = S
    · subst hTS; simp
    · simp [hTS, Ne.symm hTS]
  -- Fold both sides into `c` and `c'` to apply `hdecomp`.
  change c = c'
  rw [hdecomp c, hdecomp c']
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  congr 1
  rw [heval_c]
  dsimp only [c']
  simp only [map_sum, map_smul, heval_tmul, smul_eq_mul]
  dsimp only [M]
  rw [sum_eq_single S]
  · simp only [dualEquiv_fundDualVec_apply, ↓reduceIte, one_mul]
    by_cases hTS : T = S
    · subst hTS; simp
    · simp [hTS, Ne.symm hTS]
  · intro U _ hUS
    simp [dualEquiv_fundDualVec_apply, Ne.symm hUS]
  · intro hmem; exact absurd (mem_univ S) hmem

/-! ### 2. Generating data `gammaData`, free lift `gammaFree`, and $0$/$n$-strand isomorphism -/

/-- Generating data for $\Gamma_n : \mathcal{FS}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$
(`webs.tex`, §3.2): $k^+ \mapsto \bigwedge_q^k \mathbb{C}_q^n$, merge $\mapsto M_{k,l}$,
split $\mapsto M'_{k,l}$, left upward tag $\mapsto D_k$, left downward tag $\mapsto
(-1)^{k(n-k)} D_{n-k}^{-1}$. -/
@[expose]
def gammaData (hq : q - q⁻¹ ≠ 0) (n : ℕ) : FreeSpiderData K n (RepSLn hq n) where
  obj k hk hkn := repSLnFund hq n k hk hkn
  merge k l _ _ _ := ObjectProperty.homMk (qExtMul hq n k l)
  split k l _ _ _ := ObjectProperty.homMk (qExtComul hq n k l)
  tagUpL k _ hkn := ObjectProperty.homMk (qExtDual hq n k hkn.le)
  tagDownL k _ hkn :=
    ((-1 : K) ^ (k * (n - k))) • ObjectProperty.homMk
      ((eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
        (Nat.sub_sub_self hkn.le).symm)).hom ≫
        (qExtDualIso hq n (n - k) (by omega)).inv)

/-- The free pivotal functor $\Gamma_n^{\mathrm{free}} : \mathcal{FS}p(\mathrm{SL}_n) \to
\mathcal{R}ep(\mathrm{SL}_n)$ obtained from `gammaData`. -/
abbrev gammaFree (hq : q - q⁻¹ ≠ 0) (n : ℕ) : FreeSpider K n ⥤ RepSLn hq n :=
  FreeSpider.lift (gammaData hq n)

/-- Canonical isomorphism in `FiniteHopfModuleCat` identifying the image of `strandObj k .up`
under `gammaFree` with `fundObj hq n k` for all $0 \le k \le n$. -/
def strandIso (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    ((gammaFree hq n).obj (FreeSpider.strandObj K n k .up)).obj ≅ fundObj hq n k :=
  if hk0 : k = 0 then
    eqToIso (by
      subst hk0
      exact congrArg (fun X ↦ ((gammaFree hq n).obj X).obj)
        (FreeSpider.strandObj_zero (K := K) (n := n) .up)) ≪≫
      (fundObjZeroIso hq n).symm ≪≫ eqToIso (by subst hk0; rfl)
  else if hkn : k < n then
    eqToIso (by
      have h1 : FreeSpider.strandObj K n k .up = FreeSpider.up K n k (by omega) hkn :=
        FreeSpider.strandObj_up_eq k (by omega) hkn
      rw [h1]; rfl) ≪≫ ρ_ (fundObj hq n k)
  else
    eqToIso (by
      have hkeq : k = n := by omega
      rw [hkeq]
      exact congrArg (fun X ↦ ((gammaFree hq n).obj X).obj)
        (FreeSpider.strandObj_top (K := K) (n := n) .up)) ≪≫
      (fundObjTopIso hq n).symm ≪≫
      eqToIso (by have hkeq : k = n := (by omega); rw [hkeq])

theorem strandIso_zero_eq {hq : q - q⁻¹ ≠ 0} (n : ℕ) :
    strandIso hq n 0 (Nat.zero_le n) =
      eqToIso (congrArg (fun X ↦ ((gammaFree hq n).obj X).obj)
        (FreeSpider.strandObj_zero (K := K) (n := n) .up)) ≪≫
      (fundObjZeroIso hq n).symm := by
  unfold strandIso
  simp only [↓reduceDIte, eqToIso_refl, Iso.trans_refl]; rfl

theorem strandIso_mid_eq {hq : q - q⁻¹ ≠ 0} {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    strandIso hq n k hkn.le =
      eqToIso (congrArg (fun X ↦ ((gammaFree hq n).obj X).obj)
        (FreeSpider.strandObj_up_eq (K := K) (n := n) k hk hkn)) ≪≫
      ρ_ (fundObj hq n k) := by
  have hk0 : k ≠ 0 := by omega
  unfold strandIso
  simp only [hk0, ↓reduceDIte, hkn]; rfl

theorem strandIso_top_eq {hq : q - q⁻¹ ≠ 0} {n : ℕ} (hn : 0 < n) :
    strandIso hq n n le_rfl =
      eqToIso (congrArg (fun X ↦ ((gammaFree hq n).obj X).obj)
        (FreeSpider.strandObj_top (K := K) (n := n) .up)) ≪≫
      (fundObjTopIso hq n).symm := by
  have hn0 : n ≠ 0 := by omega
  have hlt : ¬ n < n := lt_irrefl n
  unfold strandIso
  simp only [hn0, ↓reduceDIte, hlt, eqToIso_refl, Iso.trans_refl]; rfl

theorem gammaFree_obj_up (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.up K n k hk hkn)).obj =
      fundObj hq n k ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := rfl

theorem gammaFree_obj_down (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).obj (FreeSpider.down K n k hk hkn)).obj =
      (fundObj hq n k)ᘁ ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n)) := rfl

theorem gammaFree_map_merge (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    (μ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom ≫
      ((gammaFree hq n).map (FreeSpider.merge k l hk hl hkl)).hom =
      ((ρ_ (fundObj hq n k)).hom ⊗ₘ (ρ_ (fundObj hq n l)).hom) ≫
        qExtMul hq n k l ≫ (ρ_ (fundObj hq n (k + l))).inv := by
  let A := fundObj hq n k
  let B := fundObj hq n l
  let C := fundObj hq n (k + l)
  let B1 : FiniteHopfModuleCat K (UqSl K q n) := B ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
  -- Unfold `μ (gammaFree hq n)` and `gammaFree.map merge` in terms of `A, B, C, B1`.
  change ((α_ A (𝟙_ _) B1).hom ≫ (A ◁ (λ_ B1).hom)) ≫
    ((A ◁ (ρ_ B).hom) ≫ qExtMul hq n k l ≫ (ρ_ C).inv) =
    ((ρ_ A).hom ⊗ₘ (ρ_ B).hom) ≫ qExtMul hq n k l ≫ (ρ_ C).inv
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1; congr 1
  have h1 : (α_ A (𝟙_ (FiniteHopfModuleCat K (UqSl K q n))) B1).hom ≫
      (A ◁ (λ_ B1).hom) = (ρ_ A).hom ▷ B1 :=
    MonoidalCategory.triangle A B1
  rw [h1, ← MonoidalCategory.tensorHom_def]

theorem gammaFree_map_split (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    ((gammaFree hq n).map (FreeSpider.split k l hk hl hkl)).hom ≫
      (δ (gammaFree hq n) (FreeSpider.up K n k hk (by omega))
        (FreeSpider.up K n l hl (by omega))).hom =
      (ρ_ (fundObj hq n (k + l))).hom ≫
        qExtComul hq n k l ≫ ((ρ_ (fundObj hq n k)).inv ⊗ₘ (ρ_ (fundObj hq n l)).inv) := by
  let A := fundObj hq n k
  let B := fundObj hq n l
  let C := fundObj hq n (k + l)
  let B1 : FiniteHopfModuleCat K (UqSl K q n) := B ⊗ 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
  -- Unfold `gammaFree.map split` and `δ (gammaFree hq n)` in terms of `A, B, C, B1`.
  change ((ρ_ C).hom ≫ qExtComul hq n k l ≫ (A ◁ (ρ_ B).inv)) ≫
    ((A ◁ (λ_ B1).inv) ≫ (α_ A (𝟙_ _) B1).inv) =
    (ρ_ C).hom ≫ qExtComul hq n k l ≫ ((ρ_ A).inv ⊗ₘ (ρ_ B).inv)
  simp only [Category.assoc]
  congr 1; congr 1
  rw [MonoidalCategory.tensorHom_def]
  have h1 : (A ◁ (λ_ B1).inv) ≫ (α_ A (𝟙_ _) B1).inv = (ρ_ A).inv ▷ B1 := by
    apply (cancel_mono (α_ A (𝟙_ _) B1).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_mono (A ◁ (λ_ B1).hom)).mp
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.triangle,
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  rw [h1, ← whisker_exchange]

theorem gammaFree_map_tagUpL (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).map (FreeSpider.tagUpL k hk hkn)).hom =
      (ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k hkn.le ≫
        (ρ_ (fundObj hq n (n - k))ᘁ).inv := rfl

theorem gammaFree_map_tagDownL (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).map (FreeSpider.tagDownL k hk hkn)).hom =
      ((-1 : K) ^ (k * (n - k))) •
        ((ρ_ (fundObj hq n k)ᘁ).hom ≫
          (eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
            (Nat.sub_sub_self hkn.le).symm)).hom ≫
          (qExtDualIso hq n (n - k) (by omega)).inv ≫
          (ρ_ (fundObj hq n (n - k))).inv) := by
  -- Unfold `gammaFree.map (FreeSpider.tagDownL ...)` via `gammaData.tagDownL`.
  change (ρ_ (fundObj hq n k)ᘁ).hom ≫
    (((-1 : K) ^ (k * (n - k))) •
      ((eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
        (Nat.sub_sub_self hkn.le).symm)).hom ≫
        (qExtDualIso hq n (n - k) (by omega)).inv)) ≫
    (ρ_ (fundObj hq n (n - k))).inv = _
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]

theorem functor_map_rightAdjointMate {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]
    (F : C ⥤ D) [F.Monoidal] {X Y : C} (f : X ⟶ Y) :
    F.map (rightAdjointMate f) =
      (F.mapRightDualIso Y).hom ≫ rightAdjointMate (F.map f) ≫ (F.mapRightDualIso X).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply ExactPairing.rightHom_ext (X := F.obj X)
  rw [MonoidalCategory.comp_whiskerRight_assoc,
    Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc,
    rightAdjointMate_comp_evaluation, F.map_comp_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, MonoidalCategory.comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation,
    ← Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    ← whisker_exchange_assoc]

/-- Helper: contravariance of `rightAdjointMate`. -/
private theorem rightAdjointMate_comp_eq {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g)ᘁ = gᘁ ≫ fᘁ := by
  apply ExactPairing.rightHom_ext (X := X)
  rw [rightAdjointMate_comp_evaluation, MonoidalCategory.comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Helper: `RepSLn` right adjoint mate agrees with the underlying `FiniteHopfModuleCat` mate. -/
theorem repSLn_rightAdjointMate_hom (hq : q - q⁻¹ ≠ 0) {n : ℕ}
    {A B : RepSLn hq n} (f : A ⟶ B) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  refine @ExactPairing.rightHom_ext _ _ _ A.obj A.objᘁ B.objᘁ inferInstance _ _ ?_
  have hp := congrArg (fun g ↦ g.hom) (rightAdjointMate_comp_evaluation f)
  exact hp.trans (rightAdjointMate_comp_evaluation f.hom).symm

/-- Helper: `rightAdjointMate` is `K`-linear in `RepSLn`. -/
private theorem repSLn_rightAdjointMate_smul (hq : q - q⁻¹ ≠ 0) {n : ℕ}
    {A B : RepSLn hq n} (c : K) (f : A ⟶ B) :
    rightAdjointMate (c • f) = c • rightAdjointMate f := by
  apply ObjectProperty.hom_ext
  refine @ExactPairing.rightHom_ext _ _ _ A.obj A.objᘁ B.objᘁ inferInstance _ _ ?_
  rw [repSLn_rightAdjointMate_hom, rightAdjointMate_comp_evaluation]
  -- Unfold `(c • f).hom` and `(c • rightAdjointMate f).hom` in `RepSLn`.
  change (B.objᘁ ◁ (c • f.hom)) ≫ ε_ B.obj B.objᘁ =
    ((c • (rightAdjointMate f).hom) ▷ A.obj) ≫ ε_ A.obj A.objᘁ
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, repSLn_rightAdjointMate_hom,
    rightAdjointMate_comp_evaluation]

/-- Helper: `gammaFree.map (eqToIso h).hom = (eqToIso (congrArg ... h)).hom`. -/
private theorem gammaFree_map_eqToIso (hq : q - q⁻¹ ≠ 0) {n : ℕ}
    {X Y : FreeSpider K n} (h : X = Y) :
    (gammaFree hq n).map (eqToIso h).hom =
      (eqToIso (congrArg (gammaFree hq n).obj h)).hom := by
  subst h; simp

private theorem eqToIso_repSLn_hom (hq : q - q⁻¹ ≠ 0) {n : ℕ}
    {A B : RepSLn hq n} (h : A = B) :
    (eqToIso h).hom.hom = (eqToIso (congrArg ObjectProperty.FullSubcategory.obj h)).hom := by
  subst h; rfl

private theorem freeSpider_up_congr {n a b : ℕ} (h : a = b)
    (ha0 : 0 < a) (han : a < n) (hb0 : 0 < b) (hbn : b < n) :
    FreeSpider.up K n a ha0 han = FreeSpider.up K n b hb0 hbn := by
  subst h; rfl

private theorem freeSpider_down_congr {n a b : ℕ} (h : a = b)
    (ha0 : 0 < a) (han : a < n) (hb0 : 0 < b) (hbn : b < n) :
    FreeSpider.down K n a ha0 han = FreeSpider.down K n b hb0 hbn := by
  subst h; rfl

private theorem freeSpider_up_eq_down_dual {n a b : ℕ} (h : a = b)
    (ha0 : 0 < a) (han : a < n) (hb0 : 0 < b) (hbn : b < n) :
    FreeSpider.up K n a ha0 han = (FreeSpider.down K n b hb0 hbn)ᘁ := by
  subst h; rfl

private theorem freeSpider_down_eq_up_dual {n a b : ℕ} (h : a = b)
    (ha0 : 0 < a) (han : a < n) (hb0 : 0 < b) (hbn : b < n) :
    FreeSpider.down K n a ha0 han = (FreeSpider.up K n b hb0 hbn)ᘁ := by
  subst h; rfl

/-- The right-dual comparison isomorphism of `gammaFree` on a single upward strand $k^+$. -/
theorem gammaFree_mapRightDualIso_up (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).mapRightDualIso (FreeSpider.up K n k hk hkn)).hom =
      (ρ_ (repSLnFund hq n k hk hkn)ᘁ).hom ≫ ((ρ_ (repSLnFund hq n k hk hkn)).hom)ᘁ := by
  let d := gammaData hq n
  let X : StrictSpider K n := ⟨[⟨k, hk, hkn, .up⟩]⟩
  apply ExactPairing.rightHom_ext (X := (gammaFree hq n).obj (FreeSpider.up K n k hk hkn))
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  have hZ : ε_ (FreeSpider.up K n k hk hkn) (FreeSpider.up K n k hk hkn)ᘁ =
      (toFreeSpider K n).map (ε_ X Xᘁ) :=
    MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) X
  rw [hZ, StrictSpider.eval_singleton (K := K) ⟨k, hk, hkn, .up⟩]
  let A := repSLnFund hq n k hk hkn
  let A1 : RepSLn hq n := A ⊗ 𝟙_ (RepSLn hq n)
  -- Unfold `gammaFree` and `appendIso` on the upward strand `k⁺` via `A, A1`.
  change ((α_ Aᘁ (𝟙_ _) A1).hom ≫ Aᘁ ◁ (λ_ A1).hom) ≫
    (Aᘁ ◁ (ρ_ A).hom ≫ ε_ A Aᘁ) ≫ 𝟙 (𝟙_ (RepSLn hq n)) =
    ((ρ_ Aᘁ).hom ≫ ((ρ_ A).hom)ᘁ) ▷ A1 ≫ ε_ A1 A1ᘁ
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.triangle_assoc, rightAdjointMate_comp_evaluation]

/-- The right-dual comparison isomorphism of `gammaFree` on a single downward strand $k^-$. -/
theorem gammaFree_mapRightDualIso_down (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ((gammaFree hq n).mapRightDualIso (FreeSpider.down K n k hk hkn)).hom =
      (ρ_ (repSLnFund hq n k hk hkn)).hom ≫
        (pivotalIsoApp (repSLnFund hq n k hk hkn)).hom ≫
        ((ρ_ (repSLnFund hq n k hk hkn)ᘁ).hom)ᘁ := by
  let X : StrictSpider K n := ⟨[⟨k, hk, hkn, .down⟩]⟩
  apply ExactPairing.rightHom_ext (X := (gammaFree hq n).obj (FreeSpider.down K n k hk hkn))
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  have hZ : ε_ (FreeSpider.down K n k hk hkn) (FreeSpider.down K n k hk hkn)ᘁ =
      (toFreeSpider K n).map (ε_ X Xᘁ) :=
    MonoidalQuotient.evaluation_rightDual_obj (I := pivotalIdeal K n) X
  rw [hZ, StrictSpider.eval_singleton (K := K) ⟨k, hk, hkn, .down⟩]
  let A := repSLnFund hq n k hk hkn
  let Ad1 : RepSLn hq n := Aᘁ ⊗ 𝟙_ (RepSLn hq n)
  -- Unfold `gammaFree` and `appendIso` on the downward strand `k⁻` via `A, Ad1`.
  change ((α_ A (𝟙_ _) Ad1).hom ≫ A ◁ (λ_ Ad1).hom) ≫
    (A ◁ (ρ_ Aᘁ).hom ≫ @ExactPairing.evaluation _ _ _ Aᘁ A (pivotalExactPairing A)) ≫
      𝟙 (𝟙_ (RepSLn hq n)) =
    ((ρ_ A).hom ≫ (pivotalIsoApp A).hom ≫ ((ρ_ Aᘁ).hom)ᘁ) ▷ Ad1 ≫ ε_ Ad1 Ad1ᘁ
  rw [pivotalExactPairing_evaluation]
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, MonoidalCategory.triangle_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, whisker_exchange_assoc]

/-- Key transpose relation for $D_k$: `piv_M ≫ D_{n-k}ᘁ = (-1)^{k(n-k)} • D_k`. -/
theorem piv_comp_qExtDual_mate (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n)
        (fundObj hq n k)).hom ≫
      rightAdjointMate (qExtDual hq n (n - k) (by omega) ≫
        (eqToIso (congrArg (fun m ↦ (fundObj hq n m)ᘁ) (Nat.sub_sub_self hkn))).hom) =
      ((-1 : K) ^ (k * (n - k))) • qExtDual hq n k hkn := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply fundObj_ext; intro S
  apply fundObj_to_dual_eq; intro T
  rw [hom_hom_comp_apply, FiniteHopfModuleCat.dualEquiv_rightAdjointMate_apply,
    FiniteHopfModuleCat.dualEquiv_unitEvalIso_hom_apply, fundObj_pivotal_smul, map_smul,
    smul_eq_mul, hom_hom_comp_apply]
  have hcast : ∀ (m : ℕ) (hm : m = k)
      (w : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n m)),
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)
        ((eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) hm)).hom.hom.hom w)
        (fundVec (hq := hq) S) =
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n m) w
        (fundVec (hq := hq) ⟨S.val, S.property.trans hm.symm⟩) := by
    intro m hm w; subst hm; rfl
  rw [hcast (n - (n - k)) (Nat.sub_sub_self hkn)
    ((qExtDual hq n (n - k) (by omega)).hom.hom (fundVec T)), qExtDual_fundVec]
  -- Unfold the RHS scalar multiplication `(c • qExtDual ...).hom.hom` on `fundVec S`.
  change _ = BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n (n - k))
    ((((-1 : K) ^ (k * (n - k))) • (qExtDual hq n k hkn).hom.hom (fundVec S))) (fundVec T)
  rw [dualEquiv_smul_left, qExtDual_fundVec]
  by_cases hdisj : Disjoint S.val T.val
  · have hdisj' : Disjoint T.val S.val := hdisj.symm
    simp only [hdisj, hdisj', ↓reduceIte]
    have hcomp : T.val = univ \ S.val := by
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ Finset.disjoint_left.mp hdisj hxS hx⟩
      · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.property,
          T.property]
    have hsum : invCount S.val T.val + invCount T.val S.val = k * (n - k) := by
      have := invCount_add_swap hdisj
      rw [S.property, T.property] at this; exact this
    rw [← hcomp]
    have hsign : (-q) ^ invCount T.val S.val =
        (-1 : K) ^ invCount T.val S.val * q ^ invCount T.val S.val := by
      rw [← mul_pow, neg_one_mul]
    have hsign2 : (-q) ^ invCount S.val T.val =
        (-1 : K) ^ invCount S.val T.val * q ^ invCount S.val T.val := by
      rw [← mul_pow, neg_one_mul]
    rw [hsign, hsign2]
    have hqpow : q ^ (2 * (invCount S.val T.val : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
        q ^ (invCount T.val S.val : ℕ) = q ^ (invCount S.val T.val : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
      congr 1
      have hsumZ : (invCount S.val T.val : ℤ) + invCount T.val S.val = (k : ℤ) * ((n : ℤ) - k) := by
        have := congrArg (Nat.cast (R := ℤ)) hsum
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn] at this
        exact this
      linarith
    have hneg1 : (-1 : K) ^ invCount T.val S.val =
        (-1 : K) ^ (k * (n - k)) * (-1 : K) ^ invCount S.val T.val := by
      rw [← pow_add, ← hsum]
      have h2 : invCount S.val T.val + invCount T.val S.val + invCount S.val T.val =
          invCount T.val S.val + 2 * invCount S.val T.val := by omega
      rw [h2, pow_add, pow_mul]
      simp
    calc q ^ (2 * (invCount S.val T.val : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
          ((-1 : K) ^ invCount T.val S.val * q ^ invCount T.val S.val)
        = (-1 : K) ^ invCount T.val S.val *
          (q ^ (2 * (invCount S.val T.val : ℤ) - (k : ℤ) * ((n : ℤ) - k)) *
            q ^ invCount T.val S.val) := by ring
      _ = (-1 : K) ^ (k * (n - k)) *
            ((-1 : K) ^ invCount S.val T.val * q ^ invCount S.val T.val) := by
          rw [hqpow, hneg1]; ring
  · have hnd' : ¬ Disjoint T.val S.val := fun h ↦ hdisj h.symm
    simp [hdisj, hnd']

/-- Evaluation of `gammaFree` on `FreeSpider.tagUpR k`, proving relation (2.3) `switch_up`. -/
theorem gammaFree_map_tagUpR (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (gammaFree hq n).map (FreeSpider.tagUpR k hk hkn) =
      ((-1 : K) ^ (k * (n - k))) • (gammaFree hq n).map (FreeSpider.tagUpL k hk hkn) := by
  let F := gammaFree hq n
  let Unk := FreeSpider.up K n (n - k) (by omega) (by omega)
  have hinv : (F.mapRightDualIso Unk).inv =
      ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).inv)ᘁ ≫
        (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))ᘁ).inv := by
    apply (cancel_epi (F.mapRightDualIso Unk).hom).mp
    rw [Iso.hom_inv_id, gammaFree_mapRightDualIso_up]
    have hrm : ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).hom)ᘁ ≫
        ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).inv)ᘁ = 𝟙 _ := by
      rw [← rightAdjointMate_comp_eq, Iso.inv_hom_id, rightAdjointMate_id]
    -- Unfold `F.obj Unkᘁ` as `(repSLnFund ...)ᘁ ⊗ 𝟙_` and align `rightAdjointMate` composition.
    change 𝟙 ((repSLnFund hq n (n - k) (by omega) (by omega))ᘁ ⊗ 𝟙_ _) =
      ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))ᘁ).hom ≫
        rightAdjointMate (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).hom) ≫
      rightAdjointMate (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).inv ≫
      (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))ᘁ).inv
    rw [Category.assoc, reassoc_of% hrm, Iso.hom_inv_id]
  have htr : F.map (FreeSpider.tagUpR k hk hkn) =
      F.map (eqToIso (freeSpider_up_eq_down_dual
        (Nat.sub_sub_self hkn.le).symm hk hkn (by omega) (by omega))).hom ≫
        F.map (rightAdjointMate
          (FreeSpider.tagUpL (K := K) (n := n) (n - k) (by omega) (by omega))) :=
    F.map_comp _ _
  rw [htr, functor_map_rightAdjointMate, gammaFree_map_eqToIso,
    gammaFree_mapRightDualIso_down, hinv]
  apply ObjectProperty.hom_ext
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn.le
  have hgen : ∀ (m : ℕ) (hm : m = k) (hm0 : 0 < m) (hmn : m < n),
      (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hm.symm)).hom ≫
        ((ρ_ (fundObj hq n m)).hom ≫
          (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
            (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n)
            (fundObj hq n m)).hom ≫
          ((ρ_ (fundObj hq n m)ᘁ).hom)ᘁ) ≫
        (((ρ_ (fundObj hq n (n - k))).hom ≫ qExtDual hq n (n - k) (by omega) ≫
            (ρ_ (fundObj hq n (n - (n - k)))ᘁ).inv) ≫
          (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _)
            (show n - (n - k) = m by omega))).hom)ᘁ ≫
        ((ρ_ (fundObj hq n (n - k))).inv)ᘁ ≫ (ρ_ (fundObj hq n (n - k))ᘁ).inv =
      ((-1 : K) ^ (k * (n - k))) •
        ((ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k hkn.le ≫
          (ρ_ (fundObj hq n (n - k))ᘁ).inv) := by
    intro m hm hm0 hmn
    subst hm
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc]
    have hnat : (ρ_ (fundObj hq n (n - (n - m)))ᘁ).inv ≫
        (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _)
          (Nat.sub_sub_self hmn.le))).hom =
        (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ)
          (Nat.sub_sub_self hmn.le))).hom ≫ (ρ_ (fundObj hq n m)ᘁ).inv := by
      have hg : ∀ (a : ℕ) (ha : a = m),
          (ρ_ (fundObj hq n a)ᘁ).inv ≫
            (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ ⊗ 𝟙_ _) ha)).hom =
          (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) ha)).hom ≫
            (ρ_ (fundObj hq n m)ᘁ).inv := by
        intro a ha; subst ha; simp
      exact hg (n - (n - m)) (Nat.sub_sub_self hmn.le)
    rw [hnat]
    have hmate_simp :
        ((ρ_ (fundObj hq n m)ᘁ).hom)ᘁ ≫
        ((ρ_ (fundObj hq n (n - m))).hom ≫
          qExtDual hq n (n - m) (by omega) ≫
            (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) (Nat.sub_sub_self hmn.le))).hom ≫
          (ρ_ (fundObj hq n m)ᘁ).inv)ᘁ ≫
        ((ρ_ (fundObj hq n (n - m))).inv)ᘁ =
        (qExtDual hq n (n - m) (by omega) ≫
          (eqToIso (congrArg (fun j ↦ (fundObj hq n j)ᘁ) (Nat.sub_sub_self hmn.le))).hom)ᘁ := by
      rw [← Category.assoc (qExtDual hq n (n - m) _),
        rightAdjointMate_comp_eq, rightAdjointMate_comp_eq, Category.assoc, Category.assoc]
      have hL : ((ρ_ (fundObj hq n m)ᘁ).hom)ᘁ ≫ ((ρ_ (fundObj hq n m)ᘁ).inv)ᘁ = 𝟙 _ := by
        rw [← rightAdjointMate_comp_eq, Iso.inv_hom_id, rightAdjointMate_id]
      have hR : ((ρ_ (fundObj hq n (n - m))).hom)ᘁ ≫ ((ρ_ (fundObj hq n (n - m))).inv)ᘁ = 𝟙 _ := by
        rw [← rightAdjointMate_comp_eq, Iso.inv_hom_id, rightAdjointMate_id]
      rw [reassoc_of% hL, hR, Category.comp_id]
    rw [reassoc_of% hmate_simp, reassoc_of% (piv_comp_qExtDual_mate hq hmn.le)]
    simp only [Linear.comp_smul, Linear.smul_comp]
  have h0 := hgen (n - (n - k)) hsub (by omega) (by omega)
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id] at h0
  simp only [Category.assoc] at h0
  have hlhs : ((eqToIso (congrArg F.obj (freeSpider_up_eq_down_dual
      hsub.symm hk hkn (by omega) (by omega)))).hom ≫
      ((ρ_ (repSLnFund hq n (n - (n - k)) (by omega) (by omega))).hom ≫
        (pivotalIsoApp (repSLnFund hq n (n - (n - k)) (by omega) (by omega))).hom ≫
        ((ρ_ (repSLnFund hq n (n - (n - k)) (by omega) (by omega))ᘁ).hom)ᘁ) ≫
      (F.map (FreeSpider.tagUpL (n - k) (by omega) (by omega)))ᘁ ≫
      ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).inv)ᘁ ≫
      (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))ᘁ).inv).hom =
      (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hsub.symm)).hom ≫
      (ρ_ (fundObj hq n (n - (n - k)))).hom ≫
      (FiniteHopfModuleCat.unitEvalIso (pivotalUnit q n)
        (antipode_antipode_eq_pivotalUnit_conj (ne_zero_of_sub_inv_ne_zero hq) n)
        (fundObj hq n (n - (n - k)))).hom ≫
      ((ρ_ (fundObj hq n (n - (n - k)))ᘁ).hom)ᘁ ≫
      ((ρ_ (fundObj hq n (n - k))).hom ≫ qExtDual hq n (n - k) (by omega) ≫
        (ρ_ (fundObj hq n (n - (n - k)))ᘁ).inv)ᘁ ≫
      ((ρ_ (fundObj hq n (n - k))).inv)ᘁ ≫ (ρ_ (fundObj hq n (n - k))ᘁ).inv := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, eqToIso_repSLn_hom]
    congr 1
    -- Unfold `RepSLn` morphism composition and `F.mapRightDualIso` components on `n - (n - k)`.
    change ((ρ_ (repSLnFund hq n (n - (n - k)) (by omega) (by omega))).hom ≫
        (pivotalIsoApp (repSLnFund hq n (n - (n - k)) (by omega) (by omega))).hom ≫
        ((ρ_ (repSLnFund hq n (n - (n - k)) (by omega) (by omega))ᘁ).hom)ᘁ).hom ≫
      (F.map (FreeSpider.tagUpL (n - k) (by omega) (by omega)))ᘁ.hom ≫
      ((ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))).inv)ᘁ.hom ≫
      (ρ_ (repSLnFund hq n (n - k) (by omega) (by omega))ᘁ).inv.hom = _
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    rw [repSLn_rightAdjointMate_hom, repSLn_rightAdjointMate_hom, repSLn_rightAdjointMate_hom]
    congr 1; congr 1
    let : NatTrans.IsMonoidal (repSLnPivotalNatIso (hq := hq) (n := n)).hom :=
      repSLnPivotalNatIso_isMonoidal
    exact congrArg (fun e ↦ e.hom.hom)
      (pivotalIsoApp_pivotalCategoryOfRightRigid (repSLnPivotalNatIso (hq := hq) (n := n))
        (repSLnFund hq n (n - (n - k)) (by omega) (by omega)))
  exact hlhs.trans h0

/-- **Relation (2.3) (`eq:switch`, upward)** holds under `gammaFree`. -/
theorem gammaFree_switch_up (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (gammaFree hq n).map
      (FreeSpider.tagUpL (K := K) (n := n) k hk hkn -
        ((-1 : K) ^ (k * (n - k))) • FreeSpider.tagUpR (K := K) (n := n) k hk hkn) = 0 := by
  rw [Functor.map_sub, Functor.map_smul, gammaFree_map_tagUpR hq hk hkn, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  simp

/-- Helper: `F(tagDownL (n - k))` and `F(tagUpL k)` compose to `(-1)^{k(n-k)} • 𝟙`. -/
private theorem gammaFree_tagDownL_comp_tagUpL (hq : q - q⁻¹ ≠ 0) {n k : ℕ}
    (hk : 0 < k) (hkn : k < n) :
    (((-1 : K) ^ (k * (n - k))) •
        (gammaFree hq n).map (FreeSpider.tagDownL (n - k) (by omega) (by omega))) ≫
      (gammaFree hq n).map (eqToIso (freeSpider_up_congr
        (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn)).hom ≫
      (gammaFree hq n).map (FreeSpider.tagUpL k hk hkn) =
      𝟙 ((gammaFree hq n).obj (FreeSpider.down K n (n - k) (by omega) (by omega))) := by
  let F := gammaFree hq n
  rw [gammaFree_map_eqToIso]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, eqToIso_repSLn_hom]
  let td : (fundObj hq n (n - k))ᘁ ⊗ 𝟙_ _ ⟶ fundObj hq n (n - (n - k)) ⊗ 𝟙_ _ :=
    (F.map (FreeSpider.tagDownL (n - k) (by omega) (by omega))).hom
  let tu : fundObj hq n k ⊗ 𝟙_ _ ⟶ (fundObj hq n (n - k))ᘁ ⊗ 𝟙_ _ :=
    (F.map (FreeSpider.tagUpL k hk hkn)).hom
  have htd : td = ((-1 : K) ^ ((n - k) * (n - (n - k)))) •
      ((ρ_ (fundObj hq n (n - k))ᘁ).hom ≫
        (eqToIso (congrArg (fun m ↦ FiniteHopfModuleCat.dual (fundObj hq n m))
          (Nat.sub_sub_self (show n - k ≤ n by omega)).symm)).hom ≫
        (qExtDualIso hq n (n - (n - k)) (by omega)).inv ≫
        (ρ_ (fundObj hq n (n - (n - k)))).inv) :=
    gammaFree_map_tagDownL hq (by omega) (by omega)
  have htu : tu = (ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k hkn.le ≫
      (ρ_ (fundObj hq n (n - k))ᘁ).inv :=
    gammaFree_map_tagUpL hq hk hkn
  -- Fold `F.map tagDownL` and `F.map tagUpL` into `td`, `tu` and unfold `RepSLn` smul.
  change (((-1 : K) ^ (k * (n - k))) • td) ≫
      (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) (Nat.sub_sub_self hkn.le))).hom ≫ tu =
      𝟙 ((fundObj hq n (n - k))ᘁ ⊗ 𝟙_ _)
  have hpow : (-1 : K) ^ (k * (n - k)) * (-1 : K) ^ ((n - k) * (n - (n - k))) = 1 := by
    rw [Nat.sub_sub_self hkn.le, mul_comm (n - k) k, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [htd, htu, smul_smul, hpow, one_smul]
  simp only [Category.assoc]
  have hstep : ∀ (b : ℕ) (hb : b = k),
      (ρ_ (fundObj hq n (n - k))ᘁ).hom ≫
        (eqToIso (congrArg (fun m ↦ (fundObj hq n m)ᘁ) (by omega : n - k = n - b))).hom ≫
        (qExtDualIso hq n b (by omega)).inv ≫ (ρ_ (fundObj hq n b)).inv ≫
        (eqToIso (congrArg (fun j ↦ fundObj hq n j ⊗ 𝟙_ _) hb)).hom ≫
        (ρ_ (fundObj hq n k)).hom ≫ qExtDual hq n k hkn.le ≫
        (ρ_ (fundObj hq n (n - k))ᘁ).inv =
      𝟙 ((fundObj hq n (n - k))ᘁ ⊗ 𝟙_ _) := by
    intro b hb; subst hb
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Iso.inv_hom_id_assoc]
    rw [← qExtDualIso_hom hq n b hkn.le, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  exact hstep (n - (n - k)) (Nat.sub_sub_self hkn.le)

/-- Evaluation of `gammaFree` on `FreeSpider.tagDownR k`, proving arrow-reversed Eq. (2.3). -/
theorem gammaFree_map_tagDownR (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (gammaFree hq n).map (FreeSpider.tagDownR k hk hkn) =
      ((-1 : K) ^ (k * (n - k))) • (gammaFree hq n).map (FreeSpider.tagDownL k hk hkn) := by
  let F := gammaFree hq n
  have hsub_k : n - (n - k) = k := Nat.sub_sub_self hkn.le
  have hsub_nk : n - (n - (n - k)) = n - k := Nat.sub_sub_self (show n - k ≤ n by omega)
  -- Step 1: Take `rightAdjointMate` of `gammaFree_tagDownL_comp_tagUpL k`
  have hmate_eq :
      (F.map (FreeSpider.tagUpL k hk hkn))ᘁ ≫
      (F.map (eqToIso (freeSpider_up_congr hsub_k (by omega) (by omega) hk hkn)).hom)ᘁ ≫
      (F.map (FreeSpider.tagDownL (n - k) (by omega) (by omega)))ᘁ =
      ((-1 : K) ^ (k * (n - k))) •
        𝟙 (F.obj (FreeSpider.down K n (n - k) (by omega) (by omega)))ᘁ := by
    have hm := congrArg rightAdjointMate (gammaFree_tagDownL_comp_tagUpL hq hk hkn)
    rw [rightAdjointMate_id, Linear.smul_comp, repSLn_rightAdjointMate_smul] at hm
    have hm2 := congrArg (((-1 : K) ^ (k * (n - k))) • ·) hm
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at hm2
    simp only [neg_one_sq, one_pow, one_smul] at hm2
    rw [rightAdjointMate_comp_eq, rightAdjointMate_comp_eq, Category.assoc] at hm2
    exact hm2
  -- Step 2: Deduce `F(tagUpR (n - k)) ≫ eq ≫ F(tagDownR k) = (-1)^{k(n-k)} • 𝟙`
  have hcomp_mate :
      F.map (FreeSpider.tagUpR (n - k) (by omega) (by omega)) ≫
      F.map (eqToIso (freeSpider_down_congr hsub_k (by omega) (by omega) hk hkn)).hom ≫
      F.map (FreeSpider.tagDownR k hk hkn) =
      ((-1 : K) ^ (k * (n - k))) •
        𝟙 (F.obj (FreeSpider.up K n (n - k) (by omega) (by omega))) := by
    have htr1 : F.map (FreeSpider.tagUpR (n - k) (by omega) (by omega)) =
        F.map (eqToIso (freeSpider_up_eq_down_dual
          hsub_nk.symm (by omega) (by omega) (by omega) (by omega))).hom ≫
        F.map (rightAdjointMate
          (FreeSpider.tagUpL (K := K) (n := n) (n - (n - k)) (by omega) (by omega))) :=
      F.map_comp _ _
    have htr2 : F.map (FreeSpider.tagDownR k hk hkn) =
        F.map (eqToIso (freeSpider_down_eq_up_dual
          hsub_k.symm hk hkn (by omega) (by omega))).hom ≫
        F.map (rightAdjointMate
          (FreeSpider.tagDownL (K := K) (n := n) (n - k) (by omega) (by omega))) :=
      F.map_comp _ _
    have hgen : ∀ (a : ℕ) (ha : a = k) (ha0 : 0 < a) (han : a < n)
        (h_up1 : FreeSpider.up K n (n - k) (by omega) (by omega) =
          (FreeSpider.down K n (n - a) (by omega) (by omega))ᘁ)
        (h_dn1 : (FreeSpider.up K n a ha0 han)ᘁ = FreeSpider.down K n k hk hkn)
        (h_dn2 : FreeSpider.down K n k hk hkn = (FreeSpider.up K n a ha0 han)ᘁ)
        (h_up_a : FreeSpider.up K n (n - (n - k)) (by omega) (by omega) =
          FreeSpider.up K n a ha0 han),
        (F.map (eqToIso h_up1).hom ≫
        (F.mapRightDualIso (FreeSpider.down K n (n - a) (by omega) (by omega))).hom ≫
        rightAdjointMate (F.map (FreeSpider.tagUpL a ha0 han)) ≫
        (F.mapRightDualIso (FreeSpider.up K n a ha0 han)).inv) ≫
        F.map (eqToIso h_dn1).hom ≫
        (F.map (eqToIso h_dn2).hom ≫
        (F.mapRightDualIso (FreeSpider.up K n a ha0 han)).hom ≫
        rightAdjointMate (F.map (eqToIso h_up_a).hom) ≫
        rightAdjointMate (F.map (FreeSpider.tagDownL (n - k) (by omega) (by omega))) ≫
        (F.mapRightDualIso (FreeSpider.down K n (n - k) (by omega) (by omega))).inv) =
        ((-1 : K) ^ (k * (n - k))) •
          𝟙 (F.obj (FreeSpider.up K n (n - k) (by omega) (by omega))) := by
      intro a ha ha0 han h_up1 h_dn1 h_dn2 h_up_a
      subst ha
      have h_u1 : ∀ {Z : RepSLn hq n}
          (g : F.obj (FreeSpider.down K n (n - a) (by omega) (by omega))ᘁ ⟶ Z),
          F.map (eqToIso h_up1).hom ≫ g = g := fun g ↦ by
        rw [gammaFree_map_eqToIso]; exact Category.id_comp g
      have h_d12 : F.map (eqToIso h_dn1).hom ≫ F.map (eqToIso h_dn2).hom =
          𝟙 (F.obj (FreeSpider.up K n a ha0 han)ᘁ) := by
        rw [← F.map_comp, eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl, F.map_id]
      simp only [Category.assoc]
      rw [h_u1, reassoc_of% h_d12, Iso.inv_hom_id_assoc, reassoc_of% hmate_eq]
      -- Identify `F.obj (FreeSpider.up ...)` with `F.obj (FreeSpider.down ...)ᘁ` after `subst ha`.
      change _ = ((-1 : K) ^ (a * (n - a))) •
        𝟙 (F.obj (FreeSpider.down K n (n - a) (by omega) (by omega))ᘁ)
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
    have h0 := hgen (n - (n - k)) hsub_k (by omega) (by omega)
      (freeSpider_up_eq_down_dual hsub_nk.symm (by omega) (by omega) (by omega) (by omega))
      (freeSpider_down_congr hsub_k (by omega) (by omega) hk hkn)
      (freeSpider_down_eq_up_dual hsub_k.symm hk hkn (by omega) (by omega)) rfl
    simp only [eqToIso_refl, Iso.refl_hom, F.map_id, rightAdjointMate_id, Category.id_comp] at h0
    rw [htr1, htr2, functor_map_rightAdjointMate, functor_map_rightAdjointMate]
    exact h0
  -- Step 3: Substitute `gammaFree_map_tagUpR (n - k)` and cancel `F(tagUpL (n - k))`
  have hpow : (-1 : K) ^ ((n - k) * (n - (n - k))) = (-1 : K) ^ (k * (n - k)) := by
    rw [hsub_k, mul_comm]
  rw [gammaFree_map_tagUpR hq (by omega) (by omega), hpow, Linear.smul_comp] at hcomp_mate
  have hcancel := congrArg (((-1 : K) ^ (k * (n - k))) • ·) hcomp_mate
  rw [smul_smul, smul_smul, ← pow_add, ← two_mul, pow_mul] at hcancel
  simp only [neg_one_sq, one_pow, one_smul] at hcancel
  have hleft := gammaFree_tagDownL_comp_tagUpL hq (n := n) (k := n - k) (by omega) (by omega)
  have hbridge := congrArg (· ≫
      F.map (eqToIso (freeSpider_down_congr hsub_k (by omega) (by omega) hk hkn)).hom ≫
      F.map (FreeSpider.tagDownR k hk hkn)) hleft
  rw [Category.assoc, Category.assoc, hcancel, Category.comp_id, Category.id_comp, hpow] at hbridge
  have hgen_fin : ∀ (a : ℕ) (ha : a = k) (ha0 : 0 < a) (han : a < n)
      (h1 : FreeSpider.up K n (n - a) (by omega) (by omega) =
        FreeSpider.up K n (n - k) (by omega) (by omega))
      (h2 : FreeSpider.down K n a ha0 han = FreeSpider.down K n k hk hkn),
      (((-1 : K) ^ (k * (n - k))) • F.map (FreeSpider.tagDownL a ha0 han)) ≫
        F.map (eqToIso h1).hom =
        F.map (eqToIso h2).hom ≫ F.map (FreeSpider.tagDownR k hk hkn) →
      F.map (FreeSpider.tagDownR k hk hkn) =
        ((-1 : K) ^ (k * (n - k))) • F.map (FreeSpider.tagDownL k hk hkn) := by
    intro a ha ha0 han h1 h2 heq
    subst ha
    simpa only [eqToIso_refl, Iso.refl_hom, F.map_id, Category.id_comp, Category.comp_id]
      using heq.symm
  exact hgen_fin (n - (n - k)) hsub_k (by omega) (by omega) _ _ hbridge

/-- Arrow-reversed **Relation (2.3) (`eq:switch`, downward)** holds under `gammaFree`. -/
theorem gammaFree_switch_down (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (gammaFree hq n).map
      (FreeSpider.tagDownL (K := K) (n := n) k hk hkn -
        ((-1 : K) ^ (k * (n - k))) • FreeSpider.tagDownR (K := K) (n := n) k hk hkn) = 0 := by
  rw [Functor.map_sub, Functor.map_smul, gammaFree_map_tagDownR hq hk hkn, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  simp

end GammaSetup

end Papers.arxiv_1210_6437

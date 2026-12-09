/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExterior

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shared Equivariance Helpers and Multiplication Morphism $M_{k,l}$

Formalizes the shared inversion-count and equivariance helpers together with the multiplication
morphism $M_{k,l} : \bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l \mathbb{C}_q^n \to
\bigwedge_q^{k+l} \mathbb{C}_q^n$ from **Lemma 3.1.1 (`lem:slnmaps`)** of Cautis–Kamnitzer–Morrison
(`arXiv:1210.6437v4`, §3.1).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

section GeneratingMapsMul

variable {K : Type*} [Field K] {q : K}

/-! ### 1. Shared inversion and extensionality helpers -/

/-- Adjacent swap `i+1 ↦ i` on the left changes `ℓ(S, T)` by `1` if `i+1 ∈ T`, else `0`. -/
theorem invCount_swapElem_adj_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set a : Fin n := ⟨i.val + 1, by omega⟩
  set b : Fin n := ⟨i.val, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hS : S = S.erase a ∪ {a} := by
    ext x; simp only [mem_union, mem_erase, mem_singleton]; by_cases h : x = a <;> simp [h, ha]
  have hS' : swapElem S a b = S.erase a ∪ {b} := by
    ext x; simp only [swapElem_mem_iff, mem_union, mem_erase, mem_singleton]; tauto
  have hd1 : Disjoint (S.erase a) {a} := by simp
  have hd2 : Disjoint (S.erase a) {b} := by
    rw [disjoint_singleton_right]; exact fun h ↦ hb (mem_of_mem_erase h)
  have h1 := invCount_union_left (T := T) hd2; rw [← hS'] at h1
  have h2 := invCount_union_left (T := T) hd1; rw [← hS] at h2
  rw [h1, h2]
  push_cast
  have hsing : invCount {b} T = invCount {a} T + if a ∈ T then 1 else 0 := by
    rw [invCount_singleton_left, invCount_singleton_left]
    by_cases haT : a ∈ T
    · simp only [haT, ↓reduceIte]
      have hfil : T.filter (fun j ↦ b < j) = insert a (T.filter (fun j ↦ a < j)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hxT, hbx⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · right; refine ⟨hxT, Fin.mk_lt_mk.mpr ?_⟩
            have h1 : b.val < x.val := hbx
            have h2 : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
            dsimp [a, b] at h1 h2 ⊢; omega
        · rintro (rfl | ⟨hxT, hax⟩)
          · exact ⟨haT, hba⟩
          · exact ⟨hxT, lt_trans hba hax⟩
      rw [hfil, card_insert_of_notMem]; simp
    · simp only [haT, ↓reduceIte, add_zero]
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxT, hbx⟩
        refine ⟨hxT, Fin.mk_lt_mk.mpr ?_⟩
        have hne : x ≠ a := fun h ↦ haT (h ▸ hxT)
        have h1 : b.val < x.val := hbx
        have h2 : x.val ≠ a.val := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxT, hax⟩; exact ⟨hxT, lt_trans hba hax⟩
  rw [hsing]; push_cast; ring

/-- Adjacent swap `i+1 ↦ i` on the right changes `ℓ(S, T)` by `-1` if `i ∈ S`, else `0`. -/
theorem invCount_swapElem_adj_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.val, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.val, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set a : Fin n := ⟨i.val + 1, by omega⟩
  set b : Fin n := ⟨i.val, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hT : T = T.erase a ∪ {a} := by
    ext x; simp only [mem_union, mem_erase, mem_singleton]; by_cases h : x = a <;> simp [h, ha]
  have hT' : swapElem T a b = T.erase a ∪ {b} := by
    ext x; simp only [swapElem_mem_iff, mem_union, mem_erase, mem_singleton]; tauto
  have hd1 : Disjoint (T.erase a) {a} := by simp
  have hd2 : Disjoint (T.erase a) {b} := by
    rw [disjoint_singleton_right]; exact fun h ↦ hb (mem_of_mem_erase h)
  have h1 := invCount_union_right (S := S) hd2; rw [← hT'] at h1
  have h2 := invCount_union_right (S := S) hd1; rw [← hT] at h2
  rw [h1, h2]
  push_cast
  have hsing : invCount S {a} = invCount S {b} + if b ∈ S then 1 else 0 := by
    rw [invCount_singleton_right, invCount_singleton_right]
    by_cases hbS : b ∈ S
    · simp only [hbS, ↓reduceIte]
      have hfil : S.filter (fun j ↦ j < a) = insert b (S.filter (fun j ↦ j < b)) := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hxS, hxa⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · right; refine ⟨hxS, Fin.mk_lt_mk.mpr ?_⟩
            have h1 : x.val < a.val := hxa
            have h2 : x.val ≠ b.val := fun h ↦ hxb (Fin.ext h)
            dsimp [a, b] at h1 h2 ⊢; omega
        · rintro (rfl | ⟨hxS, hxb⟩)
          · exact ⟨hbS, hba⟩
          · exact ⟨hxS, lt_trans hxb hba⟩
      rw [hfil, card_insert_of_notMem]; simp
    · simp only [hbS, ↓reduceIte, add_zero]
      congr 1; ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxS, hxa⟩
        refine ⟨hxS, Fin.mk_lt_mk.mpr ?_⟩
        have hne : x ≠ b := fun h ↦ hbS (h ▸ hxS)
        have h1 : x.val < a.val := hxa
        have h2 : x.val ≠ b.val := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxS, hxb⟩; exact ⟨hxS, lt_trans hxb hba⟩
  rw [hsing]; push_cast; ring

/-- Adjacent swap `i ↦ i+1` on the left changes `ℓ(S, T)` by `-1` if `i+1 ∈ T`, else `0`. -/
theorem invCount_swapElem_adj_F_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.val + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set S' := swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ S' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := invCount_swapElem_adj_left i (T := T) ha' hb'
  rw [swapElem_swapElem ha hb] at h; linarith

/-- Adjacent swap `i ↦ i+1` on the right changes `ℓ(S, T)` by `1` if `i ∈ S`, else `0`. -/
theorem invCount_swapElem_adj_F_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.val, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.val + 1, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.val, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set T' := swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have ha' : (⟨i.val + 1, by omega⟩ : Fin n) ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.val, by omega⟩ : Fin n) ∉ T' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := invCount_swapElem_adj_right i (S := S) ha' hb'
  rw [swapElem_swapElem ha hb] at h; linarith

/-- A `K`-linear map between `UqSl K q n`-modules is `UqSl K q n`-linear if it intertwines
`ckmE`, `ckmF`, `ckmK`, and `ckmKInv`. -/
theorem uqSl_linear_of_generators {q : K} {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module K V] [Module (UqSl K q n) V]
    [IsScalarTower K (UqSl K q n) V]
    [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W]
    (φ : V →ₗ[K] W)
    (hE : ∀ i v, φ (ckmE (n := n) q i • v) = ckmE (n := n) q i • φ v)
    (hF : ∀ i v, φ (ckmF (n := n) q i • v) = ckmF (n := n) q i • φ v)
    (hK : ∀ i v, φ (ckmK (n := n) q i • v) = ckmK (n := n) q i • φ v)
    (hKI : ∀ i v, φ (ckmKInv (n := n) q i • v) = ckmKInv (n := n) q i • φ v) :
    ∀ (a : UqSl K q n) (v : V), φ (a • v) = a • φ v := by
  intro a
  induction a using PaperLib.DrinfeldJimbo.induction with
  | algebraMap_mem r => intro v; rw [algebraMap_smul, algebraMap_smul, map_smul]
  | e_mem i => exact hF i
  | f_mem i => exact hE i
  | k_mem i => exact hKI i
  | kInv_mem i => exact hK i
  | add_mem hx hy => intro v; rw [add_smul, map_add, hx, hy, add_smul]
  | mul_mem hx hy => intro v; rw [mul_smul, hx, hy, mul_smul]

/-- Basis induction principle for `QExtMod hq n k`. -/
theorem qExtMod_induction {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {P : QExtMod hq n k → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : K) x, P x → P (c • x))
    (hbas : ∀ S : SubsetCard n k, P (QExtMod.basisVec S)) (v : QExtMod hq n k) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single S c =>
    rw [← QExtMod.smul_basisVec_eq_single (hq := hq) S c]
    exact hsmul c _ (hbas S)

/-- Action of an element with a two-term coproduct on `BialgebraModule.tmul`. -/
theorem smul_tmul_of_comul_add {n : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ a₂ b₂ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂) (m : M) (w : N) :
    a • BialgebraModule.tmul K (UqSl K q n) m w =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • m) (b₁ • w) +
      BialgebraModule.tmul K (UqSl K q n) (a₂ • m) (b₂ • w) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, map_add, BialgebraModule.tensorPairAction_tmul]

/-- Action of an element with a single-term coproduct on `BialgebraModule.tmul`. -/
theorem smul_tmul_of_comul_single {n : ℕ} {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁) (m : M) (w : N) :
    a • BialgebraModule.tmul K (UqSl K q n) m w =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • m) (b₁ • w) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, BialgebraModule.tensorPairAction_tmul]

/-- Tensor identification between `(fundObj hq n k ⊗ fundObj hq n l : Type _)` and
`BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l)`. -/
def fundObjTensorEquiv (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    ((fundObj hq n k ⊗ fundObj hq n l : FiniteHopfModuleCat K (UqSl K q n)) : Type _) ≃ₗ[UqSl K q n]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) :=
  BialgebraModule.tensorCongr K (UqSl K q n) (fundObjEquiv hq n k) (fundObjEquiv hq n l)

theorem fundObjTensorEquiv_tmul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ)
    (v : fundObj hq n k) (w : fundObj hq n l) :
    fundObjTensorEquiv hq n k l (BialgebraModule.tmul K (UqSl K q n) v w) =
      BialgebraModule.tmul K (UqSl K q n) (fundObjEquiv hq n k v) (fundObjEquiv hq n l w) :=
  BialgebraModule.tensorCongr_tmul K (UqSl K q n) (fundObjEquiv hq n k) (fundObjEquiv hq n l) v w

/-- Dual identification between `(FiniteHopfModuleCat.dual (fundObj hq n k) : Type _)` and
`BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k)`. -/
def fundObjDualEquiv (hq : q - q⁻¹ ≠ 0) (n k : ℕ) :
    ((FiniteHopfModuleCat.dual (fundObj hq n k) : FiniteHopfModuleCat K (UqSl K q n)) : Type _)
      ≃ₗ[UqSl K q n] BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k) :=
  let eK : (fundObj hq n k : Type _) ≃ₗ[K] QExtMod hq n k :=
    (fundObjEquiv hq n k).restrictScalars K
  let fwd (α : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k)) :
      BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n k)).symm
      ((BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) α).comp eK.symm.toLinearMap)
  let bwd (α : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k)) :
      BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k)).symm
      ((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n k) α).comp eK.toLinearMap)
  { toFun := fwd
    invFun := bwd
    left_inv := fun α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      dsimp only [fwd, bwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
    right_inv := fun α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      dsimp only [fwd, bwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])
    map_add' := fun α β ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := α
      let β' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := β
      -- Identify the `FiniteHopfModuleCat.dual` carrier with `BialgebraModule.Dual`.
      change (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd (α' + β'))) x =
        (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd α' + fwd β')) x
      dsimp only [fwd]
      simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply,
        LinearMap.comp_apply])
    map_smul' := fun a α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := α
      -- Identify the `FiniteHopfModuleCat.dual` carrier with `BialgebraModule.Dual`.
      change (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd (a • α'))) x =
        (BialgebraModule.dualEquiv K (UqSl K q n) _ (a • fwd α')) x
      dsimp only [fwd]
      rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        BialgebraModule.dualEquiv_smul_apply, BialgebraModule.dualEquiv_smul_apply,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact congrArg (BialgebraModule.dualEquiv K (UqSl K q n) _ α')
        (map_smul (fundObjEquiv hq n k).symm (HopfAlgebra.antipode K a) x).symm) }

theorem fundObjDualEquiv_apply (hq : q - q⁻¹ ≠ 0) (n k : ℕ)
    (α : (FiniteHopfModuleCat.dual (fundObj hq n k) : FiniteHopfModuleCat K (UqSl K q n)))
    (v : QExtMod hq n k) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n k) (fundObjDualEquiv hq n k α) v =
      BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) α
        ((fundObjEquiv hq n k).symm v) := by
  let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := α
  -- Unfold `fundObjDualEquiv` and identify `FiniteHopfModuleCat.dual` with `BialgebraModule.Dual`.
  change (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n k)
    ((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n k)).symm
      (BialgebraModule.dualEquiv K (UqSl K q n) (fundObj hq n k) α' ∘ₗ
        ((fundObjEquiv hq n k).restrictScalars K).symm.toLinearMap))) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Basis induction principle for
`BialgebraModule.Tensor K (UqSl K q n) (QExtMod _) (QExtMod _)`. -/
theorem qExtMod_tensor_induction {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    {P : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : K) x, P x → P (c • x))
    (hbas : ∀ (S : SubsetCard n k) (T : SubsetCard n l),
      P (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)))
    (v : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l)) : P v := by
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l)
  suffices ∀ t : QExtMod hq n k ⊗[K] QExtMod hq n l, P (e.symm t) by simpa using this (e v)
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul u w =>
    refine qExtMod_induction (P := fun u ↦ P (e.symm (u ⊗ₜ[K] w)))
      (by simpa using h0)
      (fun x y hx hy ↦ by rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ hx hy)
      (fun c x hx ↦ by rw [← TensorProduct.smul_tmul', map_smul]; exact hsmul c _ hx)
      (fun S ↦ qExtMod_induction (P := fun w ↦ P (e.symm (QExtMod.basisVec S ⊗ₜ[K] w)))
        (by simpa using h0)
        (fun x y hx hy ↦ by rw [TensorProduct.tmul_add, map_add]; exact hadd _ _ hx hy)
        (fun c x hx ↦ by
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', map_smul]; exact hsmul c _ hx)
        (fun T ↦ by
          rw [show e.symm (QExtMod.basisVec S ⊗ₜ[K] QExtMod.basisVec T) =
            BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T) from
            BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) _ _]
          exact hbas S T) w) u

/-- Extensionality for `BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k)`. -/
theorem qExtMod_dual_ext {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {f g : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n k)}
    (h : ∀ T : SubsetCard n k,
      BialgebraModule.dualEquiv K (UqSl K q n) _ f (QExtMod.basisVec T) =
      BialgebraModule.dualEquiv K (UqSl K q n) _ g (QExtMod.basisVec T)) : f = g := by
  apply (BialgebraModule.dualEquiv K (UqSl K q n) _).injective
  ext u
  refine qExtMod_induction (P := fun u ↦
    BialgebraModule.dualEquiv K (UqSl K q n) _ f u =
    BialgebraModule.dualEquiv K (UqSl K q n) _ g u)
    (by simp) (fun x y hx hy ↦ by simp [hx, hy])
    (fun c x hx ↦ by simp [hx]) h u

/-- A `K`-linear map on `QExtMod hq n k` is `a`-equivariant if it is so on basis vectors. -/
theorem uqSl_eq_on_qExtMod {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W] (φ : QExtMod hq n k →ₗ[K] W) (a : UqSl K q n)
    (h : ∀ S : SubsetCard n k, φ (a • QExtMod.basisVec S) = a • φ (QExtMod.basisVec S)) :
    ∀ v, φ (a • v) = a • φ v :=
  qExtMod_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun c _ hx ↦ by rw [smul_comm, map_smul, hx, ← smul_comm, map_smul]) h

private theorem uqSl_eq_on_qExtMod_tensor {hq : q - q⁻¹ ≠ 0} {n k l : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] [Module (UqSl K q n) W]
    [IsScalarTower K (UqSl K q n) W]
    (φ : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) →ₗ[K] W)
    (a : UqSl K q n)
    (h : ∀ (S : SubsetCard n k) (T : SubsetCard n l),
      φ (a • BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
        a • φ (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T))) :
    ∀ v, φ (a • v) = a • φ v :=
  qExtMod_tensor_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
    (fun c _ hx ↦ by rw [smul_comm, map_smul, hx, ← smul_comm, map_smul]) h

/-! ### 2. Multiplication morphism $M_{k,l}$ -/

/-- Swapping `a ↦ b` on the left preserves disjointness iff swapping on the right does
(when `b ∉ S, T`). -/
theorem swapElem_disjoint_iff {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hbS : b ∉ S) (hbT : b ∉ T) :
    Disjoint (swapElem S a b) T ↔ Disjoint S (swapElem T a b) := by
  simp only [Finset.disjoint_left, swapElem_mem_iff]
  constructor
  · intro h x hxS hxT'
    rcases hxT' with rfl | ⟨hxa, hxT⟩
    · exact hbS hxS
    · exact h (Or.inr ⟨hxa, hxS⟩) hxT
  · intro h x hxS' hxT
    rcases hxS' with rfl | ⟨hxa, hxS⟩
    · exact hbT hxT
    · exact h hxS (Or.inr ⟨hxa, hxT⟩)

private theorem swapElem_union_swapElem {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (haS : a ∈ S) (haT : a ∈ T) : swapElem S a b ∪ T = S ∪ swapElem T a b := by
  ext x; simp only [mem_union, swapElem_mem_iff]
  by_cases hxa : x = a
  · subst hxa; simp [haS, haT]
  · tauto

private theorem swapElem_not_disjoint_of_not_both {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hST : ¬ Disjoint S T) (hS : a ∈ S ∧ b ∉ S) (hnot : ¬ ((a ∈ S ∧ b ∉ S) ∧ (a ∈ T ∧ b ∉ T))) :
    ¬ Disjoint (swapElem S a b) T := by
  intro hd
  obtain ⟨x, hxS, hxT⟩ := Finset.not_disjoint_iff.mp hST
  by_cases hxa : x = a
  · subst hxa
    have hbT : b ∈ T := by by_contra hnb; exact hnot ⟨hS, hxT, hnb⟩
    exact Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
  · exact Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inr ⟨hxa, hxS⟩)) hxT

private def qExtMulKLinear (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) →ₗ[K]
      QExtMod hq n (k + l) :=
  QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ
    qExtMulLinear q n k l ∘ₗ
    TensorProduct.map QExtMod.toFinsuppEquiv.toLinearMap QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
    (BialgebraModule.tensorEquiv K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l)).toLinearMap

private theorem qExtMulKLinear_tmul (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulKLinear hq n k l
      (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
      if h : Disjoint S.val T.val then
        ((-q) ^ (invCount S.val T.val)) •
          QExtMod.basisVec
            ⟨S.val ∪ T.val, by rw [card_union_of_disjoint h, S.property, T.property]⟩
      else 0 := by
  simp only [qExtMulKLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    BialgebraModule.tensorEquiv_tmul, TensorProduct.map_tmul,
    QExtMod.toFinsuppEquiv_basisVec, qExtMulLinear_tmul_basis]
  split_ifs <;> rfl

private theorem qExtMulKLinear_smul_ckmE (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (i : Fin (n - 1))
    (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulKLinear hq n k l
      (ckmE q i • BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
      ckmE q i • qExtMulKLinear hq n k l
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_add (comul_ckmE q i), map_add, qExtMulKLinear_tmul]
  simp only [one_smul, QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec]
  set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  by_cases hST : Disjoint S.val T.val
  · simp only [hST, ↓reduceDIte, smul_comm, QExtMod.ckmE_smul_basisVec]
    by_cases haS : a ∈ S.val <;> by_cases hbS : b ∈ S.val <;>
      by_cases haT : a ∈ T.val <;> by_cases hbT : b ∈ T.val
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · simp [haS, hbS, haT, hbT, a, b]
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · have hnd : ¬ Disjoint (swapElem S.val a b) T.val := fun hd ↦
        Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
      simp [haS, hbS, haT, hbT, a, b, hnd, BialgebraModule.tmul_smul, map_smul,
        qExtMulKLinear_tmul]
    · have hd' : Disjoint (swapElem S.val a b) T.val := by
        rw [Finset.disjoint_left]; intro x hx hxT
        rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxS⟩
        · exact hbT hxT
        · exact Finset.disjoint_left.mp hST hxS hxT
      have hinv : invCount (swapElem S.val a b) T.val = invCount S.val T.val := by
        have := invCount_swapElem_adj_left i (T := T.val) haS hbS
        dsimp only [a, b] at haT ⊢; simp only [haT, ↓reduceIte] at this; omega
      have hkw : qExtKWeight q i T.val = 1 := by simp [qExtKWeight, a, b, haT, hbT]
      have hu : swapElem S.val a b ∪ T.val = swapElem (S.val ∪ T.val) a b := by
        ext x; simp only [mem_union, swapElem_mem_iff]
        by_cases hxa : x = a
        · subst hxa; simp [haT, hab]
        · tauto
      simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceDIte, a, b,
        hkw, one_smul, qExtMulKLinear_tmul, hd', BialgebraModule.tmul_zero, map_zero, add_zero,
        mem_union, or_false, hinv]
      congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · have hnd : ¬ Disjoint S.val (swapElem T.val a b) := fun hd ↦
        Finset.disjoint_left.mp hd hbS (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [haS, hbS, haT, hbT, a, b, hnd, qExtMulKLinear_tmul]
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · simp [haS, hbS, haT, hbT, a, b]
    · simp [haS, hbS, haT, hbT, a, b]
    · have hd' : Disjoint S.val (swapElem T.val a b) := by
        rw [Finset.disjoint_left]; intro x hxS hx
        rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
        · exact hbS hxS
        · exact Finset.disjoint_left.mp hST hxS hxT
      have hinv : invCount S.val (swapElem T.val a b) = invCount S.val T.val := by
        have := invCount_swapElem_adj_right i (S := S.val) haT hbT
        dsimp only [a, b] at hbS ⊢; simp only [hbS, ↓reduceIte] at this; omega
      have hu : S.val ∪ swapElem T.val a b = swapElem (S.val ∪ T.val) a b := by
        ext x; simp only [mem_union, swapElem_mem_iff]
        by_cases hxa : x = a
        · subst hxa; simp [haS, hab]
        · tauto
      simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceDIte, a, b,
        qExtMulKLinear_tmul, hd', BialgebraModule.zero_tmul, map_zero, zero_add, mem_union,
        false_or, hinv]
      congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
    · simp [haS, hbS, haT, hbT, a, b]
    · simp [haS, hbS, haT, hbT, a, b]
  · simp only [hST, ↓reduceDIte, smul_zero]
    by_cases hcase : (a ∈ S.val ∧ b ∉ S.val) ∧ (a ∈ T.val ∧ b ∉ T.val)
    · have hiff := swapElem_disjoint_iff (a := a) hcase.left.right hcase.right.right
      by_cases hd1 : Disjoint (swapElem S.val a b) T.val
      · have hd2 : Disjoint S.val (swapElem T.val a b) := hiff.mp hd1
        have hkw : qExtKWeight q i T.val = q⁻¹ := by
          simp [qExtKWeight, a, b, hcase.right.left, hcase.right.right]
        have hinv : invCount (swapElem S.val a b) T.val =
            invCount S.val (swapElem T.val a b) + 1 := by
          have h1 := invCount_swapElem_adj_left i (T := T.val) hcase.left.left hcase.left.right
          have h2 := invCount_swapElem_adj_right i (S := S.val)
            hcase.right.left hcase.right.right
          simp only [a, b, ite_eq_left hcase.right.left,
            ite_eq_right hcase.left.right] at h1 h2 ⊢
          omega
        have hu := swapElem_union_swapElem (b := b) hcase.left.left hcase.right.left
        simp only [hcase.left, hcase.right, not_false_eq_true, and_self, ↓reduceDIte, a, b, hkw,
          BialgebraModule.tmul_smul, map_smul, qExtMulKLinear_tmul, hd1, hd2, smul_smul, hinv,
          pow_succ']
        rw [show (⟨swapElem S.val a b ∪ T.val, _⟩ : SubsetCard n (k + l)) =
            ⟨S.val ∪ swapElem T.val a b,
              by rw [← hu, card_union_of_disjoint hd1,
                card_swapElem hcase.left.left hcase.left.right, S.property, T.property]⟩ from
            Subtype.ext hu, ← add_smul]
        have hz : q⁻¹ * (-q * (-q) ^ invCount S.val (swapElem T.val a b)) +
            (-q) ^ invCount S.val (swapElem T.val a b) = 0 := by field_simp [hq0]; ring
        rw [hz, zero_smul]
      · simp [hcase.left, hcase.right, a, b, BialgebraModule.tmul_smul, map_smul,
          qExtMulKLinear_tmul, hd1, mt hiff.mpr hd1]
    · split_ifs with hs ht1 ht2
      · exact absurd ⟨hs, ht1⟩ hcase
      · simp [BialgebraModule.tmul_smul, map_smul, qExtMulKLinear_tmul,
          swapElem_not_disjoint_of_not_both hST hs hcase]
      · have hnd : ¬ Disjoint S.val (swapElem T.val a b) := by
          intro hd
          exact swapElem_not_disjoint_of_not_both (fun h ↦ hST h.symm) ht2
            (fun ⟨h1, h2⟩ ↦ hcase ⟨h2, h1⟩) hd.symm
        simp [qExtMulKLinear_tmul, hnd]
      · simp

private theorem qExtMulKLinear_smul_ckmF (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (i : Fin (n - 1))
    (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulKLinear hq n k l
      (ckmF q i • BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
      ckmF q i • qExtMulKLinear hq n k l
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_add (comul_ckmF q i), map_add, qExtMulKLinear_tmul]
  simp only [one_smul, QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec]
  set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  by_cases hST : Disjoint S.val T.val
  · simp only [hST, ↓reduceDIte, smul_comm, QExtMod.ckmF_smul_basisVec]
    by_cases haS : a ∈ S.val <;> by_cases hbS : b ∈ S.val <;>
      by_cases haT : a ∈ T.val <;> by_cases hbT : b ∈ T.val
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · simp [haS, hbS, haT, hbT, a, b]
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · exact absurd haT (Finset.disjoint_left.mp hST haS)
    · have hnd : ¬ Disjoint (swapElem S.val a b) T.val := fun hd ↦
        Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
      simp [haS, hbS, haT, hbT, a, b, hnd, qExtMulKLinear_tmul]
    · have hd' : Disjoint (swapElem S.val a b) T.val := by
        rw [Finset.disjoint_left]; intro x hx hxT
        rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxS⟩
        · exact hbT hxT
        · exact Finset.disjoint_left.mp hST hxS hxT
      have hinv : invCount (swapElem S.val a b) T.val = invCount S.val T.val := by
        have := invCount_swapElem_adj_F_left i (T := T.val) haS hbS
        dsimp only [a, b] at hbT ⊢; simp only [hbT, ↓reduceIte] at this; omega
      have hu : swapElem S.val a b ∪ T.val = swapElem (S.val ∪ T.val) a b := by
        ext x; simp only [mem_union, swapElem_mem_iff]
        by_cases hxa : x = a
        · subst hxa; simp [haT, hab]
        · tauto
      simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceDIte, a, b,
        qExtMulKLinear_tmul, hd', BialgebraModule.tmul_zero, map_zero, add_zero, mem_union,
        or_false, hinv]
      congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · have hnd : ¬ Disjoint S.val (swapElem T.val a b) := fun hd ↦
        Finset.disjoint_left.mp hd hbS (swapElem_mem_iff.mpr (Or.inl rfl))
      simp [haS, hbS, haT, hbT, a, b, hnd, ← BialgebraModule.smul_tmul', map_smul,
        qExtMulKLinear_tmul]
    · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
    · simp [haS, hbS, haT, hbT, a, b]
    · simp [haS, hbS, haT, hbT, a, b]
    · have hd' : Disjoint S.val (swapElem T.val a b) := by
        rw [Finset.disjoint_left]; intro x hxS hx
        rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
        · exact hbS hxS
        · exact Finset.disjoint_left.mp hST hxS hxT
      have hinv : invCount S.val (swapElem T.val a b) = invCount S.val T.val := by
        have := invCount_swapElem_adj_F_right i (S := S.val) haT hbT
        dsimp only [a, b] at haS ⊢; simp only [haS, ↓reduceIte] at this; omega
      have hkw : qExtKWeight q⁻¹ i S.val = 1 := by simp [qExtKWeight, a, b, haS, hbS]
      have hu : S.val ∪ swapElem T.val a b = swapElem (S.val ∪ T.val) a b := by
        ext x; simp only [mem_union, swapElem_mem_iff]
        by_cases hxa : x = a
        · subst hxa; simp [haS, hab]
        · tauto
      simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and, ↓reduceDIte, a, b,
        hkw, one_smul, qExtMulKLinear_tmul, hd', BialgebraModule.zero_tmul, map_zero, zero_add,
        mem_union, false_or, hinv]
      congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
    · simp [haS, hbS, haT, hbT, a, b]
    · simp [haS, hbS, haT, hbT, a, b]
  · simp only [hST, ↓reduceDIte, smul_zero]
    by_cases hcase : (a ∈ S.val ∧ b ∉ S.val) ∧ (a ∈ T.val ∧ b ∉ T.val)
    · have hiff := swapElem_disjoint_iff (a := a) hcase.left.right hcase.right.right
      by_cases hd1 : Disjoint (swapElem S.val a b) T.val
      · have hd2 : Disjoint S.val (swapElem T.val a b) := hiff.mp hd1
        have hkw : qExtKWeight q⁻¹ i S.val = q⁻¹ := by
          simp [qExtKWeight, a, b, hcase.left.left, hcase.left.right]
        have hinv : invCount S.val (swapElem T.val a b) =
            invCount (swapElem S.val a b) T.val + 1 := by
          have h1 := invCount_swapElem_adj_F_left i (T := T.val)
            hcase.left.left hcase.left.right
          have h2 := invCount_swapElem_adj_F_right i (S := S.val)
            hcase.right.left hcase.right.right
          simp only [a, b, ite_eq_right hcase.right.right,
            ite_eq_left hcase.left.left] at h1 h2 ⊢
          omega
        have hu := swapElem_union_swapElem (b := b) hcase.left.left hcase.right.left
        simp only [hcase.left, hcase.right, not_false_eq_true, and_self, ↓reduceDIte, a, b, hkw,
          ← BialgebraModule.smul_tmul', map_smul, qExtMulKLinear_tmul, hd1, hd2, smul_smul, hinv,
          pow_succ']
        rw [show (⟨swapElem S.val a b ∪ T.val, _⟩ : SubsetCard n (k + l)) =
            ⟨S.val ∪ swapElem T.val a b,
              by rw [← hu, card_union_of_disjoint hd1,
                card_swapElem hcase.left.left hcase.left.right, S.property, T.property]⟩ from
            Subtype.ext hu, ← add_smul]
        have hz : (-q) ^ invCount (swapElem S.val a b) T.val +
            q⁻¹ * (-q * (-q) ^ invCount (swapElem S.val a b) T.val) = 0 := by
          field_simp [hq0]; ring
        rw [hz, zero_smul]
      · simp [hcase.left, hcase.right, a, b, ← BialgebraModule.smul_tmul', map_smul,
          qExtMulKLinear_tmul, hd1, mt hiff.mpr hd1]
    · split_ifs with hs ht1 ht2
      · exact absurd ⟨hs, ht1⟩ hcase
      · simp [qExtMulKLinear_tmul, swapElem_not_disjoint_of_not_both hST hs hcase]
      · have hnd : ¬ Disjoint S.val (swapElem T.val a b) := by
          intro hd
          exact swapElem_not_disjoint_of_not_both (fun h ↦ hST h.symm) ht2
            (fun ⟨h1, h2⟩ ↦ hcase ⟨h2, h1⟩) hd.symm
        simp [← BialgebraModule.smul_tmul', map_smul, qExtMulKLinear_tmul, hnd]
      · simp

private theorem qExtMulKLinear_smul_ckmK (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (i : Fin (n - 1))
    (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulKLinear hq n k l
      (ckmK q i • BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
      ckmK q i • qExtMulKLinear hq n k l
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_single (comul_ckmK q i),
    QExtMod.ckmK_smul_basisVec, QExtMod.ckmK_smul_basisVec,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, map_smul, map_smul,
    qExtMulKLinear_tmul]
  split_ifs with hST
  · rw [smul_comm (ckmK q i), QExtMod.ckmK_smul_basisVec, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp only; rw [qExtKWeight_union hq0 i hST]; ring
  · simp

private theorem qExtMulKLinear_smul_ckmKInv (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (i : Fin (n - 1))
    (S : SubsetCard n k) (T : SubsetCard n l) :
    qExtMulKLinear hq n k l
      (ckmKInv q i •
        BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
      ckmKInv q i • qExtMulKLinear hq n k l
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [smul_tmul_of_comul_single (comul_ckmKInv q i),
    QExtMod.ckmKInv_smul_basisVec, QExtMod.ckmKInv_smul_basisVec,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, map_smul, map_smul,
    qExtMulKLinear_tmul]
  split_ifs with hST
  · rw [smul_comm (ckmKInv q i), QExtMod.ckmKInv_smul_basisVec, smul_smul, smul_smul, smul_smul]
    congr 1; dsimp only; rw [qExtKWeight_union (inv_ne_zero hq0) i hST]; ring
  · simp

/-- Multiplication morphism $M_{k,l} : \bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l
\mathbb{C}_q^n \to \bigwedge_q^{k+l} \mathbb{C}_q^n$ in `FiniteHopfModuleCat K (UqSl K q n)`. -/
def qExtMul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    fundObj hq n k ⊗ fundObj hq n l ⟶ fundObj hq n (k + l) :=
  let φ := qExtMulKLinear hq n k l
  let hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v :=
    uqSl_linear_of_generators φ
      (fun i ↦ uqSl_eq_on_qExtMod_tensor φ (ckmE q i) (qExtMulKLinear_smul_ckmE hq i))
      (fun i ↦ uqSl_eq_on_qExtMod_tensor φ (ckmF q i) (qExtMulKLinear_smul_ckmF hq i))
      (fun i ↦ uqSl_eq_on_qExtMod_tensor φ (ckmK q i) (qExtMulKLinear_smul_ckmK hq i))
      (fun i ↦ uqSl_eq_on_qExtMod_tensor φ (ckmKInv q i) (qExtMulKLinear_smul_ckmKInv hq i))
  let fH : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) →ₗ[UqSl K q n]
      QExtMod hq n (k + l) := { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjEquiv hq n (k + l)).symm.toLinearMap ∘ₗ fH ∘ₗ
      (fundObjTensorEquiv hq n k l).toLinearMap))

theorem qExtMul_tmul_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (S : SubsetCard n k) (T : SubsetCard n l) :
    fundObjEquiv hq n (k + l) ((qExtMul hq n k l).hom.hom
      ((fundObjTensorEquiv hq n k l).symm
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)))) =
      if h : Disjoint S.val T.val then
        ((-q) ^ (invCount S.val T.val)) •
          QExtMod.basisVec ⟨S.val ∪ T.val, by rw [card_union_of_disjoint h, S.property, T.property]⟩
      else 0 := by
  -- Unfold `qExtMul` on `fundObjTensorEquiv.symm` to expose cancelling `LinearEquiv` pairs.
  change fundObjEquiv hq n (k + l) ((fundObjEquiv hq n (k + l)).symm
    ((QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ qExtMulLinear q n k l ∘ₗ
      TensorProduct.map QExtMod.toFinsuppEquiv.toLinearMap QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
      (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).toLinearMap)
        ((fundObjTensorEquiv hq n k l) ((fundObjTensorEquiv hq n k l).symm _)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, BialgebraModule.tensorEquiv_tmul,
    TensorProduct.map_tmul, QExtMod.toFinsuppEquiv_basisVec, qExtMulLinear_tmul_basis]
  split_ifs <;> rfl

end GeneratingMapsMul

end Papers.arxiv_1210_6437

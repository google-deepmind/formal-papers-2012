/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExterior

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generating Morphisms $M_{k,l}$, $M'_{k,l}$, $D_k$ and $\mathcal{R}ep(\mathrm{SL}_n)$

Formalizes **Lemma 3.1 (`lem:slnmaps`)** (showing that $M_{k,l}$, $M'_{k,l}$, and $D_k$ are
morphisms of $U_q(\mathfrak{sl}_n)$-modules, and $D_k$ is an isomorphism) and the pivotal
subcategory $\mathcal{R}ep(\mathrm{SL}_n)$ from Cautis–Kamnitzer–Morrison
(`arXiv:1210.6437v4`, §3.1).
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

section GeneratingMapsEquiv

variable {K : Type*} [Field K] {q : K}

/-! ### 1. Shared inversion and extensionality helpers -/

/-- Adjacent swap `i+1 ↦ i` on the left changes `ℓ(S, T)` by `1` if `i+1 ∈ T`, else `0`. -/
private theorem invCount_swapElem_adj_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.1, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.1 + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set a : Fin n := ⟨i.1 + 1, by omega⟩
  set b : Fin n := ⟨i.1, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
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
            have h1 : b.1 < x.1 := hbx
            have h2 : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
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
        have h1 : b.1 < x.1 := hbx
        have h2 : x.1 ≠ a.1 := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxT, hax⟩; exact ⟨hxT, lt_trans hba hax⟩
  rw [hsing]; push_cast; ring

/-- Adjacent swap `i+1 ↦ i` on the right changes `ℓ(S, T)` by `-1` if `i ∈ S`, else `0`. -/
private theorem invCount_swapElem_adj_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.1, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.1, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set a : Fin n := ⟨i.1 + 1, by omega⟩
  set b : Fin n := ⟨i.1, by omega⟩
  have hba : b < a := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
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
            have h1 : x.1 < a.1 := hxa
            have h2 : x.1 ≠ b.1 := fun h ↦ hxb (Fin.ext h)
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
        have h1 : x.1 < a.1 := hxa
        have h2 : x.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
        dsimp [a, b] at h1 h2 ⊢; omega
      · rintro ⟨hxS, hxb⟩; exact ⟨hxS, lt_trans hxb hba⟩
  rw [hsing]; push_cast; ring

private theorem invCount_swapElem_adj_F_left {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.1, by omega⟩ : Fin n) ∈ S) (hb : (⟨i.1 + 1, by omega⟩ : Fin n) ∉ S) :
    (invCount (swapElem S ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) T : ℤ) - (invCount S T : ℤ) =
      -(if (⟨i.1 + 1, by omega⟩ : Fin n) ∈ T then 1 else 0) := by
  set S' := swapElem S ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  have ha' : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ S' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.1, by omega⟩ : Fin n) ∉ S' := by
    rw [swapElem_mem_iff]; push Not
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun h ↦ absurd rfl h⟩
  have h := invCount_swapElem_adj_left i (T := T) ha' hb'
  rw [swapElem_swapElem ha hb] at h; linarith

private theorem invCount_swapElem_adj_F_right {n : ℕ} (i : Fin (n - 1))
    {S T : Finset (Fin n)}
    (ha : (⟨i.1, by omega⟩ : Fin n) ∈ T) (hb : (⟨i.1 + 1, by omega⟩ : Fin n) ∉ T) :
    (invCount S (swapElem T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) : ℤ) - (invCount S T : ℤ) =
      (if (⟨i.1, by omega⟩ : Fin n) ∈ S then 1 else 0) := by
  set T' := swapElem T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  have ha' : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
  have hb' : (⟨i.1, by omega⟩ : Fin n) ∉ T' := by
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

/-- Helper: action on `BialgebraModule.tmul` for a 2-term coproduct. -/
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

/-- Helper: action on `BialgebraModule.tmul` for a 1-term coproduct. -/
private theorem smul_tmul_of_comul_single {n : ℕ} {M N : Type*}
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
      change (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd (α' + β'))) x =
        (BialgebraModule.dualEquiv K (UqSl K q n) _ (fwd α' + fwd β')) x
      dsimp only [fwd]
      simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply,
        LinearMap.comp_apply])
    map_smul' := fun a α ↦ (BialgebraModule.dualEquiv K (UqSl K q n) _).injective (by
      ext x
      let α' : BialgebraModule.Dual K (UqSl K q n) (fundObj hq n k) := α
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

private theorem uqSl_eq_on_qExtMod {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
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

private theorem swapElem_disjoint_iff {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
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

/-- Multiplication morphism $M_{k,l} : \bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l
\mathbb{C}_q^n \to \bigwedge_q^{k+l} \mathbb{C}_q^n$ in `FiniteHopfModuleCat K (UqSl K q n)`. -/
def qExtMul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    fundObj hq n k ⊗ fundObj hq n l ⟶ fundObj hq n (k + l) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let φ : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) →ₗ[K]
      QExtMod hq n (k + l) :=
    QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ
      qExtMulLinear q n k l ∘ₗ
      TensorProduct.map QExtMod.toFinsuppEquiv.toLinearMap QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
      (BialgebraModule.tensorEquiv K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l)).toLinearMap
  have hφ_tmul : ∀ (S : SubsetCard n k) (T : SubsetCard n l),
      φ (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)) =
        if h : Disjoint S.1 T.1 then
          ((-q) ^ (invCount S.1 T.1)) •
            QExtMod.basisVec ⟨S.1 ∪ T.1, by rw [card_union_of_disjoint h, S.2, T.2]⟩
        else 0 := by
    intro S T
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, BialgebraModule.tensorEquiv_tmul,
      TensorProduct.map_tmul, QExtMod.toFinsuppEquiv_basisVec, qExtMulLinear_tmul_basis]
    split_ifs <;> rfl
  have hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v := by
    apply uqSl_linear_of_generators φ
    · intro i; refine uqSl_eq_on_qExtMod_tensor φ (ckmE q i) fun S T ↦ ?_
      rw [smul_tmul_of_comul_add (comul_ckmE q i), map_add, hφ_tmul]
      simp only [one_smul, QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec]
      set a : Fin n := ⟨i.1 + 1, by omega⟩; set b : Fin n := ⟨i.1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hST : Disjoint S.1 T.1
      · simp only [hST, ↓reduceDIte, smul_comm, QExtMod.ckmE_smul_basisVec]
        by_cases haS : a ∈ S.1 <;> by_cases hbS : b ∈ S.1 <;>
          by_cases haT : a ∈ T.1 <;> by_cases hbT : b ∈ T.1
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · simp [haS, hbS, haT, hbT, a, b]
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · have hnd : ¬ Disjoint (swapElem S.1 a b) T.1 := fun hd ↦
            Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
          simp [haS, hbS, haT, hbT, a, b, hnd, BialgebraModule.tmul_smul, map_smul, hφ_tmul]
        · have hd' : Disjoint (swapElem S.1 a b) T.1 := by
            rw [Finset.disjoint_left]; intro x hx hxT
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxS⟩
            · exact hbT hxT
            · exact Finset.disjoint_left.mp hST hxS hxT
          have hinv : invCount (swapElem S.1 a b) T.1 = invCount S.1 T.1 := by
            have := invCount_swapElem_adj_left i (T := T.1) haS hbS
            dsimp only [a, b] at haT ⊢; simp [haT] at this; omega
          have hkw : qExtKWeight q i T.1 = 1 := by simp [qExtKWeight, a, b, haT, hbT]
          have hu : swapElem S.1 a b ∪ T.1 = swapElem (S.1 ∪ T.1) a b := by
            ext x; simp only [mem_union, swapElem_mem_iff]
            by_cases hxa : x = a
            · subst hxa; simp [haT, hab]
            · tauto
          simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and,
            ↓reduceDIte, a, b, hkw, one_smul, hφ_tmul, hd', BialgebraModule.tmul_zero, map_zero,
            add_zero, mem_union, or_false, hinv]
          congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := fun hd ↦
            Finset.disjoint_left.mp hd hbS (swapElem_mem_iff.mpr (Or.inl rfl))
          simp [haS, hbS, haT, hbT, a, b, hnd, hφ_tmul]
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · simp [haS, hbS, haT, hbT, a, b]
        · simp [haS, hbS, haT, hbT, a, b]
        · have hd' : Disjoint S.1 (swapElem T.1 a b) := by
            rw [Finset.disjoint_left]; intro x hxS hx
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
            · exact hbS hxS
            · exact Finset.disjoint_left.mp hST hxS hxT
          have hinv : invCount S.1 (swapElem T.1 a b) = invCount S.1 T.1 := by
            have := invCount_swapElem_adj_right i (S := S.1) haT hbT
            dsimp only [a, b] at hbS ⊢; simp [hbS] at this; omega
          have hu : S.1 ∪ swapElem T.1 a b = swapElem (S.1 ∪ T.1) a b := by
            ext x; simp only [mem_union, swapElem_mem_iff]
            by_cases hxa : x = a
            · subst hxa; simp [haS, hab]
            · tauto
          simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and,
            ↓reduceDIte, a, b, hφ_tmul, hd', BialgebraModule.zero_tmul, map_zero, zero_add,
            mem_union, false_or, hinv]
          congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
        · simp [haS, hbS, haT, hbT, a, b]
        · simp [haS, hbS, haT, hbT, a, b]
      · simp only [hST, ↓reduceDIte, smul_zero]
        by_cases hcase : (a ∈ S.1 ∧ b ∉ S.1) ∧ (a ∈ T.1 ∧ b ∉ T.1)
        · have hiff := swapElem_disjoint_iff (a := a) hcase.1.2 hcase.2.2
          by_cases hd1 : Disjoint (swapElem S.1 a b) T.1
          · have hd2 : Disjoint S.1 (swapElem T.1 a b) := hiff.mp hd1
            have hkw : qExtKWeight q i T.1 = q⁻¹ := by
              simp [qExtKWeight, a, b, hcase.2.1, hcase.2.2]
            have hinv : invCount (swapElem S.1 a b) T.1 = invCount S.1 (swapElem T.1 a b) + 1 := by
              have h1 := invCount_swapElem_adj_left i (T := T.1) hcase.1.1 hcase.1.2
              have h2 := invCount_swapElem_adj_right i (S := S.1) hcase.2.1 hcase.2.2
              dsimp only [a, b] at hcase ⊢; simp [hcase.1.2, hcase.2.1] at h1 h2; omega
            have hu := swapElem_union_swapElem (b := b) hcase.1.1 hcase.2.1
            simp only [hcase.1, hcase.2, not_false_eq_true, and_self, ↓reduceDIte, a, b, hkw,
              BialgebraModule.tmul_smul, map_smul, hφ_tmul, hd1, hd2, smul_smul, hinv, pow_succ']
            rw [show (⟨swapElem S.1 a b ∪ T.1, _⟩ : SubsetCard n (k + l)) =
                ⟨S.1 ∪ swapElem T.1 a b,
                  by rw [← hu, card_union_of_disjoint hd1,
                    card_swapElem hcase.1.1 hcase.1.2, S.2, T.2]⟩ from Subtype.ext hu, ← add_smul]
            have hz : q⁻¹ * (-q * (-q) ^ invCount S.1 (swapElem T.1 a b)) +
                (-q) ^ invCount S.1 (swapElem T.1 a b) = 0 := by field_simp [hq0]; ring
            rw [hz, zero_smul]
          · simp [hcase.1, hcase.2, a, b, BialgebraModule.tmul_smul, map_smul, hφ_tmul,
              hd1, mt hiff.mpr hd1]
        · split_ifs with hs ht1 ht2
          · exact absurd ⟨hs, ht1⟩ hcase
          · simp [BialgebraModule.tmul_smul, map_smul, hφ_tmul,
              swapElem_not_disjoint_of_not_both hST hs hcase]
          · have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := by
              intro hd
              exact swapElem_not_disjoint_of_not_both (fun h ↦ hST h.symm) ht2
                (fun ⟨h1, h2⟩ ↦ hcase ⟨h2, h1⟩) hd.symm
            simp [hφ_tmul, hnd]
          · simp
    · intro i; refine uqSl_eq_on_qExtMod_tensor φ (ckmF q i) fun S T ↦ ?_
      rw [smul_tmul_of_comul_add (comul_ckmF q i), map_add, hφ_tmul]
      simp only [one_smul, QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec]
      set a : Fin n := ⟨i.1, by omega⟩; set b : Fin n := ⟨i.1 + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hST : Disjoint S.1 T.1
      · simp only [hST, ↓reduceDIte, smul_comm, QExtMod.ckmF_smul_basisVec]
        by_cases haS : a ∈ S.1 <;> by_cases hbS : b ∈ S.1 <;>
          by_cases haT : a ∈ T.1 <;> by_cases hbT : b ∈ T.1
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · simp [haS, hbS, haT, hbT, a, b]
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · exact absurd haT (Finset.disjoint_left.mp hST haS)
        · have hnd : ¬ Disjoint (swapElem S.1 a b) T.1 := fun hd ↦
            Finset.disjoint_left.mp hd (swapElem_mem_iff.mpr (Or.inl rfl)) hbT
          simp [haS, hbS, haT, hbT, a, b, hnd, hφ_tmul]
        · have hd' : Disjoint (swapElem S.1 a b) T.1 := by
            rw [Finset.disjoint_left]; intro x hx hxT
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxS⟩
            · exact hbT hxT
            · exact Finset.disjoint_left.mp hST hxS hxT
          have hinv : invCount (swapElem S.1 a b) T.1 = invCount S.1 T.1 := by
            have := invCount_swapElem_adj_F_left i (T := T.1) haS hbS
            dsimp only [a, b] at hbT ⊢; simp [hbT] at this; omega
          have hu : swapElem S.1 a b ∪ T.1 = swapElem (S.1 ∪ T.1) a b := by
            ext x; simp only [mem_union, swapElem_mem_iff]
            by_cases hxa : x = a
            · subst hxa; simp [haT, hab]
            · tauto
          simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and,
            ↓reduceDIte, a, b, hφ_tmul, hd', BialgebraModule.tmul_zero, map_zero, add_zero,
            mem_union, or_false, hinv]
          congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := fun hd ↦
            Finset.disjoint_left.mp hd hbS (swapElem_mem_iff.mpr (Or.inl rfl))
          simp [haS, hbS, haT, hbT, a, b, hnd, ← BialgebraModule.smul_tmul', map_smul, hφ_tmul]
        · exact absurd hbT (Finset.disjoint_left.mp hST hbS)
        · simp [haS, hbS, haT, hbT, a, b]
        · simp [haS, hbS, haT, hbT, a, b]
        · have hd' : Disjoint S.1 (swapElem T.1 a b) := by
            rw [Finset.disjoint_left]; intro x hxS hx
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
            · exact hbS hxS
            · exact Finset.disjoint_left.mp hST hxS hxT
          have hinv : invCount S.1 (swapElem T.1 a b) = invCount S.1 T.1 := by
            have := invCount_swapElem_adj_F_right i (S := S.1) haT hbT
            dsimp only [a, b] at haS ⊢; simp [haS] at this; omega
          have hkw : qExtKWeight q⁻¹ i S.1 = 1 := by simp [qExtKWeight, a, b, haS, hbS]
          have hu : S.1 ∪ swapElem T.1 a b = swapElem (S.1 ∪ T.1) a b := by
            ext x; simp only [mem_union, swapElem_mem_iff]
            by_cases hxa : x = a
            · subst hxa; simp [haS, hab]
            · tauto
          simp only [haS, hbS, haT, hbT, not_false_eq_true, and_self, false_and,
            ↓reduceDIte, a, b, hkw, one_smul, hφ_tmul, hd', BialgebraModule.zero_tmul, map_zero,
            zero_add, mem_union, false_or, hinv]
          congr 1; exact congrArg QExtMod.basisVec (Subtype.ext hu)
        · simp [haS, hbS, haT, hbT, a, b]
        · simp [haS, hbS, haT, hbT, a, b]
      · simp only [hST, ↓reduceDIte, smul_zero]
        by_cases hcase : (a ∈ S.1 ∧ b ∉ S.1) ∧ (a ∈ T.1 ∧ b ∉ T.1)
        · have hiff := swapElem_disjoint_iff (a := a) hcase.1.2 hcase.2.2
          by_cases hd1 : Disjoint (swapElem S.1 a b) T.1
          · have hd2 : Disjoint S.1 (swapElem T.1 a b) := hiff.mp hd1
            have hkw : qExtKWeight q⁻¹ i S.1 = q⁻¹ := by
              simp [qExtKWeight, a, b, hcase.1.1, hcase.1.2]
            have hinv : invCount S.1 (swapElem T.1 a b) = invCount (swapElem S.1 a b) T.1 + 1 := by
              have h1 := invCount_swapElem_adj_F_left i (T := T.1) hcase.1.1 hcase.1.2
              have h2 := invCount_swapElem_adj_F_right i (S := S.1) hcase.2.1 hcase.2.2
              dsimp only [a, b] at hcase ⊢; simp [hcase.1.1, hcase.2.2] at h1 h2; omega
            have hu := swapElem_union_swapElem (b := b) hcase.1.1 hcase.2.1
            simp only [hcase.1, hcase.2, not_false_eq_true, and_self, ↓reduceDIte, a, b, hkw,
              ← BialgebraModule.smul_tmul', map_smul, hφ_tmul, hd1, hd2, smul_smul, hinv, pow_succ']
            rw [show (⟨swapElem S.1 a b ∪ T.1, _⟩ : SubsetCard n (k + l)) =
                ⟨S.1 ∪ swapElem T.1 a b,
                  by rw [← hu, card_union_of_disjoint hd1,
                    card_swapElem hcase.1.1 hcase.1.2, S.2, T.2]⟩ from Subtype.ext hu, ← add_smul]
            have hz : (-q) ^ invCount (swapElem S.1 a b) T.1 +
                q⁻¹ * (-q * (-q) ^ invCount (swapElem S.1 a b) T.1) = 0 := by field_simp [hq0]; ring
            rw [hz, zero_smul]
          · simp [hcase.1, hcase.2, a, b, ← BialgebraModule.smul_tmul', map_smul, hφ_tmul,
              hd1, mt hiff.mpr hd1]
        · split_ifs with hs ht1 ht2
          · exact absurd ⟨hs, ht1⟩ hcase
          · simp [hφ_tmul, swapElem_not_disjoint_of_not_both hST hs hcase]
          · have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := by
              intro hd
              exact swapElem_not_disjoint_of_not_both (fun h ↦ hST h.symm) ht2
                (fun ⟨h1, h2⟩ ↦ hcase ⟨h2, h1⟩) hd.symm
            simp [← BialgebraModule.smul_tmul', map_smul, hφ_tmul, hnd]
          · simp
    · intro i; refine uqSl_eq_on_qExtMod_tensor φ (ckmK q i) fun S T ↦ ?_
      rw [smul_tmul_of_comul_single (comul_ckmK q i),
        QExtMod.ckmK_smul_basisVec, QExtMod.ckmK_smul_basisVec,
        ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, map_smul, map_smul, hφ_tmul]
      split_ifs with hST
      · rw [smul_comm (ckmK q i), QExtMod.ckmK_smul_basisVec, smul_smul, smul_smul, smul_smul]
        congr 1; dsimp only; rw [qExtKWeight_union hq0 i hST]; ring
      · simp
    · intro i; refine uqSl_eq_on_qExtMod_tensor φ (ckmKInv q i) fun S T ↦ ?_
      rw [smul_tmul_of_comul_single (comul_ckmKInv q i),
        QExtMod.ckmKInv_smul_basisVec, QExtMod.ckmKInv_smul_basisVec,
        ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, map_smul, map_smul, hφ_tmul]
      split_ifs with hST
      · rw [smul_comm (ckmKInv q i), QExtMod.ckmKInv_smul_basisVec, smul_smul, smul_smul, smul_smul]
        congr 1; dsimp only; rw [qExtKWeight_union (inv_ne_zero hq0) i hST]; ring
      · simp
  let fH : BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) →ₗ[UqSl K q n]
      QExtMod hq n (k + l) := { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  exact ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjEquiv hq n (k + l)).symm.toLinearMap ∘ₗ fH ∘ₗ
      (fundObjTensorEquiv hq n k l).toLinearMap))

theorem qExtMul_tmul_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (S : SubsetCard n k) (T : SubsetCard n l) :
    fundObjEquiv hq n (k + l) ((qExtMul hq n k l).hom.hom
      ((fundObjTensorEquiv hq n k l).symm
        (BialgebraModule.tmul K (UqSl K q n) (QExtMod.basisVec S) (QExtMod.basisVec T)))) =
      if h : Disjoint S.1 T.1 then
        ((-q) ^ (invCount S.1 T.1)) •
          QExtMod.basisVec ⟨S.1 ∪ T.1, by rw [card_union_of_disjoint h, S.2, T.2]⟩
      else 0 := by
  change fundObjEquiv hq n (k + l) ((fundObjEquiv hq n (k + l)).symm
    ((QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ qExtMulLinear q n k l ∘ₗ
      TensorProduct.map QExtMod.toFinsuppEquiv.toLinearMap QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
      (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).toLinearMap)
        ((fundObjTensorEquiv hq n k l) ((fundObjTensorEquiv hq n k l).symm _)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, BialgebraModule.tensorEquiv_tmul,
    TensorProduct.map_tmul, QExtMod.toFinsuppEquiv_basisVec, qExtMulLinear_tmul_basis]
  split_ifs <;> rfl

/-! ### 3. Lemma 3.1 (`lem:slnmaps`), part 1: Comultiplication morphism $M'_{k,l}$ -/

/-- Helper bijection between `k`-subsets of `swapElem S a b` containing `b` and `k`-subsets of `S`
containing `a` (when `a ∈ S, b ∉ S`). -/
private theorem sum_powersetCard_swap_mem {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∉ S)
    (f : {T' // T' ∈ powersetCard k (swapElem S a b)} → α)
    (g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T' : {T' // T' ∈ powersetCard k (swapElem S a b)}) (_hbT' : b ∈ T'.1)
      (hmem : swapElem T'.1 b a ∈ powersetCard k S),
      f T' = g ⟨swapElem T'.1 b a, hmem⟩) :
    ∑ T' ∈ (powersetCard k (swapElem S a b)).attach.filter (fun T' ↦ b ∈ T'.1), f T' =
      ∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∈ T.1), g T := by
  have ha_not : ∀ {T' : Finset (Fin n)}, T' ⊆ swapElem S a b → a ∉ T' := fun hsub ha ↦ by
    rcases swapElem_mem_iff.mp (hsub ha) with heq | ⟨hne, _⟩
    · exact hab heq
    · exact hne rfl
  refine sum_bij'
    (fun T' hT' ↦ ⟨swapElem T'.1 b a, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.2
      rw [mem_powersetCard]; refine ⟨?_, (card_swapElem hT'.2 (ha_not h.1)).trans h.2⟩
      intro x hx; rcases swapElem_mem_iff.mp hx with rfl | ⟨hxb, hxT'⟩
      · exact haS
      · rcases swapElem_mem_iff.mp (h.1 hxT') with rfl | ⟨_, hxS⟩
        · exact absurd rfl hxb
        · exact hxS⟩)
    (fun T hT ↦ ⟨swapElem T.1 a b, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.2
      have hbT : b ∉ T.1 := fun hb ↦ hbS (h.1 hb)
      rw [mem_powersetCard]; refine ⟨?_, (card_swapElem hT.2 hbT).trans h.2⟩
      intro x hx; rcases swapElem_mem_iff.mp hx with rfl | ⟨hxa, hxT⟩
      · exact swapElem_mem_iff.mpr (Or.inl rfl)
      · exact swapElem_mem_iff.mpr (Or.inr ⟨hxa, h.1 hxT⟩)⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl)⟩)
    (fun T _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl)⟩)
    (fun T' hT' ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT').2
      (ha_not (mem_powersetCard.mp T'.2).1)))
    (fun T hT ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT).2
      (fun hb ↦ hbS ((mem_powersetCard.mp T.2).1 hb))))
    (fun T' hT' ↦ hfg T' (mem_filter.mp hT').2 _)

/-- Helper bijection between `k`-subsets of `swapElem S a b` not containing `b` and `k`-subsets of
`S` not containing `a` (when `a ∈ S, b ∉ S`). -/
private theorem sum_powersetCard_swap_notMem {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (hbS : b ∉ S)
    (f : {T' // T' ∈ powersetCard k (swapElem S a b)} → α)
    (g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T' : {T' // T' ∈ powersetCard k (swapElem S a b)}) (_hbT' : b ∉ T'.1)
      (hmem : T'.1 ∈ powersetCard k S), f T' = g ⟨T'.1, hmem⟩) :
    ∑ T' ∈ (powersetCard k (swapElem S a b)).attach.filter (fun T' ↦ b ∉ T'.1), f T' =
      ∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∉ T.1), g T := by
  refine sum_bij'
    (fun T' hT' ↦ ⟨T'.1, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.2
      rw [mem_powersetCard]; refine ⟨fun x hx ↦ ?_, h.2⟩
      rcases swapElem_mem_iff.mp (h.1 hx) with rfl | ⟨_, hxS⟩
      · exact absurd hx hT'.2
      · exact hxS⟩)
    (fun T hT ↦ ⟨T.1, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.2
      rw [mem_powersetCard]
      exact ⟨fun x hx ↦ swapElem_mem_iff.mpr (Or.inr ⟨fun heq ↦ hT.2 (heq ▸ hx), h.1 hx⟩), h.2⟩⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, fun ha ↦ by
      rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.2).1 ha) with heq | ⟨hne, _⟩
      · exact hab heq
      · exact hne rfl⟩)
    (fun T _ ↦ mem_filter.mpr ⟨mem_attach _ _, fun hb ↦ hbS ((mem_powersetCard.mp T.2).1 hb)⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun T' hT' ↦ hfg T' (mem_filter.mp hT').2 _)

/-- Helper bijection pairing `a ∈ T, b ∉ T` with `b ∈ T', a ∉ T'` inside `powersetCard k S`
when both `a, b ∈ S`. -/
private theorem sum_powersetCard_cancel {α : Type*} [AddCommGroup α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S)
    (f g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T : {T // T ∈ powersetCard k S}) (_haT : a ∈ T.1) (_hbT : b ∉ T.1)
      (hmem : swapElem T.1 a b ∈ powersetCard k S),
      f T + g ⟨swapElem T.1 a b, hmem⟩ = 0) :
    (∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∈ T.1 ∧ b ∉ T.1), f T) +
      (∑ T' ∈ (powersetCard k S).attach.filter (fun T' ↦ b ∈ T'.1 ∧ a ∉ T'.1), g T') = 0 := by
  rw [add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
  refine sum_bij'
    (fun T hT ↦ ⟨swapElem T.1 a b, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.2
      rw [mem_powersetCard]; refine ⟨fun x hx ↦ ?_, (card_swapElem hT.2.1 hT.2.2).trans h.2⟩
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
      · exact hbS
      · exact h.1 hxT⟩)
    (fun T' hT' ↦ ⟨swapElem T'.1 b a, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.2
      rw [mem_powersetCard]; refine ⟨fun x hx ↦ ?_, (card_swapElem hT'.2.1 hT'.2.2).trans h.2⟩
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT'⟩
      · exact haS
      · exact h.1 hxT'⟩)
    (fun T _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl), by
      rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl), by
      rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩⟩)
    (fun T hT ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT).2.1 (mem_filter.mp hT).2.2))
    (fun T' hT' ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT').2.1 (mem_filter.mp hT').2.2))
    (fun T hT ↦ eq_neg_of_add_eq_zero_left (hfg T (mem_filter.mp hT).2.1 (mem_filter.mp hT).2.2 _))

/-- **Lemma 3.1 (`lem:slnmaps`)**, part 1: the comultiplication map
$M'_{k,l} : \bigwedge_q^{k+l} \mathbb{C}_q^n \to \bigwedge_q^k \mathbb{C}_q^n \otimes
\bigwedge_q^l \mathbb{C}_q^n$ is a morphism of $U_q(\mathfrak{sl}_n)$-modules. -/
def qExtComul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    fundObj hq n (k + l) ⟶ fundObj hq n k ⊗ fundObj hq n l := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  let φ : QExtMod hq n (k + l) →ₗ[K]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) :=
    (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).symm.toLinearMap ∘ₗ
      TensorProduct.map QExtMod.toFinsuppEquiv.symm.toLinearMap
        QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ
      qExtComulLinear q n k l ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap
  have hφ_basis : ∀ (S : SubsetCard n (k + l)),
      φ (QExtMod.basisVec S) =
        ((-1 : K) ^ (k * l)) •
          ∑ T ∈ (powersetCard k S.1).attach,
            ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
              BialgebraModule.tmul K (UqSl K q n)
                (QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
                (QExtMod.basisVec ⟨S.1 \ T.1, by
                  have h := mem_powersetCard.mp T.2
                  rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩) := by
    intro S
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, QExtMod.toFinsuppEquiv_basisVec,
      qExtComulLinear_basis, map_smul, map_sum, TensorProduct.map_tmul]
    congr 1; refine sum_congr rfl fun T _ ↦ ?_
    rw [BialgebraModule.tensorEquiv_symm_tmul]; rfl
  have hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v := by
    apply uqSl_linear_of_generators φ
    · -- E_i equivariance for M'_{k,l}
      intro i; refine uqSl_eq_on_qExtMod φ (ckmE q i) fun S ↦ ?_
      set a : Fin n := ⟨i.1 + 1, by omega⟩; set b : Fin n := ⟨i.1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      rw [QExtMod.ckmE_smul_basisVec, hφ_basis, smul_comm, smul_sum]
      have hterm : ∀ T ∈ (powersetCard k S.1).attach,
          ckmE q i • (((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (QExtMod.basisVec (hq := hq) ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩)) =
          ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            (BialgebraModule.tmul K (UqSl K q n)
              (ckmE q i • QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (ckmK q i • QExtMod.basisVec ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩) +
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (ckmE q i • QExtMod.basisVec ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩)) := fun T _ ↦ by
        rw [smul_comm, smul_tmul_of_comul_add (comul_ckmE q i), one_smul]
      rw [sum_congr rfl hterm]
      simp_rw [smul_add, sum_add_distrib]
      by_cases hS : a ∈ S.1 ∧ b ∉ S.1
      · rw [dite_eq_left (by simpa [a, b] using hS), hφ_basis]
        congr 1
        set S' : SubsetCard n (k + l) := ⟨swapElem S.1 a b, (card_swapElem hS.1 hS.2).trans S.2⟩
        rw [← sum_filter_add_sum_filter_not (powersetCard k S'.1).attach (fun T' ↦ b ∈ T'.1)]
        congr 1
        · rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∈ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have haT : a ∉ T.1 := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                simp [QExtMod.ckmE_smul_basisVec, a, haT]).symm]
          refine sum_powersetCard_swap_mem hab hS.1 hS.2 _ _ fun T' hbT' hmem ↦ ?_
          have hsub := (mem_powersetCard.mp T'.2).1
          have haT' : a ∉ T'.1 := fun ha ↦ by
            rcases swapElem_mem_iff.mp (hsub ha) with heq | ⟨hne, _⟩
            · exact hab heq
            · exact hne rfl
          set T := swapElem T'.1 b a
          have haT : a ∈ T := swapElem_mem_iff.mpr (Or.inl rfl)
          have hbT : b ∉ T := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩
          have hT_back : swapElem T a b = T'.1 := swapElem_swapElem hbT' haT'
          have hdiff : S'.1 \ T'.1 = S.1 \ T := by
            ext x; simp only [S', T, mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab, hS.1]
            · subst hxb; simp [hbT', hS.2]
            · simp [hxa, hxb]
          have hnb : b ∉ S.1 \ T := fun h ↦ hS.2 (mem_sdiff.mp h).1
          have hna : a ∉ S.1 \ T := fun h ↦ (mem_sdiff.mp h).2 haT
          have hkw : qExtKWeight q i (S.1 \ T) = 1 := by simp [qExtKWeight, a, b, hna, hnb]
          dsimp only [T] at hkw
          have hinv : invCount (S'.1 \ T'.1) T'.1 = invCount (S.1 \ T) T := by
            rw [hdiff, ← hT_back]
            have h1 := invCount_swapElem_adj_right i (S := S.1 \ T) haT hbT
            dsimp only [a, b] at hnb h1 ⊢; simp only [hnb, ↓reduceIte] at h1; omega
          simp only [QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec, hkw, one_smul, hinv]
          rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩)]
          congr 1
          rw [show (⟨T'.1, (mem_powersetCard.mp T'.2).2⟩ : SubsetCard n k) =
                ⟨swapElem T ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩,
                  (card_swapElem haT hbT).trans
                    (by rw [card_swapElem hbT' haT']; exact (mem_powersetCard.mp T'.2).2)⟩
              from Subtype.ext hT_back.symm,
            show (⟨S'.1 \ T'.1, by
                have h := mem_powersetCard.mp T'.2
                rw [card_sdiff_of_subset h.1, S'.2, h.2, Nat.add_sub_cancel_left]⟩ :
                  SubsetCard n l) =
              ⟨S.1 \ T, by
                have h := mem_powersetCard.mp hmem
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩
              from Subtype.ext hdiff]
        · rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have haT : a ∈ T.1 := by by_contra h; exact hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                have hna : a ∉ S.1 \ T.1 := fun h ↦ (mem_sdiff.mp h).2 haT
                simp [QExtMod.ckmE_smul_basisVec, a, hna]).symm]
          refine sum_powersetCard_swap_notMem hab hS.2 _ _ fun T' hbT' hmem ↦ ?_
          have haT' : a ∉ T'.1 := fun ha ↦ by
            rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.2).1 ha) with heq | ⟨hne, _⟩
            · exact hab heq
            · exact hne rfl
          have haD : a ∈ S.1 \ T'.1 := mem_sdiff.mpr ⟨hS.1, haT'⟩
          have hbD : b ∉ S.1 \ T'.1 := fun h ↦ hS.2 (mem_sdiff.mp h).1
          have hdiff : S'.1 \ T'.1 = swapElem (S.1 \ T'.1) a b := by
            ext x; simp only [S', mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab]
            · subst hxb; simp [hbT']
            · simp [hxa, hxb]
          have hinv : invCount (S'.1 \ T'.1) T'.1 = invCount (S.1 \ T'.1) T'.1 := by
            rw [hdiff]; have h1 := invCount_swapElem_adj_left i (T := T'.1) haD hbD
            dsimp only [a, b] at haT' h1 ⊢; simp only [haT', ↓reduceIte] at h1; omega
          simp only [QExtMod.ckmE_smul_basisVec, hinv]
          rw [dite_eq_left ⟨by dsimp [a] at haD; exact haD, by dsimp [b] at hbD; exact hbD⟩]
          congr 1
          exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
            (congrArg QExtMod.basisVec (Subtype.ext hdiff))
      · rw [dite_eq_right (by simpa [a, b] using hS), map_zero, ← smul_zero ((-1 : K) ^ (k * l))]
        congr 1
        by_cases haS : a ∈ S.1
        · have hbS : b ∈ S.1 := by by_contra h; exact hS ⟨haS, h⟩
          rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∈ T.1 ∧ b ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have hc : ¬ (a ∈ T.1 ∧ b ∉ T.1) := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                rw [QExtMod.ckmE_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
                  BialgebraModule.zero_tmul, smul_zero]).symm,
            show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ b ∈ T.1 ∧ a ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have hc : ¬ (a ∈ S.1 \ T.1 ∧ b ∉ S.1 \ T.1) := by
                  rintro ⟨haD, hbD⟩; rw [mem_sdiff] at haD hbD
                  have hbT : b ∈ T.1 := by by_contra h; exact hbD ⟨hbS, h⟩
                  exact hn (mem_filter.mpr ⟨mem_attach _ T, hbT, haD.2⟩)
                rw [QExtMod.ckmE_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
                  BialgebraModule.tmul_zero, smul_zero]).symm]
          symm; refine sum_powersetCard_cancel hab haS hbS _ _ fun T haT hbT _ ↦ ?_
          set T' := swapElem T.1 a b
          have haT' : a ∉ T' := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          have hbT' : b ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
          have haD : a ∉ S.1 \ T.1 := fun h ↦ (mem_sdiff.mp h).2 haT
          have hbD : b ∈ S.1 \ T.1 := mem_sdiff.mpr ⟨hbS, hbT⟩
          have haD' : a ∈ S.1 \ T' := mem_sdiff.mpr ⟨haS, haT'⟩
          have hbD' : b ∉ S.1 \ T' := fun h ↦ (mem_sdiff.mp h).2 hbT'
          have hkw : qExtKWeight q i (S.1 \ T.1) = q := by simp [qExtKWeight, a, b, haD, hbD]
          have hD_eq : swapElem (S.1 \ T') a b = S.1 \ T.1 := by
            ext x; simp only [T', mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab, haT]
            · subst hxb; simp [hbS, hbT]
            · simp [hxa, hxb]
          have hinv : (invCount (S.1 \ T.1) T.1 : ℤ) = (invCount (S.1 \ T') T' : ℤ) + 1 := by
            have h1 := invCount_swapElem_adj_left i (T := T') haD' hbD'
            have h2 := invCount_swapElem_adj_right i (S := S.1 \ T.1) haT hbT
            dsimp only [T', a, b] at hD_eq haT' hbD h1 h2 ⊢
            rw [hD_eq] at h1; simp only [haT', hbD, ↓reduceIte] at h1 h2; omega
          simp only [QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec, hkw,
            BialgebraModule.tmul_smul, smul_smul]
          rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩),
            dite_eq_left ⟨by dsimp [T', a, b] at haD'; exact haD',
              by dsimp [T', a, b] at hbD'; exact hbD'⟩]
          have hD_sub : (⟨swapElem (S.1 \ swapElem T.1 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
                ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩, by
              have hcard := card_swapElem haD' hbD'
              have h := mem_powersetCard.mp T.2
              have hT' : T' ⊆ S.1 := fun x hx ↦ by
                rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
                · exact hbS
                · exact h.1 hxT
              dsimp only [T', a, b] at hcard hT'
              rw [hcard, card_sdiff_of_subset hT', S.2, card_swapElem haT hbT, h.2,
                Nat.add_sub_cancel_left]⟩ : SubsetCard n l) =
            ⟨S.1 \ T.1, by
              have h := mem_powersetCard.mp T.2
              rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩ :=
            Subtype.ext hD_eq
          rw [hD_sub, ← add_smul, hinv, neg_add, zpow_add₀ hnq, zpow_neg_one]
          have hz : (-q) ^ (-(invCount (S.1 \ T') T' : ℤ)) * (-q)⁻¹ * q +
              (-q) ^ (-(invCount (S.1 \ T') T' : ℤ)) = 0 := by field_simp [hq0]; ring
          rw [hz, zero_smul]
        · rw [sum_eq_zero fun T _ ↦ by
              have haT : a ∉ T.1 := fun h ↦ haS ((mem_powersetCard.mp T.2).1 h)
              simp [QExtMod.ckmE_smul_basisVec, a, haT],
            sum_eq_zero fun T _ ↦ by
              have haD : a ∉ S.1 \ T.1 := fun h ↦ haS (mem_sdiff.mp h).1
              simp [QExtMod.ckmE_smul_basisVec, a, haD], add_zero]
    · -- F_i equivariance for M'_{k,l}
      intro i; refine uqSl_eq_on_qExtMod φ (ckmF q i) fun S ↦ ?_
      set a : Fin n := ⟨i.1, by omega⟩; set b : Fin n := ⟨i.1 + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      rw [QExtMod.ckmF_smul_basisVec, hφ_basis, smul_comm, smul_sum]
      have hterm : ∀ T ∈ (powersetCard k S.1).attach,
          ckmF q i • (((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec (hq := hq) ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (QExtMod.basisVec (hq := hq) ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩)) =
          ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            (BialgebraModule.tmul K (UqSl K q n)
              (ckmF q i • QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (QExtMod.basisVec ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩) +
            BialgebraModule.tmul K (UqSl K q n)
              (ckmKInv q i • QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (ckmF q i • QExtMod.basisVec ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩)) := fun T _ ↦ by
        rw [smul_comm, smul_tmul_of_comul_add (comul_ckmF q i), one_smul]
      rw [sum_congr rfl hterm]
      simp_rw [smul_add, sum_add_distrib]
      by_cases hS : a ∈ S.1 ∧ b ∉ S.1
      · rw [dite_eq_left (by simpa [a, b] using hS), hφ_basis]
        congr 1
        set S' : SubsetCard n (k + l) := ⟨swapElem S.1 a b, (card_swapElem hS.1 hS.2).trans S.2⟩
        rw [← sum_filter_add_sum_filter_not (powersetCard k S'.1).attach (fun T' ↦ b ∈ T'.1)]
        congr 1
        · rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∈ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have haT : a ∉ T.1 := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                simp [QExtMod.ckmF_smul_basisVec, a, haT]).symm]
          refine sum_powersetCard_swap_mem hab hS.1 hS.2 _ _ fun T' hbT' hmem ↦ ?_
          have haT' : a ∉ T'.1 := fun ha ↦ by
            rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.2).1 ha) with heq | ⟨hne, _⟩
            · exact hab heq
            · exact hne rfl
          set T := swapElem T'.1 b a
          have haT : a ∈ T := swapElem_mem_iff.mpr (Or.inl rfl)
          have hbT : b ∉ T := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩
          have hT_back : swapElem T a b = T'.1 := swapElem_swapElem hbT' haT'
          have hdiff : S'.1 \ T'.1 = S.1 \ T := by
            ext x; simp only [S', T, mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab, hS.1]
            · subst hxb; simp [hbT', hS.2]
            · simp [hxa, hxb]
          have hna : a ∉ S.1 \ T := fun h ↦ (mem_sdiff.mp h).2 haT
          have hinv : invCount (S'.1 \ T'.1) T'.1 = invCount (S.1 \ T) T := by
            rw [hdiff, ← hT_back]
            have h1 := invCount_swapElem_adj_F_right i (S := S.1 \ T) haT hbT
            dsimp only [a, b] at hna h1 ⊢; simp only [hna, ↓reduceIte] at h1; omega
          simp only [QExtMod.ckmF_smul_basisVec, hinv]
          rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩)]
          congr 1
          rw [show (⟨T'.1, (mem_powersetCard.mp T'.2).2⟩ : SubsetCard n k) =
                ⟨swapElem T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩,
                  (card_swapElem haT hbT).trans
                    (by rw [card_swapElem hbT' haT']; exact (mem_powersetCard.mp T'.2).2)⟩
              from Subtype.ext hT_back.symm,
            show (⟨S'.1 \ T'.1, by
                have h := mem_powersetCard.mp T'.2
                rw [card_sdiff_of_subset h.1, S'.2, h.2, Nat.add_sub_cancel_left]⟩ :
                  SubsetCard n l) =
              ⟨S.1 \ T, by
                have h := mem_powersetCard.mp hmem
                rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩
              from Subtype.ext hdiff]
        · rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have haT : a ∈ T.1 := by by_contra h; exact hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                have hna : a ∉ S.1 \ T.1 := fun h ↦ (mem_sdiff.mp h).2 haT
                simp [QExtMod.ckmF_smul_basisVec, a, hna]).symm]
          refine sum_powersetCard_swap_notMem hab hS.2 _ _ fun T' hbT' hmem ↦ ?_
          have haT' : a ∉ T'.1 := fun ha ↦ by
            rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.2).1 ha) with heq | ⟨hne, _⟩
            · exact hab heq
            · exact hne rfl
          have haD : a ∈ S.1 \ T'.1 := mem_sdiff.mpr ⟨hS.1, haT'⟩
          have hbD : b ∉ S.1 \ T'.1 := fun h ↦ hS.2 (mem_sdiff.mp h).1
          have hdiff : S'.1 \ T'.1 = swapElem (S.1 \ T'.1) a b := by
            ext x; simp only [S', mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab]
            · subst hxb; simp [hbT']
            · simp [hxa, hxb]
          have hkw : qExtKWeight q⁻¹ i T'.1 = 1 := by simp [qExtKWeight, a, b, haT', hbT']
          have hinv : invCount (S'.1 \ T'.1) T'.1 = invCount (S.1 \ T'.1) T'.1 := by
            rw [hdiff]; have h1 := invCount_swapElem_adj_F_left i (T := T'.1) haD hbD
            dsimp only [a, b] at hbT' h1 ⊢; simp only [hbT', ↓reduceIte] at h1; omega
          simp only [QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec, hkw, one_smul, hinv]
          rw [dite_eq_left ⟨by dsimp [a] at haD; exact haD, by dsimp [b] at hbD; exact hbD⟩]
          congr 1
          exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
            (congrArg QExtMod.basisVec (Subtype.ext hdiff))
      · rw [dite_eq_right (by simpa [a, b] using hS), map_zero, ← smul_zero ((-1 : K) ^ (k * l))]
        congr 1
        by_cases haS : a ∈ S.1
        · have hbS : b ∈ S.1 := by by_contra h; exact hS ⟨haS, h⟩
          rw [show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ a ∈ T.1 ∧ b ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have hc : ¬ (a ∈ T.1 ∧ b ∉ T.1) := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
                rw [QExtMod.ckmF_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
                  BialgebraModule.zero_tmul, smul_zero]).symm,
            show ∑ T ∈ (powersetCard k S.1).attach, _ =
              ∑ T ∈ (powersetCard k S.1).attach.filter (fun T ↦ b ∈ T.1 ∧ a ∉ T.1), _ from
              (sum_subset (filter_subset _ _) fun T _ hn ↦ by
                have hc : ¬ (a ∈ S.1 \ T.1 ∧ b ∉ S.1 \ T.1) := by
                  rintro ⟨haD, hbD⟩; rw [mem_sdiff] at haD hbD
                  have hbT : b ∈ T.1 := by by_contra h; exact hbD ⟨hbS, h⟩
                  exact hn (mem_filter.mpr ⟨mem_attach _ T, hbT, haD.2⟩)
                rw [QExtMod.ckmF_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
                  BialgebraModule.tmul_zero, smul_zero]).symm]
          symm; refine sum_powersetCard_cancel hab haS hbS _ _ fun T haT hbT _ ↦ ?_
          set T' := swapElem T.1 a b
          have haT' : a ∉ T' := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          have hbT' : b ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
          have haD' : a ∈ S.1 \ T' := mem_sdiff.mpr ⟨haS, haT'⟩
          have hbD' : b ∉ S.1 \ T' := fun h ↦ (mem_sdiff.mp h).2 hbT'
          have hkw : qExtKWeight q⁻¹ i T' = q := by simp [qExtKWeight, a, b, haT', hbT', inv_inv]
          dsimp only [T'] at hkw
          have hD_eq : swapElem (S.1 \ T') a b = S.1 \ T.1 := by
            ext x; simp only [T', mem_sdiff, swapElem_mem_iff]
            by_cases hxa : x = a <;> by_cases hxb : x = b
            · exact absurd (hxa.symm.trans hxb) hab
            · subst hxa; simp [hab, haT]
            · subst hxb; simp [hbS, hbT]
            · simp [hxa, hxb]
          have hinv : (invCount (S.1 \ T') T' : ℤ) = (invCount (S.1 \ T.1) T.1 : ℤ) + 1 := by
            have h1 := invCount_swapElem_adj_F_left i (T := T') haD' hbD'
            have h2 := invCount_swapElem_adj_F_right i (S := S.1 \ T.1) haT hbT
            have haD : a ∉ S.1 \ T.1 := fun h ↦ (mem_sdiff.mp h).2 haT
            dsimp only [T', a, b] at hD_eq hbT' haD h1 h2 ⊢
            rw [hD_eq] at h1; simp only [hbT', haD, ↓reduceIte] at h1 h2; omega
          simp only [QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec, hkw,
            ← BialgebraModule.smul_tmul', smul_smul]
          rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩),
            dite_eq_left ⟨by dsimp [T', a, b] at haD'; exact haD',
              by dsimp [T', a, b] at hbD'; exact hbD'⟩]
          have hD_sub : (⟨swapElem (S.1 \ swapElem T.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)
                ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩, by
              have hcard := card_swapElem haD' hbD'
              have h := mem_powersetCard.mp T.2
              have hT' : T' ⊆ S.1 := fun x hx ↦ by
                rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
                · exact hbS
                · exact h.1 hxT
              dsimp only [T', a, b] at hcard hT'
              rw [hcard, card_sdiff_of_subset hT', S.2, card_swapElem haT hbT, h.2,
                Nat.add_sub_cancel_left]⟩ : SubsetCard n l) =
            ⟨S.1 \ T.1, by
              have h := mem_powersetCard.mp T.2
              rw [card_sdiff_of_subset h.1, S.2, h.2, Nat.add_sub_cancel_left]⟩ :=
            Subtype.ext hD_eq
          rw [hD_sub, ← add_smul, hinv, neg_add, zpow_add₀ hnq, zpow_neg_one]
          have hz : (-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ)) +
              (-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ)) * (-q)⁻¹ * q = 0 := by
            field_simp [hq0]; ring
          rw [hz, zero_smul]
        · rw [sum_eq_zero fun T _ ↦ by
              have haT : a ∉ T.1 := fun h ↦ haS ((mem_powersetCard.mp T.2).1 h)
              simp [QExtMod.ckmF_smul_basisVec, a, haT],
            sum_eq_zero fun T _ ↦ by
              have haD : a ∉ S.1 \ T.1 := fun h ↦ haS (mem_sdiff.mp h).1
              simp [QExtMod.ckmF_smul_basisVec, a, haD], add_zero]
    · -- K_i equivariance for M'_{k,l}
      intro i; refine uqSl_eq_on_qExtMod φ (ckmK q i) fun S ↦ ?_
      rw [QExtMod.ckmK_smul_basisVec, map_smul, hφ_basis, smul_comm (qExtKWeight q i S.1),
        smul_comm (ckmK q i)]
      congr 1; rw [smul_sum, smul_sum]; refine sum_congr rfl fun T _ ↦ ?_
      rw [smul_comm (ckmK q i), smul_tmul_of_comul_single (comul_ckmK q i),
        QExtMod.ckmK_smul_basisVec, QExtMod.ckmK_smul_basisVec,
        ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hkw := qExtKWeight_union hq0 i (disjoint_sdiff_self_right : Disjoint T.1 (S.1 \ T.1))
      rw [union_sdiff_of_subset (mem_powersetCard.mp T.2).1] at hkw
      dsimp only; rw [← hkw]; ring
    · -- K_i⁻¹ equivariance for M'_{k,l}
      intro i; refine uqSl_eq_on_qExtMod φ (ckmKInv q i) fun S ↦ ?_
      rw [QExtMod.ckmKInv_smul_basisVec, map_smul, hφ_basis, smul_comm (qExtKWeight q⁻¹ i S.1),
        smul_comm (ckmKInv q i)]
      congr 1; rw [smul_sum, smul_sum]; refine sum_congr rfl fun T _ ↦ ?_
      rw [smul_comm (ckmKInv q i), smul_tmul_of_comul_single (comul_ckmKInv q i),
        QExtMod.ckmKInv_smul_basisVec, QExtMod.ckmKInv_smul_basisVec,
        ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hkw := qExtKWeight_union (inv_ne_zero hq0) i
        (disjoint_sdiff_self_right : Disjoint T.1 (S.1 \ T.1))
      rw [union_sdiff_of_subset (mem_powersetCard.mp T.2).1] at hkw
      dsimp only; rw [← hkw]; ring
  let fH : QExtMod hq n (k + l) →ₗ[UqSl K q n]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  exact ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjTensorEquiv hq n k l).symm.toLinearMap ∘ₗ fH ∘ₗ
      (fundObjEquiv hq n (k + l)).toLinearMap))

theorem qExtComul_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (S : SubsetCard n (k + l)) :
    fundObjTensorEquiv hq n k l
      ((qExtComul hq n k l).hom.hom ((fundObjEquiv hq n (k + l)).symm (QExtMod.basisVec S))) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.1).attach,
          ((-q) ^ (-(invCount (S.1 \ T.1) T.1 : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec ⟨T.1, (mem_powersetCard.mp T.2).2⟩)
              (QExtMod.basisVec ⟨S.1 \ T.1, by
                have h := mem_powersetCard.mp T.2
                rw [card_sdiff_of_subset h.1, S.2, h.2]; omega⟩) := by
  unfold qExtComul
  simp only [ObjectProperty.homMk, HopfModuleCat.ofHom, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, QExtMod.toFinsuppEquiv_basisVec,
    qExtComulLinear_basis, map_smul, map_sum, TensorProduct.map_tmul]
  congr 1; refine sum_congr rfl fun T _ ↦ ?_
  rw [BialgebraModule.tensorEquiv_symm_tmul]; rfl

/-! ### 4. Lemma 3.1 (`lem:slnmaps`), part 2: Duality isomorphism $D_k$ -/

private theorem subsetCard_disjoint_iff_compl {n k : ℕ} (_hkn : k ≤ n)
    (S : SubsetCard n k) (T : SubsetCard n (n - k)) :
    Disjoint S.1 T.1 ↔ T.1 = univ \ S.1 := by
  constructor
  · intro hd
    apply Finset.eq_of_subset_of_card_le
    · intro x hxT; exact mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ Finset.disjoint_left.mp hd hxS hxT⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.2, T.2]
  · intro h; rw [h]; exact disjoint_sdiff_self_right

/-- **Lemma 3.1 (`lem:slnmaps`)**, part 2: the duality map
$D_k : \bigwedge_q^k \mathbb{C}_q^n \to (\bigwedge_q^{n-k} \mathbb{C}_q^n)^*$ given by
$D_k(x_S)(x_T) = (-q)^{\ell(S, T)}$ if $S \cap T = \emptyset$ and $0$ otherwise is a morphism
of $U_q(\mathfrak{sl}_n)$-modules. -/
def qExtDual (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    fundObj hq n k ⟶ FiniteHopfModuleCat.dual (fundObj hq n (n - k)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let pairing : QExtMod hq n k →ₗ[K] Module.Dual K (QExtMod hq n (n - k)) :=
    (Finsupp.lsum K fun S : SubsetCard n k ↦
      LinearMap.smulRight (LinearMap.id (R := K)) <|
        (Finsupp.lsum K fun T : SubsetCard n (n - k) ↦
          if Disjoint S.1 T.1 then ((-q) ^ invCount S.1 T.1) • LinearMap.id (R := K) else 0) ∘ₗ
          QExtMod.toFinsuppEquiv.toLinearMap) ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap
  let φ : QExtMod hq n k →ₗ[K] BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))).symm.toLinearMap ∘ₗ pairing
  have hφ_apply : ∀ (S : SubsetCard n k) (T : SubsetCard n (n - k)),
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k)) (φ (QExtMod.basisVec S))
          (QExtMod.basisVec T) =
        if Disjoint S.1 T.1 then (-q) ^ invCount S.1 T.1 else 0 := by
    intro S T
    simp only [φ, pairing, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      QExtMod.toFinsuppEquiv_basisVec]
    rw [show qExtBasis K S = Finsupp.single S (1 : K) from QExtMod.basisVec_eq_single (hq := hq) S,
      Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      LinearMap.comp_apply, LinearEquiv.coe_coe, QExtMod.toFinsuppEquiv_basisVec,
      show qExtBasis K T = Finsupp.single T (1 : K) from QExtMod.basisVec_eq_single (hq := hq) T,
      Finsupp.lsum_single]
    split_ifs <;> simp
  have hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v := by
    apply uqSl_linear_of_generators φ
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmE q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmE_smul_basisVec, BialgebraModule.dualEquiv_smul_apply, antipode_ckmE,
        neg_smul, map_neg, mul_smul, QExtMod.ckmKInv_smul_basisVec, smul_comm (ckmE q i),
        QExtMod.ckmE_smul_basisVec, map_smul]
      set a : Fin n := ⟨i.1 + 1, by omega⟩; set b : Fin n := ⟨i.1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hS : a ∈ S.1 ∧ b ∉ S.1 <;> by_cases hT : a ∈ T.1 ∧ b ∉ T.1
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_left hT, hφ_apply, hφ_apply]
        have hkw : qExtKWeight q⁻¹ i T.1 = q := by simp [qExtKWeight, hT.1, hT.2, inv_inv]
        rw [hkw]
        have hiff := swapElem_disjoint_iff (a := a) hS.2 hT.2
        by_cases hd : Disjoint (swapElem S.1 a b) T.1
        · have hd' : Disjoint S.1 (swapElem T.1 a b) := hiff.mp hd
          simp only [hd, hd', ↓reduceIte, a, b]
          have hinv : invCount (swapElem S.1 a b) T.1 = invCount S.1 (swapElem T.1 a b) + 1 := by
            have h1 := invCount_swapElem_adj_left i (T := T.1) hS.1 hS.2
            have h2 := invCount_swapElem_adj_right i (S := S.1) hT.1 hT.2
            dsimp only [a, b] at h1 h2 ⊢; simp only [hS.2, hT.1, ↓reduceIte] at h1 h2; omega
          dsimp only [a, b] at hinv; rw [hinv, pow_succ']; ring
        · simp [hd, mt hiff.mpr hd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_right hT, hφ_apply, map_zero, smul_zero, neg_zero]
        have hnd : ¬ Disjoint (swapElem S.1 a b) T.1 := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn
            ⟨swapElem S.1 a b, (card_swapElem hS.1 hS.2).trans S.2⟩ T).mp hd
          refine hT ⟨?_, ?_⟩
          · rw [hc, mem_sdiff]; refine ⟨mem_univ _, ?_⟩
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          · rw [hc, mem_sdiff]; intro h; exact h.2 (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_right hS, dite_eq_left hT, map_zero, map_zero,
          LinearMap.zero_apply, hφ_apply]
        have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S
            ⟨swapElem T.1 a b, (card_swapElem hT.1 hT.2).trans T.2⟩).mp hd
          dsimp only at hc
          refine hS ⟨by by_contra hna
                        have ha' : a ∈ swapElem T.1 a b := by
                          rw [hc, mem_sdiff]; exact ⟨mem_univ _, hna⟩
                        rcases swapElem_mem_iff.mp ha' with heq | ⟨hne, _⟩
                        · exact hab heq
                        · exact hne rfl,
                     fun hbS ↦ by
                       have hb' : b ∈ swapElem T.1 a b := swapElem_mem_iff.mpr (Or.inl rfl)
                       rw [hc, mem_sdiff] at hb'; exact hb'.2 hbS⟩
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢; simp [hS, hT]
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmF q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmF_smul_basisVec, BialgebraModule.dualEquiv_smul_apply, antipode_ckmF,
        neg_smul, map_neg, mul_smul, QExtMod.ckmF_smul_basisVec]
      set a : Fin n := ⟨i.1, by omega⟩; set b : Fin n := ⟨i.1 + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hS : a ∈ S.1 ∧ b ∉ S.1 <;> by_cases hT : a ∈ T.1 ∧ b ∉ T.1
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_left hT, QExtMod.ckmK_smul_basisVec,
          map_smul, hφ_apply, hφ_apply]
        have hkw : qExtKWeight q i (swapElem T.1 a b) = q⁻¹ := by
          have hbT' : b ∈ swapElem T.1 a b := swapElem_mem_iff.mpr (Or.inl rfl)
          have haT' : a ∉ swapElem T.1 a b := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          simp [qExtKWeight, a, b, haT', hbT']
        rw [hkw]
        have hiff := swapElem_disjoint_iff (a := a) hS.2 hT.2
        by_cases hd : Disjoint (swapElem S.1 a b) T.1
        · have hd' : Disjoint S.1 (swapElem T.1 a b) := hiff.mp hd
          simp only [hd, hd', ↓reduceIte, a, b]
          have hinv : invCount S.1 (swapElem T.1 a b) = invCount (swapElem S.1 a b) T.1 + 1 := by
            have h1 := invCount_swapElem_adj_F_left i (T := T.1) hS.1 hS.2
            have h2 := invCount_swapElem_adj_F_right i (S := S.1) hT.1 hT.2
            dsimp only [a, b] at h1 h2 ⊢; simp only [hS.1, hT.2, ↓reduceIte] at h1 h2; omega
          dsimp only [a, b] at hinv; rw [hinv, pow_succ']; simp only [smul_eq_mul]; field_simp [hq0]
        · simp [hd, mt hiff.mpr hd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_right hT, smul_zero, map_zero, neg_zero, hφ_apply]
        have hnd : ¬ Disjoint (swapElem S.1 a b) T.1 := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn
            ⟨swapElem S.1 a b, (card_swapElem hS.1 hS.2).trans S.2⟩ T).mp hd
          refine hT ⟨?_, ?_⟩
          · rw [hc, mem_sdiff]; refine ⟨mem_univ _, ?_⟩
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          · rw [hc, mem_sdiff]; intro h; exact h.2 (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_right hS, dite_eq_left hT, map_zero, map_zero, LinearMap.zero_apply,
          QExtMod.ckmK_smul_basisVec, map_smul, hφ_apply]
        have hnd : ¬ Disjoint S.1 (swapElem T.1 a b) := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S
            ⟨swapElem T.1 a b, (card_swapElem hT.1 hT.2).trans T.2⟩).mp hd
          dsimp only at hc
          refine hS ⟨by by_contra hna
                        have ha' : a ∈ swapElem T.1 a b := by
                          rw [hc, mem_sdiff]; exact ⟨mem_univ _, hna⟩
                        rcases swapElem_mem_iff.mp ha' with heq | ⟨hne, _⟩
                        · exact hab heq
                        · exact hne rfl,
                     fun hbS ↦ by
                       have hb' : b ∈ swapElem T.1 a b := swapElem_mem_iff.mpr (Or.inl rfl)
                       rw [hc, mem_sdiff] at hb'; exact hb'.2 hbS⟩
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢; simp [hS, hT]
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmK q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmK_smul_basisVec, map_smul, map_smul, LinearMap.smul_apply,
        BialgebraModule.dualEquiv_smul_apply, antipode_ckmK, QExtMod.ckmKInv_smul_basisVec,
        map_smul, hφ_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hd
      · congr 1
        rw [(subsetCard_disjoint_iff_compl hkn S T).mp hd]; unfold qExtKWeight
        set a : Fin n := ⟨i.1, by omega⟩; set b : Fin n := ⟨i.1 + 1, by omega⟩
        by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1 <;> simp [ha, hb, inv_inv]
      · simp
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmKInv q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmKInv_smul_basisVec, map_smul, map_smul, LinearMap.smul_apply,
        BialgebraModule.dualEquiv_smul_apply, antipode_ckmKInv, QExtMod.ckmK_smul_basisVec,
        map_smul, hφ_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hd
      · congr 1
        rw [(subsetCard_disjoint_iff_compl hkn S T).mp hd]; unfold qExtKWeight
        set a : Fin n := ⟨i.1, by omega⟩; set b : Fin n := ⟨i.1 + 1, by omega⟩
        by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1 <;> simp [ha, hb, inv_inv]
      · simp
  let fH : QExtMod hq n k →ₗ[UqSl K q n]
      BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  exact ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjDualEquiv hq n (n - k)).symm.toLinearMap ∘ₗ fH ∘ₗ (fundObjEquiv hq n k).toLinearMap))

theorem qExtDual_basis (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (S : SubsetCard n k) (T : SubsetCard n (n - k)) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))
        (fundObjDualEquiv hq n (n - k)
          ((qExtDual hq n k hkn).hom.hom ((fundObjEquiv hq n k).symm (QExtMod.basisVec S))))
        (QExtMod.basisVec T) =
      if Disjoint S.1 T.1 then (-q) ^ invCount S.1 T.1 else 0 := by
  change BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))
    (fundObjDualEquiv hq n (n - k) ((fundObjDualEquiv hq n (n - k)).symm
      (((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))).symm.toLinearMap ∘ₗ
        ((Finsupp.lsum K fun S : SubsetCard n k ↦
          LinearMap.smulRight (LinearMap.id (R := K)) <|
            (Finsupp.lsum K fun T : SubsetCard n (n - k) ↦
              if Disjoint S.1 T.1 then ((-q) ^ invCount S.1 T.1) • LinearMap.id (R := K) else 0) ∘ₗ
              QExtMod.toFinsuppEquiv.toLinearMap) ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap))
        (fundObjEquiv hq n k ((fundObjEquiv hq n k).symm (QExtMod.basisVec S))))))
      (QExtMod.basisVec T) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    QExtMod.toFinsuppEquiv_basisVec]
  rw [show qExtBasis K S = Finsupp.single S (1 : K) from QExtMod.basisVec_eq_single (hq := hq) S,
    Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, QExtMod.toFinsuppEquiv_basisVec,
    show qExtBasis K T = Finsupp.single T (1 : K) from QExtMod.basisVec_eq_single (hq := hq) T,
    Finsupp.lsum_single]
  split_ifs <;> simp

/-- Explicit inverse of $D_k$: sends $\alpha \in (\bigwedge_q^{n-k} \mathbb{C}_q^n)^*$ to
$\sum_{|S|=k} (-q)^{-\ell(S, S^c)} \alpha(x_{S^c}) x_S$, proving $D_k$ is an isomorphism. -/
def qExtDualIso (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    fundObj hq n k ≅ FiniteHopfModuleCat.dual (fundObj hq n (n - k)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  let complCard : SubsetCard n k → SubsetCard n (n - k) := fun S ↦
    ⟨univ \ S.1, by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.2]⟩
  let invFun : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) →ₗ[K] QExtMod hq n k :=
    { toFun := fun α ↦ ∑ S : SubsetCard n k,
        ((-q) ^ (-(invCount S.1 (complCard S).1 : ℤ)) *
          BialgebraModule.dualEquiv K (UqSl K q n) _ α (QExtMod.basisVec (complCard S))) •
            QExtMod.basisVec S
      map_add' := fun α β ↦ by
        simp only [map_add, LinearMap.add_apply, mul_add, add_smul, sum_add_distrib]
      map_smul' := fun c α ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum,
          smul_smul]
        refine sum_congr rfl fun S _ ↦ by congr 1; ring }
  let dHom : QExtMod hq n k →ₗ[UqSl K q n]
      BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    (fundObjDualEquiv hq n (n - k)).toLinearMap ∘ₗ (qExtDual hq n k hkn).hom.hom ∘ₗ
      (fundObjEquiv hq n k).symm.toLinearMap
  have hsc : ∀ (c : K) (v : QExtMod hq n k), dHom (c • v) = c • dHom v := fun c v ↦ by
    rw [← IsScalarTower.algebraMap_smul (UqSl K q n), map_smul, IsScalarTower.algebraMap_smul]
  have hleft : ∀ v : QExtMod hq n k, invFun (dHom v) = v :=
    qExtMod_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
      (fun c x hx ↦ by rw [hsc, map_smul, hx]) fun S ↦ by
      dsimp only [invFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_eq_single S]
      · have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
            (QExtMod.basisVec (complCard S)) =
            if Disjoint S.1 (complCard S).1 then (-q) ^ invCount S.1 (complCard S).1 else 0 :=
          qExtDual_basis hq hkn S (complCard S)
        rw [hdb]
        have hd : Disjoint S.1 (complCard S).1 := disjoint_sdiff_self_right
        simp only [hd, ↓reduceIte]
        rw [← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_smul]
      · intro T _ hTS
        have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
            (QExtMod.basisVec (complCard T)) =
            if Disjoint S.1 (complCard T).1 then (-q) ^ invCount S.1 (complCard T).1 else 0 :=
          qExtDual_basis hq hkn S (complCard T)
        rw [hdb]
        have hnd : ¬ Disjoint S.1 (complCard T).1 := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S (complCard T)).mp hd
          apply hTS; apply Subtype.ext; ext x
          have hx := Finset.ext_iff.mp hc x
          simp only [complCard, mem_sdiff, mem_univ, true_and] at hx; tauto
        simp [hnd]
      · intro h; exact absurd (mem_univ S) h
  have hright : ∀ α : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)),
      dHom (invFun α) = α := fun α ↦ by
    apply qExtMod_dual_ext; intro T
    dsimp only [invFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    let S₀ : SubsetCard n k := ⟨univ \ T.1, by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.2]; omega⟩
    have hcompS₀ : complCard S₀ = T := by
      apply Subtype.ext; ext x; simp [complCard, S₀]
    rw [sum_eq_single S₀]
    · rw [hsc, map_smul, LinearMap.smul_apply]
      have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S₀))
          (QExtMod.basisVec T) = if Disjoint S₀.1 T.1 then (-q) ^ invCount S₀.1 T.1 else 0 :=
        qExtDual_basis hq hkn S₀ T
      rw [hdb]
      have hd : Disjoint S₀.1 T.1 := disjoint_sdiff_self_left
      simp only [hd, ↓reduceIte, hcompS₀, smul_eq_mul]
      rw [mul_assoc, mul_comm _ ((-q) ^ invCount S₀.1 T.1), ← mul_assoc,
        ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_mul]
    · intro S _ hS
      rw [hsc, map_smul, LinearMap.smul_apply]
      have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
          (QExtMod.basisVec T) = if Disjoint S.1 T.1 then (-q) ^ invCount S.1 T.1 else 0 :=
        qExtDual_basis hq hkn S T
      rw [hdb]
      have hnd : ¬ Disjoint S.1 T.1 := fun hd ↦ by
        have hc := (subsetCard_disjoint_iff_compl hkn S T).mp hd
        apply hS; apply Subtype.ext; ext x
        have hx := Finset.ext_iff.mp hc x
        simp only [S₀, mem_sdiff, mem_univ, true_and] at hx ⊢; tauto
      simp [hnd]
    · intro h; exact absurd (mem_univ S₀) h
  have hinv_smul : ∀ (a : UqSl K q n) α, invFun (a • α) = a • invFun α := fun a α ↦ by
    have h1 := hleft (a • invFun α)
    rw [map_smul, hright] at h1
    exact h1
  let invH : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) →ₗ[UqSl K q n]
      QExtMod hq n k := { toFun := invFun, map_add' := invFun.map_add, map_smul' := hinv_smul }
  let invHom : FiniteHopfModuleCat.dual (fundObj hq n (n - k)) ⟶ fundObj hq n k :=
    ObjectProperty.homMk (HopfModuleCat.ofHom
      ((fundObjEquiv hq n k).symm.toLinearMap ∘ₗ invH ∘ₗ
        (fundObjDualEquiv hq n (n - k)).toLinearMap))
  exact { hom := qExtDual hq n k hkn
          inv := invHom
          hom_inv_id := FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
            apply (fundObjEquiv hq n k).injective
            change fundObjEquiv hq n k ((fundObjEquiv hq n k).symm
              (invFun (fundObjDualEquiv hq n (n - k) ((qExtDual hq n k hkn).hom.hom v)))) =
                fundObjEquiv hq n k v
            rw [LinearEquiv.apply_symm_apply]
            have h := hleft (fundObjEquiv hq n k v)
            simpa [dHom] using h
          inv_hom_id := FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun α ↦ by
            apply (fundObjDualEquiv hq n (n - k)).injective
            change fundObjDualEquiv hq n (n - k) ((qExtDual hq n k hkn).hom.hom
              ((fundObjEquiv hq n k).symm (invFun (fundObjDualEquiv hq n (n - k) α)))) =
                fundObjDualEquiv hq n (n - k) α
            exact hright (fundObjDualEquiv hq n (n - k) α) }

@[simp]
theorem qExtDualIso_hom (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    (qExtDualIso hq n k hkn).hom = qExtDual hq n k hkn := by
  rfl

end GeneratingMapsEquiv

end Papers.arxiv_1210_6437

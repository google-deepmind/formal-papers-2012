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

In the proof of Theorem 6.2.1 this is what makes the braiding compatible with the identification
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$, which is where the normalization $v^n = q$ of the
$R$-matrix enters. `BraidingLadderNat` uses it for naturality with respect to
padding by strands labelled $n$, which `BraidingRepCat` needs to compare tensor products of
different lengths.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section TopStrandBraiding

variable {K : Type u} [Field K] {q : K}

/-! ### Braiding one strand past the embedded exterior power -/

/-- The embedding $\iota_{m + 1}$ of $\bigwedge_q^{m + 1}$ into the tensor power on basis
vectors: $x_S \mapsto (-1)^m \sum_{r \in S} (-q)^{-\ell(S \setminus r, r)}
e_r \otimes \iota_m(x_{S \setminus r})$. -/
private theorem qExtToTensor_succ_fundVec {n m : ℕ}
    (S : Finset (Fin n)) :
    (qExtToTensor q n (m + 1)).hom.hom (fundVec S) =
      (-1 : K) ^ m • ∑ r ∈ S, (-q) ^ (-(invCount (S.erase r) {r} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundOneVec (q := q) r)
          ((qExtToTensor q n m).hom.hom (fundVec (S.erase r))) := by
  simp only [qExtToTensor_succ, FiniteHopfModuleCat.comp_hom_hom_apply,
    qExtSplit_one_left_fundVec (Nat.add_comm 1 m), FiniteHopfModuleCat.hom_hom_smul, map_sum,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, fundOneVec_def]

/-- The Jimbo $R$-matrix on $e_a \otimes e_b$ with $a \le b$: it swaps the factors and
multiplies by $v^{-1} q$ if $a = b$ and by $v^{-1}$ if $a < b$. -/
private theorem jimboR_tmul_of_le (hq : q ≠ 0) (v : Kˣ) {n : ℕ} {a b : Fin n}
    (hab : a ≤ b) :
    (jimboRIso hq v n).hom.hom.hom (FiniteHopfModuleCat.tmul (fundOneVec a) (fundOneVec b)) =
      ((v⁻¹ : K) * (if a = b then q else 1)) •
        FiniteHopfModuleCat.tmul (fundOneVec b) (fundOneVec a) := by
  rw [jimboRIso_hom hq, jimboR_def, FiniteHopfModuleCat.smul_hom_hom_apply, heckeR_tmul_basis,
    mul_smul]
  obtain rfl | hlt := hab.eq_or_lt
  · simp only [↓reduceIte]
  · simp only [hlt.ne, hlt, ↓reduceIte, one_smul]

/-- For $x \in S$, the weights of $a$ against $x$ and against $S \setminus x$ multiply to the
weight of $a$ against $S$. -/
private theorem ite_mul_ite_mem_erase {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S)
    (a : Fin n) (c : K) (p : Prop) [Decidable p] (hp : p ↔ a = x) :
    (if p then c else 1) * (if a ∈ S.erase x then c else 1) = if a ∈ S then c else 1 := by
  by_cases hax : a = x
  · subst hax
    simp only [hp.mpr rfl, hx, notMem_erase, ↓reduceIte, mul_one]
  · have hnp : ¬p := fun h ↦ hax (hp.mp h)
    by_cases haS : a ∈ S
    · simp only [hnp, haS, mem_erase, ne_eq, hax, not_false_eq_true, and_self, ↓reduceIte,
        one_mul]
    · simp only [hnp, haS, mem_erase, and_false, ↓reduceIte, mul_one]

/-- Braiding $e_0$ past $\iota_m(x_S)$ multiplies by $v^{-m} q$ if $0 \in S$ and by $v^{-m}$
otherwise. -/
private theorem ybBraidOne_zero_qExtToTensor (hq : q ≠ 0) (v : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      (ybBraidOne (jimboRIso hq v n) m).hom.hom.hom
        (FiniteHopfModuleCat.tmul (fundOneVec ⟨0, hn⟩)
          ((qExtToTensor q n m).hom.hom (fundVec S))) =
      ((v⁻¹ : K) ^ m * (if (⟨0, hn⟩ : Fin n) ∈ S then q else 1)) •
        FiniteHopfModuleCat.tmul
          ((qExtToTensor q n m).hom.hom (fundVec S)) (fundOneVec ⟨0, hn⟩)
  | 0, S, hS => by
    have h0 : (⟨0, hn⟩ : Fin n) ∉ S := by
      rw [card_eq_zero.mp hS]; exact notMem_empty _
    have ha : (qExtToTensor q n 0).hom.hom (fundVec S) =
        (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1 := by
      rw [qExtToTensor_zero]
      exact fundObjUnitIso_hom_apply (Or.inl rfl) hS
    simp only [ybBraidOne_zero, pow_zero, h0, ↓reduceIte, mul_one, one_smul, Iso.trans_hom,
      Iso.symm_hom, FiniteHopfModuleCat.comp_hom_hom_apply, ha,
      FiniteHopfModuleCat.rightUnitor_hom_hom_hom_tmul,
      FiniteHopfModuleCat.leftUnitor_inv_hom_hom_apply, LinearEquiv.apply_symm_apply]
  | m + 1, S, hS => by
    have hstep : ∀ r ∈ S,
        (ybBraidOne (jimboRIso hq v n) (m + 1)).hom.hom.hom
          (FiniteHopfModuleCat.tmul (fundOneVec ⟨0, hn⟩)
            (FiniteHopfModuleCat.tmul (fundOneVec r)
              ((qExtToTensor q n m).hom.hom (fundVec (S.erase r))))) =
        ((v⁻¹ : K) ^ (m + 1) * (if (⟨0, hn⟩ : Fin n) ∈ S then q else 1)) •
          FiniteHopfModuleCat.tmul
            (FiniteHopfModuleCat.tmul (fundOneVec (q := q) r)
              ((qExtToTensor q n m).hom.hom (fundVec (S.erase r))))
            (fundOneVec ⟨0, hn⟩) := by
      intro r hr
      have hcard : (S.erase r).card = m := by rw [card_erase_of_mem hr, hS, Nat.add_sub_cancel]
      simp only [ybBraidOne_succ, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom, FiniteHopfModuleCat.comp_hom_hom_apply,
        FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
        FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
        -- `≤` on `Fin n` is `≤` on the values, so `Nat.zero_le` proves it.
        jimboR_tmul_of_le hq v (show (⟨0, hn⟩ : Fin n) ≤ r from Nat.zero_le _),
        FiniteHopfModuleCat.smul_tmul, FiniteHopfModuleCat.hom_hom_smul,
        FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
        FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
        ybBraidOne_zero_qExtToTensor hq v hn m _ hcard, FiniteHopfModuleCat.tmul_smul, smul_smul]
      congr 1
      rw [← ite_mul_ite_mem_erase hr ⟨0, hn⟩ q _ Iff.rfl, pow_succ]
      ring
    rw [qExtToTensor_succ_fundVec S]
    simp only [FiniteHopfModuleCat.tmul_smul,
      FiniteHopfModuleCat.tmul_sum, FiniteHopfModuleCat.smul_tmul, FiniteHopfModuleCat.sum_tmul,
      map_sum, FiniteHopfModuleCat.hom_hom_smul, smul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    simp only [hstep r hr, smul_smul]
    congr 1
    ring

/-- Braiding $\iota_m(x_S)$ past $e_{n - 1}$ multiplies by $v^{-m} q$ if $n - 1 \in S$ and by
$v^{-m}$ otherwise. -/
private theorem ybBraid_last_qExtToTensor (hq : q ≠ 0) (v : Kˣ) {n : ℕ} (hn : 0 < n) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      (ybBraid (jimboRIso hq v n) m 1).hom.hom.hom
        (FiniteHopfModuleCat.tmul
          ((qExtToTensor q n m).hom.hom (fundVec S))
          ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))) =
      ((v⁻¹ : K) ^ m * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S then q else 1)) •
        FiniteHopfModuleCat.tmul
          ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))
          ((qExtToTensor q n m).hom.hom (fundVec S))
  | 0, S, hS => by
    have h0 : (⟨n - 1, by omega⟩ : Fin n) ∉ S := by
      rw [card_eq_zero.mp hS]; exact notMem_empty _
    have ha : (qExtToTensor q n 0).hom.hom (fundVec S) =
        (FiniteHopfModuleCat.unitEquiv K (UqSl K q n)).symm 1 := by
      rw [qExtToTensor_zero]
      exact fundObjUnitIso_hom_apply (Or.inl rfl) hS
    simp only [ybBraid_zero, pow_zero, h0, ↓reduceIte, mul_one, one_smul, Iso.trans_hom,
      Iso.symm_hom, FiniteHopfModuleCat.comp_hom_hom_apply, ha,
      FiniteHopfModuleCat.leftUnitor_hom_hom_hom_tmul,
      FiniteHopfModuleCat.rightUnitor_inv_hom_hom_apply, LinearEquiv.apply_symm_apply]
  | m + 1, S, hS => by
    have hstep : ∀ r ∈ S,
        (ybBraid (jimboRIso hq v n) (m + 1) 1).hom.hom.hom
          (FiniteHopfModuleCat.tmul
            (FiniteHopfModuleCat.tmul (fundOneVec r)
              ((qExtToTensor q n m).hom.hom (fundVec (S.erase r))))
            ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))) =
        ((v⁻¹ : K) ^ (m + 1) * (if (⟨n - 1, by omega⟩ : Fin n) ∈ S then q else 1)) •
          FiniteHopfModuleCat.tmul
            ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))
            (FiniteHopfModuleCat.tmul (fundOneVec (q := q) r)
              ((qExtToTensor q n m).hom.hom (fundVec (S.erase r)))) := by
      intro r hr
      have hcard : (S.erase r).card = m := by rw [card_erase_of_mem hr, hS, Nat.add_sub_cancel]
      have hR : (ybBraidOne (jimboRIso hq v n) 1).hom.hom.hom
          (FiniteHopfModuleCat.tmul (fundOneVec r)
            ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))) =
          ((v⁻¹ : K) * (if r = ⟨n - 1, by omega⟩ then q else 1)) •
            FiniteHopfModuleCat.tmul
              ((ρ_ (fundObj K q n 1)).inv.hom.hom (fundOneVec ⟨n - 1, by omega⟩))
              (fundOneVec r) := by
        simp only [ybBraidOne_one_hom, FiniteHopfModuleCat.comp_hom_hom_apply,
          FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
          FiniteHopfModuleCat.hom_hom_hom_inv_hom_hom_apply,
          -- `≤` on `Fin n` is `≤` on the values.
          jimboR_tmul_of_le hq v (show r ≤ (⟨n - 1, by omega⟩ : Fin n) from
            Nat.le_sub_one_of_lt r.isLt),
          FiniteHopfModuleCat.hom_hom_smul, FiniteHopfModuleCat.whiskerRight_hom_hom_tmul]
      simp only [ybBraid_succ, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom, FiniteHopfModuleCat.comp_hom_hom_apply,
        FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
        FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, ybBraid_last_qExtToTensor hq v hn m _ hcard,
        FiniteHopfModuleCat.tmul_smul, FiniteHopfModuleCat.hom_hom_smul,
        FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
        FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, hR, FiniteHopfModuleCat.smul_tmul,
        smul_smul]
      congr 1
      rw [← ite_mul_ite_mem_erase hr ⟨n - 1, by omega⟩ q _ eq_comm, pow_succ]
      ring
    rw [qExtToTensor_succ_fundVec S]
    simp only [FiniteHopfModuleCat.tmul_smul,
      FiniteHopfModuleCat.tmul_sum, FiniteHopfModuleCat.smul_tmul, FiniteHopfModuleCat.sum_tmul,
      map_sum, FiniteHopfModuleCat.hom_hom_smul, smul_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    simp only [hstep r hr, smul_smul]
    congr 1
    ring

/-! ### Braiding one strand past the top exterior power -/

/-- For generic $q$ the embedding $\iota_k \otimes \iota_l$ into the tensor power is
injective. -/
private theorem tensorHom_qExtToTensor_injective (hq : IsGenericQuantumParameter q) (n k l : ℕ)
    {x y : (fundObj K q n k ⊗ fundObj K q n l :
      FiniteHopfModuleCat K (UqSl K q n))}
    (h : (qExtToTensor q n k ⊗ₘ qExtToTensor q n l).hom.hom x =
      (qExtToTensor q n k ⊗ₘ qExtToTensor q n l).hom.hom y) :
    x = y := by
  have hk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have h2 := congrArg (tensorToQExt q n k ⊗ₘ
    tensorToQExt q n l).hom.hom h
  simp only [← FiniteHopfModuleCat.comp_hom_hom_apply, MonoidalCategory.tensorHom_comp_tensorHom,
    qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero, smul_tensorHom, tensorHom_smul,
    MonoidalCategory.id_tensorHom_id, FiniteHopfModuleCat.smul_hom_hom_apply,
    FiniteHopfModuleCat.id_hom_hom_apply] at h2
  exact smul_right_injective _ hk (smul_right_injective _ hl h2)

/-- $F_j e_j = e_{j + 1}$. -/
private theorem uqSlF_smul_fundOneVec (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) {a b : Fin n}
    (ha : a.val = j.val) (hb : b.val = j.val + 1) :
    uqSlF q j • fundOneVec (q := q) a = fundOneVec b := by
  obtain rfl : a = ⟨j.val, by clear ha hb; omega⟩ := Fin.ext ha
  obtain rfl : b = ⟨j.val + 1, by clear hb; omega⟩ := Fin.ext hb
  apply (fundObjEquiv q n 1).injective
  rw [map_smul, fundOneVec_def, fundOneVec_def, fundObjEquiv_fundVec, fundObjEquiv_fundVec,
    QExtMod.uqSlF_smul_basisVec hq]
  have hmem : (⟨j.val, by omega⟩ : Fin n) ∈ ({⟨j.val, by omega⟩} : Finset (Fin n)) ∧
      (⟨j.val + 1, by omega⟩ : Fin n) ∉ ({⟨j.val, by omega⟩} : Finset (Fin n)) := by
    simp [Fin.ext_iff]
  split_ifs with h
  · congr 1
    ext y
    simp only [swapElem_mem_iff, mem_singleton, ne_eq, Fin.ext_iff]
    constructor <;> (intro hy; omega)
  · exact absurd hmem h

/-- $E_j e_{j + 1} = e_j$. -/
private theorem uqSlE_smul_fundOneVec (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) {a b : Fin n}
    (ha : a.val = j.val + 1) (hb : b.val = j.val) :
    uqSlE q j • fundOneVec (q := q) a = fundOneVec b := by
  obtain rfl : a = ⟨j.val + 1, by clear ha hb; omega⟩ := Fin.ext ha
  obtain rfl : b = ⟨j.val, by clear hb; omega⟩ := Fin.ext hb
  apply (fundObjEquiv q n 1).injective
  rw [map_smul, fundOneVec_def, fundOneVec_def, fundObjEquiv_fundVec, fundObjEquiv_fundVec,
    QExtMod.uqSlE_smul_basisVec hq]
  have hmem : (⟨j.val + 1, by omega⟩ : Fin n) ∈ ({⟨j.val + 1, by omega⟩} : Finset (Fin n)) ∧
      (⟨j.val, by omega⟩ : Fin n) ∉ ({⟨j.val + 1, by omega⟩} : Finset (Fin n)) := by
    simp [Fin.ext_iff]
  split_ifs with h
  · congr 1
    ext y
    simp only [swapElem_mem_iff, mem_singleton, ne_eq, Fin.ext_iff]
    constructor <;> (intro hy; omega)
  · exact absurd hmem h

private theorem uqSlF_smul_fundVec_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) :
    uqSlF q j • (fundVec univ : fundObj K q n n) = 0 := by
  apply (fundObjEquiv q n n).injective
  rw [map_smul, map_zero, fundObjEquiv_fundVec, QExtMod.uqSlF_smul_basisVec hq]
  simp

private theorem uqSlE_smul_fundVec_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) :
    uqSlE q j • (fundVec univ : fundObj K q n n) = 0 := by
  apply (fundObjEquiv q n n).injective
  rw [map_smul, map_zero, fundObjEquiv_fundVec, QExtMod.uqSlE_smul_basisVec hq]
  simp

private theorem uqSlKInv_smul_fundVec_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) :
    uqSlKInv q j • (fundVec univ : fundObj K q n n) = (fundVec univ : fundObj K q n n) := by
  apply (fundObjEquiv q n n).injective
  rw [map_smul, fundObjEquiv_fundVec, QExtMod.uqSlKInv_smul_basisVec hq]
  simp [qExtKWeight]

private theorem uqSlK_smul_fundVec_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1)) :
    uqSlK q j • (fundVec univ : fundObj K q n n) = (fundVec univ : fundObj K q n n) := by
  apply (fundObjEquiv q n n).injective
  rw [map_smul, fundObjEquiv_fundVec, QExtMod.uqSlK_smul_basisVec hq]
  simp [qExtKWeight]

/-- $F_j (e_a \otimes x_{[n]}) = e_b \otimes x_{[n]}$ for $a = j$, $b = j + 1$. -/
private theorem uqSlF_smul_fundOneVec_tmul_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1))
    {a b : Fin n} (ha : a.val = j.val) (hb : b.val = j.val + 1) :
    uqSlF q j • FiniteHopfModuleCat.tmul (fundOneVec (q := q) a)
        (fundVec univ : fundObj K q n n) =
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundVec univ : fundObj K q n n) := by
  simp only [FiniteHopfModuleCat.tmul_def]
  rw [smul_tmul_of_comul_add (comul_uqSlF q j), uqSlF_smul_fundOneVec hq j ha hb, one_smul,
    uqSlF_smul_fundVec_top hq, BialgebraModule.tmul_zero, add_zero]

/-- $F_j (x_{[n]} \otimes e_a) = x_{[n]} \otimes e_b$ for $a = j$, $b = j + 1$. -/
private theorem uqSlF_smul_top_tmul_fundOneVec (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1))
    {a b : Fin n} (ha : a.val = j.val) (hb : b.val = j.val + 1) :
    uqSlF q j • FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n)
        (fundOneVec (q := q) a) =
      FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n) (fundOneVec b) := by
  simp only [FiniteHopfModuleCat.tmul_def]
  rw [smul_tmul_of_comul_add (comul_uqSlF q j), uqSlF_smul_fundVec_top hq,
    BialgebraModule.zero_tmul, zero_add, uqSlKInv_smul_fundVec_top hq,
    uqSlF_smul_fundOneVec hq j ha hb]

/-- $E_j (x_{[n]} \otimes e_a) = x_{[n]} \otimes e_b$ for $a = j + 1$, $b = j$. -/
private theorem uqSlE_smul_top_tmul_fundOneVec (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1))
    {a b : Fin n} (ha : a.val = j.val + 1) (hb : b.val = j.val) :
    uqSlE q j • FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n)
        (fundOneVec (q := q) a) =
      FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n) (fundOneVec b) := by
  simp only [FiniteHopfModuleCat.tmul_def]
  rw [smul_tmul_of_comul_add (comul_uqSlE q j), uqSlE_smul_fundVec_top hq,
    BialgebraModule.zero_tmul, zero_add, one_smul, uqSlE_smul_fundOneVec hq j ha hb]

/-- $E_j (e_a \otimes x_{[n]}) = e_b \otimes x_{[n]}$ for $a = j + 1$, $b = j$. -/
private theorem uqSlE_smul_fundOneVec_tmul_top (hq : q - q⁻¹ ≠ 0) {n : ℕ} (j : Fin (n - 1))
    {a b : Fin n} (ha : a.val = j.val + 1) (hb : b.val = j.val) :
    uqSlE q j • FiniteHopfModuleCat.tmul (fundOneVec (q := q) a)
        (fundVec univ : fundObj K q n n) =
      FiniteHopfModuleCat.tmul (fundOneVec b) (fundVec univ : fundObj K q n n) := by
  simp only [FiniteHopfModuleCat.tmul_def]
  rw [smul_tmul_of_comul_add (comul_uqSlE q j), uqSlE_smul_fundOneVec hq j ha hb,
    uqSlK_smul_fundVec_top hq, uqSlE_smul_fundVec_top hq, BialgebraModule.tmul_zero, add_zero]

/-- When $v^n = q$ the braiding swaps $e_j \otimes x_{[n]}$: for $j = 0$ by the value of the
$R$-matrix, and then by applying $F_j$. -/
private theorem fundBraid_fundOneVec_tmul_top (hq : IsGenericQuantumParameter q) {v : Kˣ}
    {n : ℕ} (hv : (v : K) ^ n = q) :
    ∀ (j : ℕ) (hj : j < n),
      (fundBraid hq v n 1 n).hom.hom.hom
          (FiniteHopfModuleCat.tmul (fundOneVec ⟨j, hj⟩) (fundVec univ : fundObj K q n n)) =
        FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n) (fundOneVec ⟨j, hj⟩)
  | 0, hn => by
    have hsc : (v⁻¹ : K) ^ n * q = 1 := by
      rw [← hv, inv_pow, inv_mul_cancel₀ (pow_ne_zero n v.ne_zero)]
    apply tensorHom_qExtToTensor_injective hq n n 1
    rw [← FiniteHopfModuleCat.comp_hom_hom_apply, fundBraid_eq_fundBraidOf,
      ← qExtToTensor_comp_ybBraid hq _ 1 n]
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
      FiniteHopfModuleCat.tensorHom_hom_hom_tmul, ybBraid_one_left_hom, qExtToTensor_one,
      FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
      FiniteHopfModuleCat.hom_hom_hom_inv_hom_hom_apply,
      ybBraidOne_zero_qExtToTensor hq.ne_zero v hn n _ (card_fin n), mem_univ, ↓reduceIte, hsc,
      one_smul, FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul]
  | j + 1, hj => by
    have hj' : j < n := by omega
    exact (congrArg _ (uqSlF_smul_fundOneVec_tmul_top hq.sub_inv_ne_zero
        (⟨j, by omega⟩ : Fin (n - 1)) (a := ⟨j, hj'⟩) (b := ⟨j + 1, hj⟩) rfl rfl).symm).trans
      (((fundBraid hq v n 1 n).hom.hom.hom.map_smul _ _).trans
        ((congrArg _ (fundBraid_fundOneVec_tmul_top hq hv j hj')).trans
          (uqSlF_smul_top_tmul_fundOneVec hq.sub_inv_ne_zero _ rfl rfl)))

/-- When $v^n = q$ the braiding swaps $x_{[n]} \otimes e_{n - 1 - d}$: for $d = 0$ by the value
of the $R$-matrix, and then by applying $E_{n - 2 - d}$. -/
private theorem fundBraid_top_tmul_fundOneVec (hq : IsGenericQuantumParameter q) {v : Kˣ}
    {n : ℕ} (hv : (v : K) ^ n = q) :
    ∀ (d : ℕ) (hd : d < n),
      (fundBraid hq v n n 1).hom.hom.hom
          (FiniteHopfModuleCat.tmul (fundVec univ : fundObj K q n n)
            (fundOneVec ⟨n - 1 - d, by omega⟩)) =
        FiniteHopfModuleCat.tmul (fundOneVec ⟨n - 1 - d, by omega⟩) (fundVec univ : fundObj K q n n)
  | 0, hn => by
    have hsc : (v⁻¹ : K) ^ n * q = 1 := by
      rw [← hv, inv_pow, inv_mul_cancel₀ (pow_ne_zero n v.ne_zero)]
    apply tensorHom_qExtToTensor_injective hq n 1 n
    rw [← FiniteHopfModuleCat.comp_hom_hom_apply, fundBraid_eq_fundBraidOf,
      ← qExtToTensor_comp_ybBraid hq _ n 1]
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
      FiniteHopfModuleCat.tensorHom_hom_hom_tmul, qExtToTensor_one, Nat.sub_zero,
      ybBraid_last_qExtToTensor hq.ne_zero v hn n _ (card_fin n), mem_univ, ↓reduceIte, hsc,
      one_smul]
  | d + 1, hd => by
    have hd' : d < n := by omega
    have ha : n - 1 - d = n - 1 - (d + 1) + 1 := by omega
    exact (congrArg _ (uqSlE_smul_top_tmul_fundOneVec hq.sub_inv_ne_zero
        (⟨n - 1 - (d + 1), by omega⟩ : Fin (n - 1)) (a := ⟨n - 1 - d, by omega⟩)
        (b := ⟨n - 1 - (d + 1), by omega⟩) ha rfl).symm).trans
      (((fundBraid hq v n n 1).hom.hom.hom.map_smul _ _).trans
        ((congrArg _ (fundBraid_top_tmul_fundOneVec hq hv d hd')).trans
          (uqSlE_smul_fundOneVec_tmul_top hq.sub_inv_ne_zero _ ha rfl)))

/-- Top-strand compatibility on the right for $k = 1$: when $v^n = q$, braiding $\mathbb{C}_q^n$
past $\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ is the trivial unitor isomorphism. -/
theorem fundBraid_one_top (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    (fundBraid hq v n 1 n).hom =
      (fundObj K q n 1 ◁ (fundObjTopIso q n).hom) ≫
        (ρ_ (fundObj K q n 1)).hom ≫
        (λ_ (fundObj K q n 1)).inv ≫
        ((fundObjTopIso q n).inv ▷ fundObj K q n 1) := by
  refine fundObj_tensor_ext fun S T hS hT ↦ ?_
  obtain ⟨a, rfl⟩ := card_eq_one.mp hS
  obtain rfl := eq_univ_of_card T (hT.trans (Fintype.card_fin n).symm)
  rw [← fundOneVec_def, fundBraid_fundOneVec_tmul_top hq hv a.val a.isLt]
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    fundObjUnitIso_hom_apply (Or.inr rfl) hT,
    FiniteHopfModuleCat.rightUnitor_hom_hom_hom_tmul, LinearEquiv.apply_symm_apply, one_smul,
    FiniteHopfModuleCat.leftUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    fundObjUnitIso_inv_apply (Or.inr rfl) hT]

/-- Top-strand compatibility on the left for $l = 1$: when $v^n = q$, braiding
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past $\mathbb{C}_q^n$ is the trivial unitor. -/
theorem fundBraid_top_one (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) :
    (fundBraid hq v n n 1).hom =
      ((fundObjTopIso q n).hom ▷ fundObj K q n 1) ≫
        (λ_ (fundObj K q n 1)).hom ≫
        (ρ_ (fundObj K q n 1)).inv ≫
        (fundObj K q n 1 ◁ (fundObjTopIso q n).inv) := by
  refine fundObj_tensor_ext fun T S hT hS ↦ ?_
  obtain ⟨a, rfl⟩ := card_eq_one.mp hS
  obtain rfl := eq_univ_of_card T (hT.trans (Fintype.card_fin n).symm)
  have ha : (⟨n - 1 - (n - 1 - a.val), by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  have h := fundBraid_top_tmul_fundOneVec hq hv (n - 1 - a.val) (by omega)
  rw [ha] at h
  rw [← fundOneVec_def, h]
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    fundObjUnitIso_hom_apply (Or.inr rfl) hT,
    FiniteHopfModuleCat.leftUnitor_hom_hom_hom_tmul, LinearEquiv.apply_symm_apply, one_smul,
    FiniteHopfModuleCat.rightUnitor_inv_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    fundObjUnitIso_inv_apply (Or.inr rfl) hT]

/-! ### Braiding an exterior power past the top exterior power -/

/-- For generic $q$ the multiplication $\bigwedge_q^1 \otimes \bigwedge_q^l \to
\bigwedge_q^{l + 1}$ is a split epimorphism, with section a multiple of the comultiplication. -/
private theorem isSplitEpi_qExtMerge_one (hq : IsGenericQuantumParameter q) (n l : ℕ) :
    IsSplitEpi (qExtMerge q n 1 l (l + 1)) :=
  IsSplitEpi.mk' ⟨(quantumBinomial q (l + 1) l)⁻¹ • qExtSplit q n (l + 1) 1 l, by
    rw [Linear.smul_comp, qExtSplit_comp_qExtMerge hq.sub_inv_ne_zero (Nat.add_comm 1 l),
      smul_smul, quantumBinomial_succ_self hq.sub_inv_ne_zero,
      inv_mul_cancel₀ (quantumInteger_ne_zero hq (by omega)), one_smul]⟩

/-- Braiding $\bigwedge_q^k \mathbb{C}_q^n$ past $\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$
by a Hecke Yang–Baxter operator is trivial for every $k$ as soon as it is trivial for $k = 1$:
the multiplication $\bigwedge_q^1 \otimes \bigwedge_q^k \to \bigwedge_q^{k + 1}$ is an
epimorphism through which the braiding is natural. -/
private theorem fundBraidOf_top_right (hq : IsGenericQuantumParameter q) {n : ℕ}
    {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅
      fundObj K q n 1 ⊗ fundObj K q n 1}
    (hR : IsHeckeYangBaxter n R)
    (h₁ : (fundBraidOf hq hR 1 n).hom =
      (fundObj K q n 1 ◁ (fundObjTopIso q n).hom) ≫
        (ρ_ (fundObj K q n 1)).hom ≫
        (λ_ (fundObj K q n 1)).inv ≫
        ((fundObjTopIso q n).inv ▷ fundObj K q n 1)) :
    ∀ k : ℕ, (fundBraidOf hq hR k n).hom =
      (fundObj K q n k ◁ (fundObjTopIso q n).hom) ≫
        (ρ_ (fundObj K q n k)).hom ≫
        (λ_ (fundObj K q n k)).inv ≫
        ((fundObjTopIso q n).inv ▷ fundObj K q n k)
  | 0 => by
    rw [fundBraidOf_zero_left hq hR n]
    exact (unitor_swap_of_unit_iso (fundObjZeroIso q n)
      (fundObjTopIso q n)).symm
  | 1 => h₁
  | k + 1 => by
    have := isSplitEpi_qExtMerge_one hq n k
    have : Epi (qExtMerge q n 1 k (k + 1) ▷ fundObj K q n n) :=
      inferInstanceAs (Epi ((tensorRight _).map _))
    rw [← cancel_epi (qExtMerge q n 1 k (k + 1) ▷ fundObj K q n n),
      fundBraidOf_natural_qExtMerge_left hq hR 1 k (k + 1) n, h₁,
      fundBraidOf_top_right hq hR h₁ k]
    exact (whiskerRight_comp_unitSwap _ _).symm

/-- Top-strand compatibility on the right for arbitrary $k$: when $v^n = q$, braiding
$\bigwedge_q^k \mathbb{C}_q^n$ past $\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ is trivial. -/
theorem fundBraid_top_right (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) (k : ℕ) :
    (fundBraid hq v n k n).hom =
      (fundObj K q n k ◁ (fundObjTopIso q n).hom) ≫
        (ρ_ (fundObj K q n k)).hom ≫
        (λ_ (fundObj K q n k)).inv ≫
        ((fundObjTopIso q n).inv ▷ fundObj K q n k) := by
  rw [fundBraid_eq_fundBraidOf]
  refine fundBraidOf_top_right hq _ ?_ k
  rw [← fundBraid_eq_fundBraidOf]
  exact fundBraid_one_top hq hv

/-- Top-strand compatibility on the left for arbitrary $l$: when $v^n = q$, braiding
$\bigwedge_q^n \mathbb{C}_q^n \cong \mathbf{1}$ past $\bigwedge_q^l \mathbb{C}_q^n$ is trivial. This
is the statement on the right for the inverse braiding (`fundBraidOf_jimboRIso_symm`), which is
trivial for $l = 1$ by `fundBraid_top_one`. -/
theorem fundBraid_top_left (hq : IsGenericQuantumParameter q) {v : Kˣ} {n : ℕ}
    (hv : (v : K) ^ n = q) (l : ℕ) :
    (fundBraid hq v n n l).hom =
      ((fundObjTopIso q n).hom ▷ fundObj K q n l) ≫
        (λ_ (fundObj K q n l)).hom ≫
        (ρ_ (fundObj K q n l)).inv ≫
        (fundObj K q n l ◁ (fundObjTopIso q n).inv) := by
  have h := fundBraidOf_top_right hq (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n)
    (by
      rw [fundBraidOf_jimboRIso_symm, Iso.symm_hom, ← cancel_epi (fundBraid hq v n n 1).hom,
        Iso.hom_inv_id, fundBraid_top_one hq hv]
      simp) l
  rw [fundBraidOf_jimboRIso_symm, Iso.symm_hom] at h
  rw [← cancel_mono (fundBraid hq v n n l).inv, Iso.hom_inv_id, h]
  simp

end TopStrandBraiding

end Papers.arxiv_1210_6437

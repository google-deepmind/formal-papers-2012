/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaLadder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square switch relation (2.10) in the quantum exterior algebra

Proves the square switch `qExtRungE_comp_qExtRungF` (`arXiv:1210.6437v4`, Relation (2.10)) for
the rungs `qExtRungE` and `qExtRungF` between tensor products of quantum exterior powers:

* `qExtRungE_one_fundVec`, `qExtRungF_one_fundVec`: a rung of size one on basis vectors;
* `qExtRungE_one_comp_qExtRungF_one`: the case $r = s = 1$, from Eq. (3.7)
  (`commutator_subset_sum`);
* `qExtRungE_comp_qExtRungF_one`: the case $r = 1$, by induction on $s$;
* `qExtRungE_comp_qExtRungF`: the general case, by induction on $r$.

A rung is zero unless its labels are related as required, so no statement here needs a
transport between labels.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section SquareSwitch

variable {K : Type u} [Field K] {q : K}

/-! ### A rung of size one on basis vectors -/

/-- The rung $E^{(1)}$ on basis vectors:
$x_S \otimes x_T \mapsto (-1)^{k'} \sum_{r \in S \setminus T}
(-q)^{\ell(r, T) - \ell(r, S \setminus r)} x_{S \setminus r} \otimes x_{T \sqcup r}$. -/
theorem qExtRungE_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l k' l' : ℕ} (hk : k' + 1 = k)
    (hl : 1 + l = l') (S T : Finset (Fin n)) :
    (qExtRungE q n 1 k l k' l').hom.hom
      (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
    (-1 : K) ^ k' • ∑ r ∈ S \ T,
      (-q) ^ (-(invCount {r} (S.erase r) : ℤ) + (invCount {r} T : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) (S.erase r))
          (fundVec (q := q) (insert r T)) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  simp only [qExtRungE, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, qExtSplit_one_right_fundVec hk,
    FiniteHopfModuleCat.smul_tmul, FiniteHopfModuleCat.sum_tmul,
    FiniteHopfModuleCat.hom_hom_smul, map_sum, FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    qExtMerge_fundVec hl (.inl (card_singleton _)), disjoint_singleton_left, singleton_union]
  rw [sdiff_eq_filter, sum_filter]
  refine congrArg _ (sum_congr rfl fun r _ ↦ ?_)
  split_ifs
  · rw [FiniteHopfModuleCat.tmul_zero, smul_zero]
  · rw [FiniteHopfModuleCat.tmul_smul, smul_smul, ← zpow_natCast (-q), ← zpow_add₀ hnq]

/-- The rung $F^{(1)}$ on basis vectors:
$x_S \otimes x_T \mapsto (-1)^{l'} \sum_{r \in T \setminus S}
(-q)^{\ell(S, r) - \ell(T \setminus r, r)} x_{S \sqcup r} \otimes x_{T \setminus r}$. -/
theorem qExtRungF_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l k' l' : ℕ} (hk : k + 1 = k')
    (hl : 1 + l' = l) (S T : Finset (Fin n)) :
    (qExtRungF q n 1 k l k' l').hom.hom
      (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
    (-1 : K) ^ l' • ∑ r ∈ T \ S,
      (-q) ^ (-(invCount (T.erase r) {r} : ℤ) + (invCount S {r} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r S))
          (fundVec (q := q) (T.erase r)) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  simp only [qExtRungF, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, qExtSplit_one_left_fundVec hl,
    FiniteHopfModuleCat.tmul_smul, FiniteHopfModuleCat.tmul_sum,
    FiniteHopfModuleCat.hom_hom_smul, map_sum, FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    qExtMerge_fundVec hk (.inr (card_singleton _)), disjoint_singleton_right, union_singleton]
  rw [sdiff_eq_filter, sum_filter]
  refine congrArg _ (sum_congr rfl fun r _ ↦ ?_)
  split_ifs
  · rw [FiniteHopfModuleCat.zero_tmul, smul_zero]
  · rw [FiniteHopfModuleCat.smul_tmul, smul_smul, ← zpow_natCast (-q), ← zpow_add₀ hnq]

/-! ### The case $r = s = 1$ -/

/-- Helper: inversion-count identity equating the off-diagonal exponents of `F ≫ E` and `E ≫ F`
for `r₁ ∈ S \ T` and `r₂ ∈ T \ S`. -/
private theorem invCount_switch_offdiag_eq {n : ℕ} (S T : Finset (Fin n))
    {r₁ r₂ : Fin n} (hr1 : r₁ ∈ S \ T) (hr2 : r₂ ∈ T \ S) :
    -(invCount (T.erase r₂) {r₂} : ℤ) + (invCount S {r₂} : ℤ) -
      (invCount {r₁} ((insert r₂ S).erase r₁) : ℤ) + (invCount {r₁} (T.erase r₂) : ℤ) =
    -(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
      (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) + (invCount (S.erase r₁) {r₂} : ℤ) := by
  have h1m := mem_sdiff.mp hr1
  have h2m := mem_sdiff.mp hr2
  have hne : r₁ ≠ r₂ := fun h ↦ h2m.right (h ▸ h1m.left)
  have h1 : (insert r₁ T).erase r₂ = insert r₁ (T.erase r₂) := erase_insert_of_ne hne
  have h2 : (insert r₂ S).erase r₁ = insert r₂ (S.erase r₁) := erase_insert_of_ne hne.symm
  have hi1 : invCount {r₁} T = invCount {r₁} (T.erase r₂) + invCount {r₁} {r₂} := by
    rw [← invCount_union_right (disjoint_singleton_right.mpr (notMem_erase r₂ T)),
      union_comm, singleton_union, insert_erase h2m.left]
  have hi2 : invCount ((insert r₁ T).erase r₂) {r₂} =
      invCount (T.erase r₂) {r₂} + invCount {r₁} {r₂} := by
    rw [h1, ← singleton_union, union_comm,
      invCount_union_left (disjoint_singleton_right.mpr (fun h ↦ h1m.right (mem_of_mem_erase h)))]
  have hi3 : invCount S {r₂} = invCount (S.erase r₁) {r₂} + invCount {r₁} {r₂} := by
    rw [← invCount_union_left (disjoint_singleton_right.mpr (notMem_erase r₁ S)),
      union_comm, singleton_union, insert_erase h1m.left]
  have hi4 : invCount {r₁} ((insert r₂ S).erase r₁) =
      invCount {r₁} (S.erase r₁) + invCount {r₁} {r₂} := by
    rw [h2, ← singleton_union, union_comm,
      invCount_union_right (disjoint_singleton_right.mpr (fun h ↦ h2m.right (mem_of_mem_erase h)))]
  have hi1Z : (invCount {r₁} T : ℤ) = invCount {r₁} (T.erase r₂) + invCount {r₁} {r₂} := by
    exact_mod_cast hi1
  have hi2Z : (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) =
      invCount (T.erase r₂) {r₂} + invCount {r₁} {r₂} := by
    exact_mod_cast hi2
  have hi3Z : (invCount S {r₂} : ℤ) = invCount (S.erase r₁) {r₂} + invCount {r₁} {r₂} := by
    exact_mod_cast hi3
  have hi4Z : (invCount {r₁} ((insert r₂ S).erase r₁) : ℤ) =
      invCount {r₁} (S.erase r₁) + invCount {r₁} {r₂} := by
    exact_mod_cast hi4
  linarith

/-- Moving $r_1 \in S \setminus T$ from $S$ to $T$ enlarges $T \setminus S$ by $r_1$. -/
private theorem insert_sdiff_erase {n : ℕ} {S T : Finset (Fin n)} {r : Fin n} (hr : r ∈ S \ T) :
    insert r T \ S.erase r = insert r (T \ S) := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_erase, ne_eq]
  by_cases hxr : x = r
  · subst hxr
    simp only [not_true_eq_false, false_and, not_false_eq_true, and_self, true_or]
  · simp only [hxr, not_false_eq_true, true_and, false_or]

/-- The rung $F^{(1)}$ on the summand of $E^{(1)}(x_S \otimes x_T)$ indexed by $r_1 \in S
\setminus T$, split into the term returning to $x_S \otimes x_T$ and a sum over $r_2 \in T
\setminus S$. -/
private theorem qExtRungEF_one_one_inner (hq : q - q⁻¹ ≠ 0) {n k l k₁ l₁ : ℕ}
    (hk : k₁ + 1 = k) (hl : 1 + l = l₁) (S T : Finset (Fin n)) {r₁ : Fin n}
    (hr₁ : r₁ ∈ S \ T) :
    (qExtRungF q n 1 k₁ l₁ k l).hom.hom
        ((-q) ^ (-(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ)) •
          FiniteHopfModuleCat.tmul (fundVec (q := q) (S.erase r₁))
            (fundVec (q := q) (insert r₁ T))) =
    (-1 : K) ^ l •
      ((-q) ^ (-(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
          (invCount T {r₁} : ℤ) + (invCount (S.erase r₁) {r₁} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec S) (fundVec T) +
      ∑ r₂ ∈ T \ S,
        (-q) ^ (-(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
            (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) +
            (invCount (S.erase r₁) {r₂} : ℤ)) •
          FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r₂ (S.erase r₁)))
            (fundVec (q := q) ((insert r₁ T).erase r₂))) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  obtain ⟨hr₁S, hr₁T⟩ := mem_sdiff.mp hr₁
  rw [FiniteHopfModuleCat.hom_hom_smul, qExtRungF_one_fundVec hq hk hl, smul_comm,
    insert_sdiff_erase hr₁, sum_insert fun h ↦ hr₁T (mem_sdiff.mp h).left, insert_erase hr₁S,
    erase_insert hr₁T, smul_add, smul_smul, ← zpow_add₀ hnq, smul_sum]
  congr 2
  · congr 2; ring
  · refine sum_congr rfl fun r₂ _ ↦ ?_
    rw [smul_smul, ← zpow_add₀ hnq]
    congr 2; ring

/-- The composite $F^{(1)} E^{(1)}$ on basis vectors, as a multiple of $x_S \otimes x_T$ plus
a sum over pairs $(r_1, r_2) \in (S \setminus T) \times (T \setminus S)$. -/
private theorem qExtRungEF_one_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) :
    (qExtRungE q n 1 k l (k - 1) (l + 1) ≫ qExtRungF q n 1 (k - 1) (l + 1) k l).hom.hom
      (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
    (q ^ ((k : ℤ) - 1 - l) *
      ∑ r ∈ S \ T, q ^ (2 * ((invCount {r} T : ℤ) - invCount {r} (S.erase r)))) •
        FiniteHopfModuleCat.tmul (fundVec S) (fundVec T) +
    (-1 : K) ^ (k + l + 1) • ∑ r₁ ∈ S \ T, ∑ r₂ ∈ T \ S,
      (-q) ^ (-(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
          (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) +
          (invCount (S.erase r₁) {r₂} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r₂ (S.erase r₁)))
          (fundVec (q := q) ((insert r₁ T).erase r₂)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  by_cases hk : 1 ≤ k
  · have hk' : k - 1 + 1 = k := by omega
    have hsign : (-1 : K) ^ (k + l + 1) = (-1 : K) ^ (k - 1 + l) := by
      rw [show k + l + 1 = k - 1 + l + 2 by omega, pow_add, neg_one_sq, mul_one]
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply]
    rw [hsign, qExtRungE_one_fundVec hq hk' (Nat.add_comm 1 l), FiniteHopfModuleCat.hom_hom_smul,
      map_sum,
      sum_congr rfl fun r₁ hr₁ ↦ qExtRungEF_one_one_inner hq hk' (Nat.add_comm 1 l) S T hr₁]
    rw [← smul_sum, smul_smul, ← pow_add, sum_add_distrib, smul_add]
    congr 1
    rw [← sum_smul, smul_smul, mul_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun r hr' ↦ ?_
    have hr := mem_sdiff.mp hr'
    have hsw1 : invCount {r} T + invCount T {r} = l := by
      have h := invCount_add_swap (disjoint_singleton_left.mpr hr.right)
      rw [card_singleton, one_mul, hT] at h; exact h
    have hsw2 : invCount {r} (S.erase r) + invCount (S.erase r) {r} = k - 1 := by
      have h := invCount_add_swap (disjoint_singleton_left.mpr (notMem_erase r S))
      rw [card_singleton, one_mul, card_erase_of_mem hr.left, hS] at h; exact h
    have hsw1Z : (invCount {r} T : ℤ) + invCount T {r} = l := by exact_mod_cast hsw1
    have hsw2Z : (invCount {r} (S.erase r) : ℤ) + invCount (S.erase r) {r} = (k : ℤ) - 1 := by
      have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [← this]; exact_mod_cast hsw2
    rw [show (-q : K) = (-1 : K) * q by ring, mul_zpow]
    have hexp :
        -(invCount {r} (S.erase r) : ℤ) + (invCount {r} T : ℤ) -
          (invCount T {r} : ℤ) + (invCount (S.erase r) {r} : ℤ) =
        ((k : ℤ) - 1 - l) + 2 * ((invCount {r} T : ℤ) - invCount {r} (S.erase r)) := by
      linarith
    rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hq0, zpow_mul, zpow_two, neg_one_mul, neg_neg,
      one_zpow, mul_one, ← mul_assoc]
    have hneg : (-1 : K) ^ (k - 1 + l) * (-1 : K) ^ ((k : ℤ) - 1 - l) = 1 := by
      rw [← zpow_natCast (-1 : K), ← zpow_add₀ (by norm_num)]
      have he : ((k - 1 + l : ℕ) : ℤ) + ((k : ℤ) - 1 - l) = 2 * ((k : ℤ) - 1) := by omega
      rw [he, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
    rw [hneg, one_mul]
  · obtain rfl : S = ∅ := card_eq_zero.mp (hS.trans (by omega))
    rw [qExtRungE_eq_zero (s := 1) (k := k) (by omega), Limits.zero_comp, empty_sdiff,
      sum_empty, sum_empty, mul_zero, zero_smul, zero_add, smul_zero]
    rfl

/-- The rung $E^{(1)}$ on the summand of $F^{(1)}(x_S \otimes x_T)$ indexed by $r_2 \in T
\setminus S$, split into the term returning to $x_S \otimes x_T$ and a sum over $r_1 \in S
\setminus T$. -/
private theorem qExtRungFE_one_one_inner (hq : q - q⁻¹ ≠ 0) {n k l k₂ l₂ : ℕ}
    (hk : k + 1 = k₂) (hl : 1 + l₂ = l) (S T : Finset (Fin n)) {r₂ : Fin n}
    (hr₂ : r₂ ∈ T \ S) :
    (qExtRungE q n 1 k₂ l₂ k l).hom.hom
        ((-q) ^ (-(invCount (T.erase r₂) {r₂} : ℤ) + (invCount S {r₂} : ℤ)) •
          FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r₂ S))
            (fundVec (q := q) (T.erase r₂))) =
    (-1 : K) ^ k •
      ((-q) ^ (-(invCount (T.erase r₂) {r₂} : ℤ) + (invCount S {r₂} : ℤ) -
          (invCount {r₂} S : ℤ) + (invCount {r₂} (T.erase r₂) : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec S) (fundVec T) +
      ∑ r₁ ∈ S \ T,
        (-q) ^ (-(invCount (T.erase r₂) {r₂} : ℤ) + (invCount S {r₂} : ℤ) -
            (invCount {r₁} ((insert r₂ S).erase r₁) : ℤ) +
            (invCount {r₁} (T.erase r₂) : ℤ)) •
          FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r₂ (S.erase r₁)))
            (fundVec (q := q) ((insert r₁ T).erase r₂))) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  obtain ⟨hr₂T, hr₂S⟩ := mem_sdiff.mp hr₂
  rw [FiniteHopfModuleCat.hom_hom_smul, qExtRungE_one_fundVec hq hk hl, smul_comm,
    insert_sdiff_erase hr₂, sum_insert fun h ↦ hr₂S (mem_sdiff.mp h).left, erase_insert hr₂S,
    insert_erase hr₂T, smul_add, smul_smul, ← zpow_add₀ hnq, smul_sum]
  congr 2
  · congr 2; ring
  · refine sum_congr rfl fun r₁ hr₁ ↦ ?_
    have hne : r₁ ≠ r₂ := fun h ↦ hr₂S (h ▸ (mem_sdiff.mp hr₁).left)
    rw [smul_smul, ← zpow_add₀ hnq, erase_insert_of_ne hne.symm, ← erase_insert_of_ne hne]
    congr 2; ring

/-- The composite $E^{(1)} F^{(1)}$ on basis vectors, as a multiple of $x_S \otimes x_T$ plus
a sum over pairs $(r_1, r_2) \in (S \setminus T) \times (T \setminus S)$. -/
private theorem qExtRungFE_one_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) :
    (qExtRungF q n 1 k l (k + 1) (l - 1) ≫ qExtRungE q n 1 (k + 1) (l - 1) k l).hom.hom
      (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
    (q ^ ((k : ℤ) - 1 - l) *
      ∑ r ∈ T \ S, q ^ (2 * (-(invCount {r} S : ℤ) + invCount {r} (T.erase r) + 1))) •
        FiniteHopfModuleCat.tmul (fundVec S) (fundVec T) +
    (-1 : K) ^ (k + l + 1) • ∑ r₁ ∈ S \ T, ∑ r₂ ∈ T \ S,
      (-q) ^ (-(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
          (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) +
          (invCount (S.erase r₁) {r₂} : ℤ)) •
        FiniteHopfModuleCat.tmul (fundVec (q := q) (insert r₂ (S.erase r₁)))
          (fundVec (q := q) ((insert r₁ T).erase r₂)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  by_cases hl : 1 ≤ l
  · have hl' : 1 + (l - 1) = l := by omega
    simp only [FiniteHopfModuleCat.comp_hom_hom_apply]
    rw [qExtRungF_one_fundVec hq rfl hl', FiniteHopfModuleCat.hom_hom_smul, map_sum,
      sum_congr rfl fun r₂ hr₂ ↦ qExtRungFE_one_one_inner hq rfl hl' S T hr₂]
    rw [← smul_sum, smul_smul, ← pow_add, sum_add_distrib, smul_add]
    congr 1
    · rw [← sum_smul, smul_smul, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun r hr' ↦ ?_
      have hr := mem_sdiff.mp hr'
      have hsw1 : invCount {r} S + invCount S {r} = k := by
        have h := invCount_add_swap (disjoint_singleton_left.mpr hr.right)
        rw [card_singleton, one_mul, hS] at h; exact h
      have hsw2 : invCount {r} (T.erase r) + invCount (T.erase r) {r} = l - 1 := by
        have h := invCount_add_swap (disjoint_singleton_left.mpr (notMem_erase r T))
        rw [card_singleton, one_mul, card_erase_of_mem hr.left, hT] at h; exact h
      have hsw1Z : (invCount {r} S : ℤ) + invCount S {r} = k := by exact_mod_cast hsw1
      have hsw2Z : (invCount {r} (T.erase r) : ℤ) + invCount (T.erase r) {r} = (l : ℤ) - 1 := by
        have : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        rw [← this]; exact_mod_cast hsw2
      rw [show (-q : K) = (-1 : K) * q by ring, mul_zpow]
      have hexp :
          -(invCount (T.erase r) {r} : ℤ) + (invCount S {r} : ℤ) -
            (invCount {r} S : ℤ) + (invCount {r} (T.erase r) : ℤ) =
          ((k : ℤ) - 1 - l) + 2 * (-(invCount {r} S : ℤ) + invCount {r} (T.erase r) + 1) := by
        linarith
      rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hq0, zpow_mul, zpow_two, neg_one_mul, neg_neg,
        one_zpow, mul_one, ← mul_assoc]
      have hneg : (-1 : K) ^ (l - 1 + k) * (-1 : K) ^ ((k : ℤ) - 1 - l) = 1 := by
        rw [← zpow_natCast (-1 : K), ← zpow_add₀ (by norm_num)]
        have he : ((l - 1 + k : ℕ) : ℤ) + ((k : ℤ) - 1 - l) = 2 * ((k : ℤ) - 1) := by omega
        rw [he, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
      rw [hneg, one_mul]
    · rw [Finset.sum_comm]
      have hsign : (-1 : K) ^ (l - 1 + k) = (-1 : K) ^ (k + l + 1) := by
        rw [show k + l + 1 = l - 1 + k + 2 by omega, pow_add _ (l - 1 + k) 2, neg_one_sq, mul_one]
      rw [hsign]; congr 1
      refine sum_congr rfl fun r₁ hr₁ ↦ sum_congr rfl fun r₂ hr₂ ↦ ?_
      congr 1; congr 1
      exact invCount_switch_offdiag_eq S T hr₁ hr₂
  · obtain rfl : T = ∅ := card_eq_zero.mp (hT.trans (by omega))
    rw [qExtRungF_eq_zero (r := 1) (k := k) (by omega), Limits.zero_comp, empty_sdiff,
      sum_empty, mul_zero, zero_smul, zero_add]
    simp only [sum_empty, sum_const_zero, smul_zero]
    rfl

/-- The square switch (`eq:commutation`) for $r = s = 1$:
$F E = E F + [k - l]_q$ on $\bigwedge_q^k \otimes \bigwedge_q^l$, from Eq. (3.7)
(`commutator_subset_sum`). A rung with a label out of range is zero, so this holds for all
$k$ and $l$. -/
theorem qExtRungE_one_comp_qExtRungF_one (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    qExtRungE q n 1 k l (k - 1) (l + 1) ≫ qExtRungF q n 1 (k - 1) (l + 1) k l =
      qExtRungF q n 1 k l (k + 1) (l - 1) ≫ qExtRungE q n 1 (k + 1) (l - 1) k l +
        quantumInteger q ((k : ℤ) - l) • 𝟙 (fundObj K q n k ⊗ fundObj K q n l) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_tensor_ext fun S T hS hT ↦ ?_
  have hadd : ∀ (f g : fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n k ⊗ fundObj K q n l) (x),
      (f + g).hom.hom x = f.hom.hom x + g.hom.hom x := fun _ _ _ ↦ rfl
  rw [hadd, qExtRungEF_one_one_fundVec hq hS hT, qExtRungFE_one_one_fundVec hq hS hT]
  have hcomm := commutator_subset_sum hq S T
  rw [hS, hT] at hcomm
  have hdiag :
      q ^ ((k : ℤ) - 1 - l) *
          ∑ r ∈ S \ T, q ^ (2 * ((invCount {r} T : ℤ) - invCount {r} (S.erase r))) =
      q ^ ((k : ℤ) - 1 - l) *
          ∑ r ∈ T \ S,
            q ^ (2 * (-(invCount {r} S : ℤ) + invCount {r} (T.erase r) + 1)) +
        quantumInteger q ((k : ℤ) - l) := by
    have h1 := congrArg (q ^ ((k : ℤ) - 1 - l) * ·) hcomm
    have hexp : ((k : ℤ) - 1 - l) + ((l : ℤ) - k + 1) = 0 := by ring
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hq0, hexp, zpow_zero, one_mul] at h1
    rw [← h1]; ring
  have hid : (quantumInteger q ((k : ℤ) - l) • 𝟙 (fundObj K q n k ⊗ fundObj K q n l)).hom.hom
      (FiniteHopfModuleCat.tmul (fundVec S) (fundVec T)) =
      quantumInteger q ((k : ℤ) - l) •
        FiniteHopfModuleCat.tmul (fundVec S) (fundVec T) := rfl
  rw [hid, hdiag, add_smul]
  abel

/-- The mirror of the square switch (`eq:commutation`) for $r = s = 1$:
$E F = F E + [l - k]_q$ on $\bigwedge_q^k \otimes \bigwedge_q^l$. -/
theorem qExtRungF_one_comp_qExtRungE_one (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    qExtRungF q n 1 k l (k + 1) (l - 1) ≫ qExtRungE q n 1 (k + 1) (l - 1) k l =
      qExtRungE q n 1 k l (k - 1) (l + 1) ≫ qExtRungF q n 1 (k - 1) (l + 1) k l +
        quantumInteger q ((l : ℤ) - k) • 𝟙 (fundObj K q n k ⊗ fundObj K q n l) := by
  rw [qExtRungE_one_comp_qExtRungF_one hq, show (l : ℤ) - k = -((k : ℤ) - l) by ring,
    quantumInteger_neg, neg_smul, add_assoc, add_neg_cancel, add_zero]

/-! ### Quantum integer identities -/

/-- Quantum integer identity `[s + 1]_q * [m - s]_q = [m + 1 - s]_q * [s]_q + [m - 2s]_q`. -/
lemma quantumInteger_switch_step (hq : q ≠ 0) (m : ℤ) (s : ℕ) :
    quantumInteger q ((s + 1 : ℕ) : ℤ) * quantumInteger q (m - s) =
      quantumInteger q (m + 1 - s) * quantumInteger q (s : ℤ) +
        quantumInteger q (m - 2 * s) := by
  simp only [quantumInteger_def]
  push_cast
  simp only [zpow_neg, zpow_sub₀ hq, zpow_add₀ hq, mul_comm (2 : ℤ), zpow_mul, zpow_ofNat]
  field_simp
  ring

/-- The recombination of sums in the inductive step of the square switch: with
$a_t = \begin{bmatrix} M \\ t \end{bmatrix}_q$,
$\sum_t a_t [r + 1 - t]_q x_t + \sum_t a_t [M + r + 1 - t]_q x_{t+1} =
[r + 1]_q \sum_j \begin{bmatrix} M + 1 \\ j \end{bmatrix}_q x_j$. -/
theorem qBinom_switch_sum_step {V : Type*} [AddCommGroup V] [Module K V]
    (hq : q ≠ 0) (M : ℤ) (r s : ℕ) (term : ℕ → V)
    (hterm : ¬ (r + 1 ≤ s) → term (s + 1) = 0) :
    (∑ t ∈ range (min r s + 1),
      (qBinom q M t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) • term t) +
    (∑ t ∈ range (min r s + 1),
      (qBinom q M t * quantumInteger q (M + r + 1 - t)) • term (t + 1)) =
    ∑ j ∈ range (min (r + 1) s + 1),
      (quantumInteger q ((r + 1 : ℕ) : ℤ) * qBinom q (M + 1) j) • term j := by
  have hsum1 :
      (∑ t ∈ range (min r s + 1),
        (qBinom q M t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) • term t) =
      ∑ j ∈ range (min (r + 1) s + 1),
        (qBinom q M j * quantumInteger q ((r + 1 : ℕ) - (j : ℤ))) • term j := by
    by_cases hle : r + 1 ≤ s
    · have hm1 : min r s = r := Nat.min_eq_left (by omega)
      have hm2 : min (r + 1) s = r + 1 := Nat.min_eq_left hle
      rw [hm1, hm2]
      symm
      rw [sum_range_succ, sub_self, quantumInteger_zero, mul_zero, zero_smul, add_zero]
    · have hm : min (r + 1) s = min r s := by omega
      rw [hm]
  have hsum2 :
      (∑ t ∈ range (min r s + 1),
        (qBinom q M t * quantumInteger q (M + r + 1 - t)) • term (t + 1)) =
      ∑ j ∈ range (min (r + 1) s + 1),
        if 1 ≤ j then
          (qBinom q M (j - 1) * quantumInteger q (M + r + 2 - j)) • term j
        else 0 := by
    have h0 : ¬ (1 ≤ 0) := by omega
    symm
    rw [sum_range_succ']
    simp only [h0, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
    symm
    by_cases hle : r + 1 ≤ s
    · have hm1 : min r s = r := Nat.min_eq_left (by omega)
      have hm2 : min (r + 1) s = r + 1 := Nat.min_eq_left hle
      rw [hm1, hm2]
      refine sum_congr rfl fun t _ ↦ ?_
      congr 1; congr 1; congr 1; push_cast; ring
    · have hm1 : min r s = s := Nat.min_eq_right (by omega)
      have hm2 : min (r + 1) s = s := Nat.min_eq_right (by omega)
      rw [hm1, hm2, sum_range_succ, hterm hle, smul_zero, add_zero]
      refine sum_congr rfl fun t _ ↦ ?_
      congr 1; congr 1; congr 1; push_cast; ring
  rw [hsum1, hsum2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 1 ≤ j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [hj, ↓reduceIte, ← add_smul, Nat.add_sub_cancel]
    congr 1
    rw [show ((r + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = r - j by push_cast; ring,
      show M + r + 2 - ((j + 1 : ℕ) : ℤ) = M + r + 1 - j by push_cast; ring]
    linear_combination quantumInteger_mul_qBinom_succ_succ hq M r j
  · have hj0 : j = 0 := by omega
    subst hj0
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [h0, ↓reduceIte, add_zero, qBinom_zero_right, one_mul,
      Nat.cast_zero, sub_zero, mul_one]

/-! ### The case $r = 1$ -/

/-- Square removal (`eq:id1b`) for a rung of size one:
$E E^{(s)} = [s + 1]_q E^{(s + 1)}$. -/
theorem qExtRungE_comp_qExtRungE_one (hq : q - q⁻¹ ≠ 0)
    {n s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₂ + 1 = k₁) (hl : l + s = l₁) :
    qExtRungE q n s k l k₁ l₁ ≫ qExtRungE q n 1 k₁ l₁ k₂ l₂ =
      quantumInteger q ((s + 1 : ℕ) : ℤ) • qExtRungE q n (s + 1) k l k₂ l₂ := by
  rw [qExtRungE_comp_qExtRungE hq hk hl, Nat.add_comm 1 s,
    ← qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq), qBinom_one_right hq]

/-- Mirror of square removal (`eq:id1b`) for a rung of size one:
$F F^{(r)} = [r + 1]_q F^{(r + 1)}$. -/
theorem qExtRungF_comp_qExtRungF_one (hq : q - q⁻¹ ≠ 0)
    {n r k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + r = k₁) (hl : l₂ + 1 = l₁) :
    qExtRungF q n r k l k₁ l₁ ≫ qExtRungF q n 1 k₁ l₁ k₂ l₂ =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • qExtRungF q n (r + 1) k l k₂ l₂ := by
  rw [qExtRungF_comp_qExtRungF hq hk hl, Nat.add_comm 1 r,
    ← qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq), qBinom_one_right hq]

/-- The square switch (`eq:commutation`) for $r = 1$ and a rung $E^{(s + 1)}$:
$F E^{(s + 1)} = E^{(s + 1)} F + [k - l - s]_q E^{(s)}$. -/
private theorem qExtRungE_succ_comp_qExtRungF_one (hq : IsGenericQuantumParameter q) {n : ℕ}
    (s : ℕ) : ∀ {k l k₁ l₁ k₂ l₂ : ℕ}, k₁ + (s + 1) = k → l + (s + 1) = l₁ → k₁ + 1 = k₂ →
      l₂ + 1 = l₁ →
    qExtRungE q n (s + 1) k l k₁ l₁ ≫
        qExtRungF q n 1 k₁ l₁ k₂ l₂ =
      qExtRungF q n 1 k l (k + 1) (l - 1) ≫
          qExtRungE q n (s + 1) (k + 1) (l - 1) k₂ l₂ +
        quantumInteger q ((k : ℤ) - l - s) • qExtRungE q n s k l k₂ l₂ := by
  have hq' := hq.sub_inv_ne_zero
  induction s with
  | zero =>
    intro k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂
    obtain rfl : k₁ = k - 1 := by omega
    obtain rfl : l₁ = l + 1 := by omega
    obtain rfl : k₂ = k := by omega
    obtain rfl : l₂ = l := by omega
    rw [qExtRungE_zero]
    simpa using qExtRungE_one_comp_qExtRungF_one hq' n k₂ l₂
  | succ s ih =>
    intro k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂
    obtain rfl : k₁ = k₂ - 1 := by omega
    obtain rfl : l₁ = l₂ + 1 := by omega
    have hEE : qExtRungF q n 1 k l (k + 1) (l - 1) ≫
        qExtRungE q n (s + 1) (k + 1) (l - 1) (k₂ + 1) (l₂ - 1) ≫
          qExtRungE q n 1 (k₂ + 1) (l₂ - 1) k₂ l₂ =
        quantumInteger q ((s + 1 + 1 : ℕ) : ℤ) • (qExtRungF q n 1 k l (k + 1) (l - 1) ≫
          qExtRungE q n (s + 1 + 1) (k + 1) (l - 1) k₂ l₂) := by
      by_cases hl0 : l = 0
      · rw [qExtRungF_eq_zero (r := 1) (k := k) (l := l) (by omega), Limits.zero_comp,
          Limits.zero_comp, smul_zero]
      · rw [qExtRungE_comp_qExtRungE_one hq.sub_inv_ne_zero rfl (by omega), Linear.comp_smul]
    have hsc : quantumInteger q ((k : ℤ) - l - s) * quantumInteger q ((s + 1 : ℕ) : ℤ) +
        quantumInteger q ((k₂ : ℤ) - l₂) =
        quantumInteger q ((s + 1 + 1 : ℕ) : ℤ) * quantumInteger q ((k : ℤ) - l - (s + 1 : ℕ)) := by
      rw [quantumInteger_switch_step (ne_zero_of_sub_inv_ne_zero hq') ((k : ℤ) - l) (s + 1),
        show (k : ℤ) - l + 1 - (s + 1 : ℕ) = (k : ℤ) - l - s by push_cast; ring,
        show (k : ℤ) - l - 2 * (s + 1 : ℕ) = (k₂ : ℤ) - l₂ by push_cast; omega]
    apply smul_right_injective _
      (quantumInteger_ne_zero hq (show ((s + 1 + 1 : ℕ) : ℤ) ≠ 0 by omega))
    dsimp only
    rw [← Linear.smul_comp,
      ← qExtRungE_comp_qExtRungE_one hq.sub_inv_ne_zero hk₂ (by omega : l + (s + 1) = l₂),
      Category.assoc, qExtRungE_one_comp_qExtRungF_one hq' n k₂ l₂, Preadditive.comp_add,
      Linear.comp_smul, Category.comp_id, ← Category.assoc,
      ih (by omega) (by omega) rfl (by omega), Preadditive.add_comp, Linear.smul_comp,
      Category.assoc, hEE, qExtRungE_comp_qExtRungE_one hq.sub_inv_ne_zero rfl (by omega),
      smul_add, smul_smul,
      smul_smul, add_assoc, ← add_smul, hsc, mul_comm]

/-- The square switch (`eq:commutation`) for $r = 1$:
$F E^{(s)} = E^{(s)} F + [k - l + 1 - s]_q E^{(s - 1)}$ on $\bigwedge_q^k \otimes
\bigwedge_q^l$, where the last term is zero for $s = 0$. -/
theorem qExtRungE_comp_qExtRungF_one (hq : IsGenericQuantumParameter q)
    {n s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₁ + s = k) (hl : l + s = l₁) (hk₂ : k₁ + 1 = k₂)
    (hl₂ : l₂ + 1 = l₁) :
    qExtRungE q n s k l k₁ l₁ ≫ qExtRungF q n 1 k₁ l₁ k₂ l₂ =
      qExtRungF q n 1 k l (k + 1) (l - 1) ≫
          qExtRungE q n s (k + 1) (l - 1) k₂ l₂ +
        quantumInteger q ((k : ℤ) - l + 1 - s) •
          qExtRungE q n (s - 1) k l k₂ l₂ := by
  have hq' := hq.sub_inv_ne_zero
  rcases s with _ | s
  · obtain rfl : k₁ = k := hk
    obtain rfl : l = l₁ := hl
    obtain rfl : k₂ = k₁ + 1 := hk₂.symm
    obtain rfl : l₂ = l - 1 := by omega
    simp only [qExtRungE_zero, Category.id_comp, Category.comp_id]
    rw [qExtRungE_eq_zero (by omega), smul_zero, add_zero]
  · rw [qExtRungE_succ_comp_qExtRungF_one hq s hk hl hk₂ hl₂, Nat.add_sub_cancel,
      show (k : ℤ) - l + 1 - (s + 1 : ℕ) = (k : ℤ) - l - s by push_cast; ring]

/-! ### The general case -/

/-- The inductive step of the square switch: composing $E^{(s)} F^{(r)}$ with one more rung
$F$ gives $[r + 1]_q E^{(s)} F^{(r + 1)} + [k - l + 2r + 1 - s]_q E^{(s - 1)} F^{(r)}$. -/
private theorem qExtRungF_comp_qExtRungE_comp_qExtRungF_one (hq : IsGenericQuantumParameter q)
    {n r s k l c d k₂ l₂ : ℕ} (hc : c + s = k + r) (hd : d + r = l + s) (hk₂ : c + 1 = k₂)
    (hl₂ : l₂ + 1 = d) :
    (qExtRungF q n r k l (k + r) (l - r) ≫
        qExtRungE q n s (k + r) (l - r) c d) ≫
        qExtRungF q n 1 c d k₂ l₂ =
      quantumInteger q ((r + 1 : ℕ) : ℤ) •
          (qExtRungF q n (r + 1) k l (k + (r + 1)) (l - (r + 1)) ≫
            qExtRungE q n s (k + (r + 1)) (l - (r + 1)) k₂ l₂) +
        quantumInteger q ((k : ℤ) - l + 2 * r + 1 - s) •
          (qExtRungF q n r k l (k + r) (l - r) ≫
            qExtRungE q n (s - 1) (k + r) (l - r) k₂ l₂) := by
  have hq' := hq.sub_inv_ne_zero
  by_cases hr : r ≤ l
  · rw [Category.assoc, qExtRungE_comp_qExtRungF_one hq hc (by omega) hk₂ hl₂,
      Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
      show ((k + r : ℕ) : ℤ) - (l - r : ℕ) + 1 - s = (k : ℤ) - l + 2 * r + 1 - s by omega]
    congr 1
    by_cases hr' : r < l
    · rw [qExtRungF_comp_qExtRungF_one hq.sub_inv_ne_zero rfl (by omega), Linear.smul_comp]
      rfl
    · rw [qExtRungF_eq_zero (r := 1) (k := k + r) (l := l - r) (by omega),
        qExtRungF_eq_zero (r := r + 1) (k := k) (l := l) (by omega)]
      simp only [Limits.zero_comp, Limits.comp_zero, smul_zero]
  · rw [qExtRungF_eq_zero (r := r) (k := k) (l := l) (by omega),
      qExtRungF_eq_zero (r := r + 1) (k := k) (l := l) (by omega)]
    simp only [Limits.zero_comp, smul_zero, add_zero]

/-- Square switch (`eq:commutation`) in the quantum exterior algebra:
$F^{(r)} E^{(s)} = \sum_t \begin{bmatrix} k - l + r - s \\ t \end{bmatrix}_q
E^{(s - t)} F^{(r - t)}$ on $\bigwedge_q^k \otimes \bigwedge_q^l$. -/
theorem qExtRungE_comp_qExtRungF (hq : IsGenericQuantumParameter q)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₁ + s = k) (hl : l + s = l₁) (hk₂ : k₁ + r = k₂)
    (hl₂ : l₂ + r = l₁) :
    qExtRungE q n s k l k₁ l₁ ≫ qExtRungF q n r k₁ l₁ k₂ l₂ =
      ∑ t ∈ range (min r s + 1), qBinom q ((k : ℤ) - l + r - s) t •
        (qExtRungF q n (r - t) k l (k + (r - t)) (l - (r - t)) ≫
          qExtRungE q n (s - t) (k + (r - t)) (l - (r - t)) k₂ l₂) := by
  have hq' := hq.sub_inv_ne_zero
  induction r generalizing k₂ l₂ with
  | zero =>
    obtain rfl : k₁ = k₂ := hk₂
    obtain rfl : l₂ = l₁ := hl₂
    rw [Nat.zero_min, zero_add, range_one, sum_singleton, Nat.sub_self, Nat.add_zero,
      Nat.sub_zero, Nat.sub_zero, qExtRungF_zero, qExtRungF_zero, Category.comp_id,
      Category.id_comp, qBinom_zero_right, one_smul]
  | succ r ih =>
    let term : ℕ → (fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n k₂ ⊗ fundObj K q n l₂) :=
      fun j ↦ qExtRungF q n (r + 1 - j) k l (k + (r + 1 - j)) (l - (r + 1 - j)) ≫
        qExtRungE q n (s - j) (k + (r + 1 - j)) (l - (r + 1 - j)) k₂ l₂
    have hterm : ¬ (r + 1 ≤ s) → term (s + 1) = 0 := fun hle ↦ by
      simp only [term]
      rw [qExtRungE_eq_zero (s := s - (s + 1)) (by omega), Limits.comp_zero]
    have hsplit : ∀ t ∈ range (min r s + 1),
        (qBinom q ((k : ℤ) - l + r - s) t •
          (qExtRungF q n (r - t) k l (k + (r - t)) (l - (r - t)) ≫
            qExtRungE q n (s - t) (k + (r - t)) (l - (r - t)) (k₁ + r) (l₂ + 1))) ≫
          qExtRungF q n 1 (k₁ + r) (l₂ + 1) k₂ l₂ =
        (qBinom q ((k : ℤ) - l + r - s) t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) • term t +
        (qBinom q ((k : ℤ) - l + r - s) t *
          quantumInteger q ((k : ℤ) - l + r - s + r + 1 - t)) • term (t + 1) := by
      intro t ht
      have ht' : t ≤ min r s := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [Linear.smul_comp, qExtRungF_comp_qExtRungE_comp_qExtRungF_one hq (by omega) (by omega)
        (by omega) rfl, smul_add, smul_smul, smul_smul,
        show ((r - t + 1 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) - t by omega,
        show (k : ℤ) - l + 2 * (r - t : ℕ) + 1 - (s - t : ℕ) = (k : ℤ) - l + r - s + r + 1 - t by
          omega]
      simp only [term]
      rw [show r + 1 - t = r - t + 1 by omega, Nat.add_sub_add_right, Nat.sub_add_eq s t 1]
    apply smul_right_injective _
      (quantumInteger_ne_zero hq (show ((r + 1 : ℕ) : ℤ) ≠ 0 by omega))
    dsimp only
    rw [← Linear.comp_smul,
      ← qExtRungF_comp_qExtRungF_one hq.sub_inv_ne_zero (k₁ := k₁ + r) (l₁ := l₂ + 1) rfl rfl,
      ← Category.assoc, ih rfl (by omega), Preadditive.sum_comp, smul_sum, sum_congr rfl hsplit,
      sum_add_distrib, qBinom_switch_sum_step hq.ne_zero ((k : ℤ) - l + r - s) r s term hterm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, show (k : ℤ) - l + (r + 1 : ℕ) - s = (k : ℤ) - l + r - s + 1 by push_cast; ring]

end SquareSwitch

end Papers.arxiv_1210_6437

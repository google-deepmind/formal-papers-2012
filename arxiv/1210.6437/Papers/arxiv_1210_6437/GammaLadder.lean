/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaTagMigrationDual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Ring

/-!
# Bigons and ladder rungs under $\Gamma_n^{\mathrm{free}}$

Verifies under `gammaFree` (`arXiv:1210.6437v4`, §3.2):
- the parallel bigon relation (2.4) (`gammaFree_map_bigon1`);
- square removal (2.9) and its mirror (`gammaFree_map_rungE_comp_rungE`,
  `gammaFree_map_rungF_comp_rungF`), from the corresponding identities
  `qExtRungE_comp_qExtRungE` and `qExtRungF_comp_qExtRungF` in the quantum exterior algebra.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section ParallelBigon

variable {K : Type u} [Field K] {q : K}

/-- Parallel bigon in the quantum exterior algebra: comultiplication followed by multiplication
is a quantum binomial coefficient,
$M \circ M' = \begin{bmatrix} k + l \\ l \end{bmatrix}_q \mathrm{id}$
(`arXiv:1210.6437v4`, Eq. (2.4)). -/
theorem qExtSplit_comp_qExtMerge (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ} (h : k + l = m) :
    qExtSplit q n m k l ≫ qExtMerge q n k l m =
      quantumBinomial q m l • 𝟙 (fundObj K q n m) := by
  subst h
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_ext fun S hS ↦ ?_
  have hterm : ∀ A ∈ powersetCard k S,
      (-1 : K) ^ (k * l) • (-q) ^ (-(invCount (S \ A) A : ℤ)) •
        (qExtMerge q n k l (k + l)).hom.hom
          (FiniteHopfModuleCat.tmul (fundVec (q := q) A) (fundVec (q := q) (S \ A))) =
      (q ^ (-((k : ℤ) * l)) * q ^ (2 * (invCount A (S \ A) : ℤ))) • fundVec (q := q) S := by
    intro A hA'
    obtain ⟨hAS, hA⟩ := mem_powersetCard.mp hA'
    have hd : Disjoint A (S \ A) := disjoint_sdiff_self_right
    have hcard : (S \ A).card = l := by
      rw [card_sdiff_of_subset hAS, hS, hA, Nat.add_sub_cancel_left]
    have hsw := invCount_add_swap hd
    rw [hA, hcard] at hsw
    simp only [qExtMerge_fundVec rfl (.inl hA), hd, ↓reduceIte, union_sdiff_of_subset hAS,
      smul_smul]
    congr 1
    rw [show ∀ s x y : K, s * (y * x) = x * (s * y) from fun s x y ↦ by ring,
      neg_pow_invCount_mul_zpow_swap hq0 hA hcard hd, ← zpow_add₀ hq0]
    congr 1
    zify at hsw
    linarith
  have hbin := qBinom_eq_sum_invCount_subset hq0 S k
  rw [qBinom_natCast_of_ne_zero hq0, hS, Nat.cast_add, add_sub_cancel_left] at hbin
  simp only [FiniteHopfModuleCat.comp_hom_hom_apply, qExtSplit_fundVec rfl,
    FiniteHopfModuleCat.hom_hom_smul, map_sum, smul_sum,
    FiniteHopfModuleCat.smul_hom_hom_apply, FiniteHopfModuleCat.id_hom_hom_apply]
  rw [sum_congr rfl hterm, ← sum_smul]
  congr 1
  rw [← mul_sum, ← hbin]
  have hsymm := quantumBinomial_symm (q := q) (n := k + l) (k := l) (Nat.le_add_left l k)
  rwa [Nat.add_sub_cancel] at hsymm

/-- $\Gamma_n$ respects **Relation (2.4) (`eq:bigon1`)**: a parallel bigon is a quantum binomial
coefficient. -/
theorem gammaFree_map_bigon1 (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (h : k + l = m) (hm : m ≤ n) :
    (gammaFree K q n).map
        (FreeSpider.split K n m k l ≫ FreeSpider.merge K n k l m) =
      (gammaFree K q n).map
        (qBinom q (m : ℤ) l • 𝟙 (FreeSpider.strandObj K n m)) := by
  apply ObjectProperty.hom_ext
  rw [Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id,
    ObjectProperty.FullSubcategory.comp_hom, gammaFree_map_split hq (by omega) (by omega) hm,
    gammaFree_map_merge hq (by omega) (by omega) hm]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% qExtSplit_comp_qExtMerge hq h,
    qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq)]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rfl

end ParallelBigon

section Rungs

variable {K : Type u} [Field K] {q : K}

/-- The identity of $\bigwedge_q^m \mathbb{C}_q^n$ is zero for $m > n$: there is no $m$-element
subset of $\{1, \dots, n\}$. -/
theorem id_fundObj_eq_zero {n m : ℕ} (hm : n < m) :
    𝟙 (fundObj K q n m) = 0 :=
  fundObj_ext fun S hS ↦ by
    have := card_le_univ S
    rw [hS, Fintype.card_fin] at this
    omega

/-- A composite through $\bigwedge_q^a \otimes \bigwedge_q^b$ is zero if $a > n$ or $b > n$. -/
theorem comp_eq_zero_of_fundObj_gt {n a b : ℕ}
    {X Z : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ fundObj K q n a ⊗ fundObj K q n b)
    (g : fundObj K q n a ⊗ fundObj K q n b ⟶ Z) (h : n < a ∨ n < b) : f ≫ g = 0 := by
  have hid : 𝟙 (fundObj K q n a ⊗ fundObj K q n b) = 0 := by
    rcases h with h | h
    · rw [← id_whiskerRight, id_fundObj_eq_zero h, MonoidalPreadditive.zero_whiskerRight]
    · rw [← MonoidalCategory.whiskerLeft_id, id_fundObj_eq_zero h,
        MonoidalPreadditive.whiskerLeft_zero]
  rw [← Category.id_comp g, hid, Limits.zero_comp, Limits.comp_zero]

/-! ### Rungs of size zero -/

/-- The rung $E^{(0)}$ is the identity. -/
theorem qExtRungE_zero (n k l : ℕ) :
    qExtRungE q n 0 k l k l = 𝟙 (fundObj K q n k ⊗ fundObj K q n l) := by
  refine fundObj_tensor_ext fun S T hS _ ↦ ?_
  subst hS
  simp only [qExtRungE, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.id_hom_hom_apply]
  rw [FiniteHopfModuleCat.whiskerRight_hom_hom_tmul, qExtSplit_fundVec (Nat.add_zero _),
    powersetCard_self, sum_singleton]
  simp only [sdiff_self, bot_eq_empty, invCount_empty_left, Nat.cast_zero, neg_zero, zpow_zero,
    one_smul, mul_zero, pow_zero]
  rw [FiniteHopfModuleCat.associator_hom_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul,
    qExtMerge_fundVec (Nat.zero_add l) (.inl card_empty)]
  simp only [disjoint_empty_left, ↓reduceIte, empty_union, invCount_empty_left, pow_zero,
    one_smul]

/-- The rung $F^{(0)}$ is the identity. -/
theorem qExtRungF_zero (n k l : ℕ) :
    qExtRungF q n 0 k l k l = 𝟙 (fundObj K q n k ⊗ fundObj K q n l) := by
  refine fundObj_tensor_ext fun S T _ _ ↦ ?_
  simp only [qExtRungF, FiniteHopfModuleCat.comp_hom_hom_apply,
    FiniteHopfModuleCat.id_hom_hom_apply]
  rw [FiniteHopfModuleCat.whiskerLeft_hom_hom_tmul, qExtSplit_fundVec (Nat.zero_add l),
    powersetCard_zero, sum_singleton]
  simp only [sdiff_empty, invCount_empty_right, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
    zero_mul, pow_zero]
  rw [FiniteHopfModuleCat.associator_inv_hom_hom_tmul,
    FiniteHopfModuleCat.whiskerRight_hom_hom_tmul,
    qExtMerge_fundVec (Nat.add_zero k) (.inr card_empty)]
  simp only [disjoint_empty_right, ↓reduceIte, union_empty, invCount_empty_right, pow_zero,
    one_smul]

/-! ### Square removal (2.9) -/

/-- Square removal (`eq:id1b`) in the quantum exterior algebra:
$E^{(r)} E^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q E^{(r + s)}$. -/
theorem qExtRungE_comp_qExtRungE (hq : q - q⁻¹ ≠ 0) {n r s k l k₁ l₁ k₂ l₂ : ℕ}
    (hk : k₂ + r = k₁) (hl : l + s = l₁) :
    qExtRungE q n s k l k₁ l₁ ≫ qExtRungE q n r k₁ l₁ k₂ l₂ =
      quantumBinomial q (r + s) r • qExtRungE q n (r + s) k l k₂ l₂ := by
  by_cases h : k₁ + s = k ∧ l₁ + r = l₂
  · obtain ⟨hk', hl'⟩ := h
    have hco := qExtSplit_coassoc (q := q) (n := n) (m := s) (b := r + s) (c := k) hk rfl
    have has : fundObj K q n r ◁ qExtMerge q n s l l₁ ≫ qExtMerge q n r l₁ l₂ =
        (α_ _ _ _).inv ≫ qExtMerge q n r s (r + s) ▷ fundObj K q n l ≫
          qExtMerge q n (r + s) l l₂ := by
      rw [qExtMerge_assoc (k := r) (m := l) (b := l₁) (c := l₂) rfl (by omega),
        Iso.inv_hom_id_assoc]
    have hbin : qExtSplit q n (r + s) r s ≫ qExtMerge q n r s (r + s) =
        quantumBinomial q (r + s) r • 𝟙 _ := by
      rw [qExtSplit_comp_qExtMerge hq rfl,
        ← quantumBinomial_symm (q := q) (n := r + s) (k := r) (Nat.le_add_right r s),
        Nat.add_sub_cancel_left]
    calc qExtRungE q n s k l k₁ l₁ ≫ qExtRungE q n r k₁ l₁ k₂ l₂
        = (qExtSplit q n k k₁ s ≫ qExtSplit q n k₁ k₂ r ▷ fundObj K q n s) ▷ fundObj K q n l ≫
            (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫
            fundObj K q n k₂ ◁
              (fundObj K q n r ◁ qExtMerge q n s l l₁ ≫ qExtMerge q n r l₁ l₂) := by
          simp only [qExtRungE, Category.assoc]
          rw [whisker_exchange_assoc]
          monoidal
      _ = qExtSplit q n k k₂ (r + s) ▷ fundObj K q n l ≫ (α_ _ _ _).hom ≫
            fundObj K q n k₂ ◁
              ((qExtSplit q n (r + s) r s ≫ qExtMerge q n r s (r + s)) ▷ fundObj K q n l ≫
                qExtMerge q n (r + s) l l₂) := by
          rw [hco, has]; monoidal
      _ = _ := by
          simp only [hbin, qExtRungE, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rw [qExtRungE_eq_zero (s := r + s) (by omega), smul_zero]
    by_cases h₁ : k₁ + s = k
    · rw [qExtRungE_eq_zero (s := r) (by omega), Limits.comp_zero]
    · rw [qExtRungE_eq_zero (s := s) (by omega), Limits.zero_comp]

/-- Mirror of square removal (`eq:id1b`) in the quantum exterior algebra:
$F^{(r)} F^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q F^{(r + s)}$. -/
theorem qExtRungF_comp_qExtRungF (hq : q - q⁻¹ ≠ 0) {n r s k l k₁ l₁ k₂ l₂ : ℕ}
    (hk : k + s = k₁) (hl : l₂ + r = l₁) :
    qExtRungF q n s k l k₁ l₁ ≫ qExtRungF q n r k₁ l₁ k₂ l₂ =
      quantumBinomial q (r + s) r • qExtRungF q n (r + s) k l k₂ l₂ := by
  by_cases h : l₁ + s = l ∧ k₁ + r = k₂
  · obtain ⟨hl', hk'⟩ := h
    have hco : qExtSplit q n l s l₁ ≫ fundObj K q n s ◁ qExtSplit q n l₁ r l₂ =
        qExtSplit q n l (r + s) l₂ ≫ qExtSplit q n (r + s) s r ▷ fundObj K q n l₂ ≫
          (α_ _ _ _).hom := by
      rw [reassoc_of% qExtSplit_coassoc (n := n) (Nat.add_comm s r) (by omega : r + l₂ = l₁),
        Iso.inv_hom_id, Category.comp_id]
    have has := qExtMerge_assoc (q := q) (n := n) (b := r + s) (c := k₂) hk (Nat.add_comm s r)
    have hbin := qExtSplit_comp_qExtMerge hq (n := n) (Nat.add_comm s r)
    calc qExtRungF q n s k l k₁ l₁ ≫ qExtRungF q n r k₁ l₁ k₂ l₂
        = fundObj K q n k ◁ (qExtSplit q n l s l₁ ≫ fundObj K q n s ◁ qExtSplit q n l₁ r l₂) ≫
            (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
            (qExtMerge q n k s k₁ ▷ fundObj K q n r ≫ qExtMerge q n k₁ r k₂) ▷
              fundObj K q n l₂ := by
          simp only [qExtRungF, Category.assoc]
          rw [← whisker_exchange_assoc]
          monoidal
      _ = fundObj K q n k ◁ qExtSplit q n l (r + s) l₂ ≫ (α_ _ _ _).inv ≫
            (fundObj K q n k ◁ (qExtSplit q n (r + s) s r ≫ qExtMerge q n s r (r + s)) ≫
              qExtMerge q n k (r + s) k₂) ▷ fundObj K q n l₂ := by
          rw [hco, has]; monoidal
      _ = _ := by
          simp only [hbin, qExtRungF, MonoidalLinear.smul_whiskerRight,
            MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [qExtRungF_eq_zero (r := r + s) (by omega), smul_zero]
    by_cases h₁ : l₁ + s = l
    · rw [qExtRungF_eq_zero (r := r) (by omega), Limits.comp_zero]
    · rw [qExtRungF_eq_zero (r := s) (by omega), Limits.zero_comp]

/-- $\Gamma_n$ respects **Relation (2.9) (`eq:id1b`)**, square removal:
$E^{(r)} E^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q E^{(r + s)}$. -/
theorem gammaFree_map_rungE_comp_rungE (hq : q - q⁻¹ ≠ 0)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₂ + r = k₁) (hl : l + s = l₁) :
    (gammaFree K q n).map
        (FreeSpider.rungE K n s k l k₁ l₁ ≫ FreeSpider.rungE K n r k₁ l₁ k₂ l₂) =
      (gammaFree K q n).map
        (qBinom q ((r + s : ℕ) : ℤ) r • FreeSpider.rungE K n (r + s) k l k₂ l₂) := by
  by_cases h : k₁ + s = k ∧ l₁ + r = l₂ ∧ k ≤ n ∧ l₂ ≤ n
  · apply ObjectProperty.hom_ext
    rw [Functor.map_comp, Functor.map_smul, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_rungE hq (by omega) (by omega) (show k₁ ≤ n by omega) (show l₁ ≤ n by omega),
      gammaFree_map_rungE hq (by omega) (by omega) (show k₂ ≤ n by omega) (show l₂ ≤ n by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% qExtRungE_comp_qExtRungE hq hk hl,
      qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq)]
    rw [repSLn_smul_hom, gammaFree_map_rungE hq (by omega) (by omega) (show k₂ ≤ n by omega)
      (show l₂ ≤ n by omega)]
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [FreeSpider.rungE_eq_zero (s := r + s) (by omega), smul_zero]
    by_cases h₁ : k₁ + s = k ∧ k ≤ n ∧ l₁ ≤ n
    · rw [FreeSpider.rungE_eq_zero (s := r) (by omega), Limits.comp_zero]
    · rw [FreeSpider.rungE_eq_zero (s := s) (by omega), Limits.zero_comp]

/-- $\Gamma_n$ respects the mirror image of **Relation (2.9) (`eq:id1b`)**:
$F^{(r)} F^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q F^{(r + s)}$. -/
theorem gammaFree_map_rungF_comp_rungF (hq : q - q⁻¹ ≠ 0)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + s = k₁) (hl : l₂ + r = l₁) :
    (gammaFree K q n).map
        (FreeSpider.rungF K n s k l k₁ l₁ ≫ FreeSpider.rungF K n r k₁ l₁ k₂ l₂) =
      (gammaFree K q n).map
        (qBinom q ((r + s : ℕ) : ℤ) r • FreeSpider.rungF K n (r + s) k l k₂ l₂) := by
  by_cases h : l₁ + s = l ∧ k₁ + r = k₂ ∧ l ≤ n ∧ k₂ ≤ n
  · apply ObjectProperty.hom_ext
    rw [Functor.map_comp, Functor.map_smul, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_rungF hq (by omega) (by omega) (show k₁ ≤ n by omega) (show l₁ ≤ n by omega),
      gammaFree_map_rungF hq (by omega) (by omega) (show k₂ ≤ n by omega) (show l₂ ≤ n by omega)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% qExtRungF_comp_qExtRungF hq hk hl,
      qBinom_natCast_of_ne_zero (ne_zero_of_sub_inv_ne_zero hq)]
    rw [repSLn_smul_hom, gammaFree_map_rungF hq (by omega) (by omega) (show k₂ ≤ n by omega)
      (show l₂ ≤ n by omega)]
    simp only [Linear.smul_comp, Linear.comp_smul]
  · rw [FreeSpider.rungF_eq_zero (r := r + s) (by omega), smul_zero]
    by_cases h₁ : l₁ + s = l ∧ l ≤ n ∧ k₁ ≤ n
    · rw [FreeSpider.rungF_eq_zero (r := r) (by omega), Limits.comp_zero]
    · rw [FreeSpider.rungF_eq_zero (r := s) (by omega), Limits.zero_comp]

/-- $\Gamma_n$ on a rung $E$ followed by a rung $F$, for any labels of the middle strands. -/
theorem gammaFree_map_rungE_comp_rungF_hom (hq : q - q⁻¹ ≠ 0) {n r s k l a b k' l' : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hk' : k' ≤ n) (hl' : l' ≤ n) :
    ((gammaFree K q n).map
        (FreeSpider.rungE K n s k l a b ≫ FreeSpider.rungF K n r a b k' l')).hom =
      (strandTensorIso q n k l hk hl).hom ≫
        (qExtRungE q n s k l a b ≫ qExtRungF q n r a b k' l') ≫
        (strandTensorIso q n k' l' hk' hl').inv := by
  by_cases hab : a ≤ n ∧ b ≤ n
  · rw [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_rungE hq hk hl hab.left hab.right,
      gammaFree_map_rungF hq hab.left hab.right hk' hl']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [comp_eq_zero_of_fundObj_gt (a := a) (b := b) _ _ (by omega),
      FreeSpider.rungE_eq_zero (s := s) (k := k) (l := l) (k' := a) (l' := b) (by omega)]
    simp

/-- $\Gamma_n$ on a rung $F$ followed by a rung $E$, for any labels of the middle strands. -/
theorem gammaFree_map_rungF_comp_rungE_hom (hq : q - q⁻¹ ≠ 0) {n r s k l a b k' l' : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hk' : k' ≤ n) (hl' : l' ≤ n) :
    ((gammaFree K q n).map
        (FreeSpider.rungF K n r k l a b ≫ FreeSpider.rungE K n s a b k' l')).hom =
      (strandTensorIso q n k l hk hl).hom ≫
        (qExtRungF q n r k l a b ≫ qExtRungE q n s a b k' l') ≫
        (strandTensorIso q n k' l' hk' hl').inv := by
  by_cases hab : a ≤ n ∧ b ≤ n
  · rw [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_rungF hq hk hl hab.left hab.right,
      gammaFree_map_rungE hq hab.left hab.right hk' hl']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [comp_eq_zero_of_fundObj_gt (a := a) (b := b) _ _ (by omega),
      FreeSpider.rungF_eq_zero (r := r) (k := k) (l := l) (k' := a) (l' := b) (by omega)]
    simp

end Rungs

end Papers.arxiv_1210_6437

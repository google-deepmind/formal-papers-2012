/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingDotLusztigT

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutation Laws for Lusztig's Generators $T''_{i,-1}$ and $T_i$

Proves the commutation of Lusztig's braid elements with the raising generators in
$\dot{U}^n(\mathfrak{gl}_m)$ (§6.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe
duality*, `arXiv:1210.6437v4`; the relations are those of Lusztig, 39.2.4):

1. `divE_comp_lusztigT''_self`: $T''_{i,-1} E_i \mathbf{1}_{\underline{k}} =
   -q^{\langle \underline{k}, \alpha_i \rangle} F_i T''_{i,-1} \mathbf{1}_{\underline{k}}$.
2. `divE_comp_lusztigT''_adj`: $T''_{j,-1} E_i \mathbf{1}_{\underline{k}} =
   (E_j E_i - q E_i E_j) T''_{j,-1} \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$.
3. `divE_comp_lusztigT''_comp_lusztigT''` and `divE_comp_braidGenT_comp_braidGenT`:
   $T_i T_j E_i \mathbf{1}_{\underline{k}} = E_j T_i T_j \mathbf{1}_{\underline{k}}$ for
   $|i - j| = 1$.

These are the generator cases of Lemma 6.1.3 (naturality of the braiding of
$\dot{U}^n(\mathfrak{gl}_\bullet)$, proved in `BraidingDot`), one of the two ingredients of the
braided structure in Theorem 6.2.1.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LusztigCommutation

open DotUqGlTrunc

variable {K : Type u} [Field K] {q : K} {m n : ℕ}

/-- Shifting the index of a sum over `range (N + 1)` whose summand vanishes at `N + 1`. -/
private theorem sum_range_succ_shift {M : Type*} [AddCommMonoid M] {N : ℕ} (f : ℕ → M)
    (hN : f (N + 1) = 0) :
    ∑ a ∈ range (N + 1), f (a + 1) + f 0 = ∑ a ∈ range (N + 1), f a := by
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, hN, add_zero]

/-- The word $E_i^{(A)} F_i^{(B)} E_i \mathbf{1}_{\underline{k}}$ in terms of the words
$E_i^{(A')} F_i^{(B')} \mathbf{1}_{\underline{k}}$. -/
private theorem divE_one_comp_divF_comp_divE (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1))
    (A B : ℕ) (k l : GlWeight m) :
    divE (q := q) (n := n) i 1 k (k + simpleRoot i) ≫
        divF i B (k + simpleRoot i) (k + simpleRoot i - B • simpleRoot i) ≫
        divE i A (k + simpleRoot i - B • simpleRoot i) l =
      quantumInteger q ((A + 1 : ℕ) : ℤ) •
          (divF i B k (k - B • simpleRoot i) ≫ divE i (A + 1) (k - B • simpleRoot i) l) -
        if 0 < B then
          quantumInteger q (weightPairing k i + 1 - (B : ℤ)) •
            (divF i (B - 1) k (k - (B - 1) • simpleRoot i) ≫
              divE i A (k - (B - 1) • simpleRoot i) l)
        else 0 := by
  cases B with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero]
    rw [show k + simpleRoot i - 0 • simpleRoot i = k + simpleRoot i by simp,
      show k - 0 • simpleRoot i = k by simp, divF_zero, divF_zero, Category.id_comp,
      Category.id_comp, divE_one_comp_divE hq i A l rfl]
  | succ B =>
    have hw : k + simpleRoot i - (B + 1) • simpleRoot i = k - B • simpleRoot i := by
      rw [succ_nsmul]
      abel
    have h := eq_sub_of_add_eq
      (divF_succ_comp_divE_one (n := n) hq i B (k := k) (k - B • simpleRoot i) rfl rfl).symm
    simp only [Nat.succ_pos, ↓reduceIte]
    rw [Nat.add_sub_cancel, hw, ← Category.assoc, h, Preadditive.sub_comp, Category.assoc,
      divE_one_comp_divE hq i A l (by rw [succ_nsmul]; abel), Linear.comp_smul, Linear.smul_comp,
      show weightPairing k i + 1 - ((B + 1 : ℕ) : ℤ) = weightPairing k i - (B : ℤ) by
        push_cast; ring]

/-- The word $F_i E_i^{(A)} \mathbf{1}_{\underline{k}}$ in terms of the words
$E_i^{(A')} F_i \mathbf{1}_{\underline{k}}$ and $E_i^{(A')} \mathbf{1}_{\underline{k}}$. -/
private theorem divE_comp_divF_one (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1))
    (A : ℕ) (k l : GlWeight m) :
    divE (q := q) (n := n) i A k (k + A • simpleRoot i) ≫ divF i 1 (k + A • simpleRoot i) l =
      divF i 1 k (k - simpleRoot i) ≫ divE i A (k - simpleRoot i) l -
        if 0 < A then
          quantumInteger q (weightPairing k i + (A : ℤ) - 1) • divE i (A - 1) k l
        else 0 := by
  cases A with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte, sub_zero]
    rw [show k + 0 • simpleRoot i = k by simp, divE_zero, Category.id_comp,
      divF_comp_divE_zero i i 1 l (by simp)]
  | succ A =>
    simp only [Nat.succ_pos, ↓reduceIte]
    rw [Nat.add_sub_cancel,
      eq_sub_of_add_eq (divF_one_comp_divE_succ (n := n) hq i A (k := k) l rfl rfl).symm,
      show weightPairing k i + ((A + 1 : ℕ) : ℤ) - 1 = weightPairing k i + (A : ℤ) by
        push_cast; ring]

/-- Both sides of `divE_comp_lusztigT''_self` in terms of the words
$E_i^{(A)} F_i^{(B)} \mathbf{1}_{\underline{k}}$: the left side. -/
private theorem divE_comp_lusztigT''_self_eq_sum (hq : q - q⁻¹ ≠ 0)
    (i : Fin (m - 1)) (k l : GlWeight m) :
    divE (q := q) (n := n) i 1 k (k + simpleRoot i) ≫ lusztigT'' i (k + simpleRoot i) l =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1),
        if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
          ((-q) ^ (-(B : ℤ)) * -(q ^ (-((A : ℤ) + 1)))) •
            (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
        else 0 := by
  have h0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let f : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
      ((-q) ^ (-(B : ℤ)) * quantumInteger q (A : ℤ)) •
        (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
    else 0
  let g : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if 0 < B ∧ -(A : ℤ) + (B : ℤ) = weightPairing k i + 2 then
      ((-q) ^ (-(B : ℤ)) * quantumInteger q (weightPairing k i + 1 - (B : ℤ))) •
        (divF i (B - 1) k (k - (B - 1) • simpleRoot i) ≫
          divE i A (k - (B - 1) • simpleRoot i) l)
    else 0
  have hterm : divE (q := q) (n := n) i 1 k (k + simpleRoot i) ≫
      lusztigT'' i (k + simpleRoot i) l =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), (f (A + 1) B - g A B) := by
    rw [lusztigT''_eq_sum_sum_divF_comp_divE (ne_zero_of_sub_inv_ne_zero hq) (Nat.le_succ n),
      Preadditive.comp_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [Preadditive.comp_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [f, g, weightPairing_add_simpleRoot_self]
    by_cases h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 2
    · have h' : -((A + 1 : ℕ) : ℤ) + (B : ℤ) = weightPairing k i + 1 := by push_cast; linarith
      simp only [h, h', ↓reduceIte, and_true]
      rw [Linear.comp_smul, divE_one_comp_divF_comp_divE hq, smul_sub, smul_smul]
      split_ifs
      · rw [smul_smul]
      · rw [smul_zero]
    · have h' : ¬ -((A + 1 : ℕ) : ℤ) + (B : ℤ) = weightPairing k i + 1 := by
        push_cast; intro h'; exact h (by linarith)
      simp only [h, h', ↓reduceIte, and_false, Limits.comp_zero, sub_zero]
  have hf0 (B : ℕ) : f 0 B = 0 := by
    simp only [f, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul, ite_self]
  have hfN (B : ℕ) : f (n + 1 + 1) B = 0 := by
    simp only [f, divE_eq_zero_of_gt i (show n < n + 1 + 1 by omega), Limits.comp_zero,
      smul_zero, ite_self]
  have hg0 (A : ℕ) : g A 0 = 0 := by
    simp only [g, lt_self_iff_false, false_and, ↓reduceIte]
  have hgN (A : ℕ) : g A (n + 1 + 1) = 0 := by
    simp only [g, divF_eq_zero_of_gt i (show n < n + 1 + 1 - 1 by omega), Limits.zero_comp,
      smul_zero, ite_self]
  have hgs (A B : ℕ) : g A (B + 1) =
      if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-q) ^ (-((B : ℤ) + 1)) * quantumInteger q (weightPairing k i - (B : ℤ))) •
          (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
      else 0 := by
    simp only [g, Nat.succ_pos, true_and, Nat.cast_add, Nat.cast_one]
    rw [Nat.add_sub_cancel,
      show weightPairing k i + 1 - ((B : ℤ) + 1) = weightPairing k i - (B : ℤ) by ring]
    exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  have e1 : ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), f (A + 1) B =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), f A B := by
    rw [← sum_range_succ_shift (fun A ↦ ∑ B ∈ range (n + 1 + 1), f A B)
      (sum_eq_zero fun B _ ↦ hfN B), sum_eq_zero (fun B _ ↦ hf0 B), add_zero]
  have e2 (A : ℕ) : ∑ B ∈ range (n + 1 + 1), g A B = ∑ B ∈ range (n + 1 + 1), g A (B + 1) := by
    rw [← sum_range_succ_shift (g A) (hgN A), hg0, add_zero]
  simp only [hterm, sum_sub_distrib, e1, e2, hgs]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  simp only [f]
  split_ifs with h
  · rw [← sub_smul]
    congr 1
    have e3 := quantumInteger_sub_q_inv_succ hq (A : ℤ)
    rw [show weightPairing k i - (B : ℤ) = -((A : ℤ) + 1) by linarith, quantumInteger_neg,
      neg_add (B : ℤ), zpow_add₀ (neg_ne_zero.mpr h0), zpow_neg_one, inv_neg]
    linear_combination (-q) ^ (-(B : ℤ)) * e3
  · rw [sub_zero]

/-- Both sides of `divE_comp_lusztigT''_self` in terms of the words
$E_i^{(A)} F_i^{(B)} \mathbf{1}_{\underline{k}}$: the right side. -/
private theorem lusztigT''_comp_divF_self_eq_sum (hq : q - q⁻¹ ≠ 0)
    (i : Fin (m - 1)) (k l : GlWeight m) :
    (-(q ^ weightPairing k i)) •
        (lusztigT'' (q := q) (n := n) i k (swapWeight i k) ≫ divF i 1 (swapWeight i k) l) =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1),
        if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
          ((-q) ^ (-(B : ℤ)) * -(q ^ (-((A : ℤ) + 1)))) •
            (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
        else 0 := by
  have h0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let f : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
      ((-q) ^ (1 - (B : ℤ)) * quantumInteger q (B : ℤ)) •
        (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
    else 0
  let g : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if 0 < A ∧ -(A : ℤ) + (B : ℤ) = weightPairing k i then
      ((-q) ^ (-(B : ℤ)) * quantumInteger q (-(B : ℤ) - 1)) •
        (divF i B k (k - B • simpleRoot i) ≫ divE i (A - 1) (k - B • simpleRoot i) l)
    else 0
  have hterm : lusztigT'' (q := q) (n := n) i k (swapWeight i k) ≫
      divF i 1 (swapWeight i k) l =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), (f A (B + 1) - g A B) := by
    rw [lusztigT''_eq_sum_sum_divF_comp_divE (ne_zero_of_sub_inv_ne_zero hq) (Nat.le_succ n),
      Preadditive.sum_comp]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [Preadditive.sum_comp]
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [f, g]
    by_cases h : -(A : ℤ) + (B : ℤ) = weightPairing k i
    · have h' : -(A : ℤ) + ((B + 1 : ℕ) : ℤ) = weightPairing k i + 1 := by push_cast; linarith
      simp only [h, h', ↓reduceIte, and_true]
      rw [Linear.smul_comp, Category.assoc, ← swapWeight_eq_sub_add i k h, divE_comp_divF_one hq,
        Preadditive.comp_sub, divF_comp_divF_one_assoc hq i B _ rfl, Linear.smul_comp, smul_sub,
        smul_smul, show k - B • simpleRoot i - simpleRoot i = k - (B + 1) • simpleRoot i by
          rw [succ_nsmul]; abel,
        weightPairing_sub_simpleRoot,
        show weightPairing k i - 2 * (B : ℤ) + (A : ℤ) - 1 = -(B : ℤ) - 1 by linarith,
        show (1 : ℤ) - ((B + 1 : ℕ) : ℤ) = -(B : ℤ) by push_cast; ring]
      split_ifs
      · rw [Linear.comp_smul, smul_smul]
      · rw [Limits.comp_zero, smul_zero]
    · have h' : ¬ -(A : ℤ) + ((B + 1 : ℕ) : ℤ) = weightPairing k i + 1 := by
        push_cast; intro h'; exact h (by linarith)
      simp only [h, h', ↓reduceIte, and_false, Limits.zero_comp, sub_zero]
  have hf0 (A : ℕ) : f A 0 = 0 := by
    simp only [f, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul, ite_self]
  have hfN (A : ℕ) : f A (n + 1 + 1) = 0 := by
    simp only [f, divF_eq_zero_of_gt i (show n < n + 1 + 1 by omega), Limits.zero_comp,
      smul_zero, ite_self]
  have hg0 (B : ℕ) : g 0 B = 0 := by
    simp only [g, lt_self_iff_false, false_and, ↓reduceIte]
  have hgN (B : ℕ) : g (n + 1 + 1) B = 0 := by
    simp only [g, divE_eq_zero_of_gt i (show n < n + 1 + 1 - 1 by omega), Limits.comp_zero,
      smul_zero, ite_self]
  have hgs (A B : ℕ) : g (A + 1) B =
      if -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-q) ^ (-(B : ℤ)) * quantumInteger q (-(B : ℤ) - 1)) •
          (divF i B k (k - B • simpleRoot i) ≫ divE i A (k - B • simpleRoot i) l)
      else 0 := by
    simp only [g, Nat.succ_pos, true_and, Nat.cast_add, Nat.cast_one]
    rw [Nat.add_sub_cancel]
    exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
  have e1 (A : ℕ) : ∑ B ∈ range (n + 1 + 1), f A (B + 1) = ∑ B ∈ range (n + 1 + 1), f A B := by
    rw [← sum_range_succ_shift (f A) (hfN A), hf0, add_zero]
  have e2 : ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), g A B =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), g (A + 1) B := by
    rw [← sum_range_succ_shift (fun A ↦ ∑ B ∈ range (n + 1 + 1), g A B)
      (sum_eq_zero fun B _ ↦ hgN B), sum_eq_zero (fun B _ ↦ hg0 B), add_zero]
  simp only [hterm, sum_sub_distrib, e1, e2, hgs]
  rw [← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  simp only [f]
  split_ifs with h
  · rw [← sub_smul, smul_smul]
    congr 1
    have e3 := quantumInteger_sub_q_inv_succ hq (B : ℤ)
    have e4 : q ^ (-((A : ℤ) + 1)) = q ^ weightPairing k i * q ^ (-(B : ℤ)) := by
      rw [← zpow_add₀ h0]; congr 1; linarith
    have e5 : q ^ (-((B : ℤ) + 1)) = q ^ (-(B : ℤ)) * q⁻¹ := by
      rw [neg_add, zpow_add₀ h0, zpow_neg_one]
    have e6 : q * q⁻¹ = 1 := mul_inv_cancel₀ h0
    rw [show -(B : ℤ) - 1 = -((B : ℤ) + 1) by ring, quantumInteger_neg, sub_eq_add_neg (1 : ℤ),
      zpow_add₀ (neg_ne_zero.mpr h0), zpow_one, e4]
    linear_combination q ^ weightPairing k i * (-q) ^ (-(B : ℤ)) *
      (q * e3 + (quantumInteger q ((B : ℤ) + 1) - q ^ (-(B : ℤ))) * e6 - q * e5)
  · rw [sub_zero, smul_zero]

/-- Commutation of $T''_{i,-1}$ with the raising generator of the same index:
$T''_{i,-1} E_i \mathbf{1}_{\underline{k}} = -q^{\langle \underline{k}, \alpha_i \rangle}
F_i T''_{i,-1} \mathbf{1}_{\underline{k}}$ (Lusztig, 5.2.4). -/
theorem divE_comp_lusztigT''_self (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1))
    {k a b : GlWeight m} (l : GlWeight m) (ha : a = k + simpleRoot i)
    (hb : b = swapWeight i k) :
    divE (q := q) (n := n) i 1 k a ≫ lusztigT'' i a l =
      (-(q ^ weightPairing k i)) • (lusztigT'' i k b ≫ divF i 1 b l) := by
  subst ha hb
  exact (divE_comp_lusztigT''_self_eq_sum hq i k l).trans
    (lusztigT''_comp_divF_self_eq_sum hq i k l).symm

/-- The word $E_i F_i^{(B)} \mathbf{1}_{\underline{k}}$ in terms of the words
$F_i^{(B')} E_i \mathbf{1}_{\underline{k}}$ and $F_i^{(B')} \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
private theorem divF_comp_divE_one (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1))
    (B : ℕ) (k l : GlWeight m) :
    divF (q := q) (n := n) i B k (k - B • simpleRoot i) ≫ divE i 1 (k - B • simpleRoot i) l =
      divE i 1 k (k + simpleRoot i) ≫ divF i B (k + simpleRoot i) l +
        if 0 < B then
          quantumInteger q (weightPairing k i + 1 - (B : ℤ)) • divF i (B - 1) k l
        else 0 := by
  cases B with
  | zero =>
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    rw [show k - 0 • simpleRoot i = k by simp, divF_zero, Category.id_comp,
      divE_comp_divF_zero i i 1 l (by simp)]
  | succ B =>
    simp only [Nat.succ_pos, ↓reduceIte]
    rw [Nat.add_sub_cancel, divF_succ_comp_divE_one hq i B l rfl rfl,
      show weightPairing k i + 1 - ((B + 1 : ℕ) : ℤ) = weightPairing k i - (B : ℤ) by
        push_cast; ring]

/-- The word $F_j^{(B)} E_j^{(A)} E_i \mathbf{1}_{\underline{k}}$. -/
private def wordL (i j : Fin (m - 1)) (A B : ℕ) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  divE i 1 k (k + simpleRoot i) ≫
    divE j A (k + simpleRoot i) (k + simpleRoot i + A • simpleRoot j) ≫
    divF j B (k + simpleRoot i + A • simpleRoot j) l

/-- The word $F_j^{(B)} E_i E_j^{(A)} \mathbf{1}_{\underline{k}}$. -/
private def wordM (i j : Fin (m - 1)) (A B : ℕ) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  divE j A k (k + A • simpleRoot j) ≫
    divE i 1 (k + A • simpleRoot j) (k + simpleRoot i + A • simpleRoot j) ≫
    divF j B (k + simpleRoot i + A • simpleRoot j) l

/-- A summand $E_j^{(a)} F_j^{(b)} \mathbf{1}_{\underline{k}}$ of $T''_{j,-1}$ followed by
$E_j E_i - q E_i E_j$, for $|i - j| = 1$, in terms of the words `wordL` and `wordM`. -/
private theorem divE_comp_divF_comp_adj (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {a b : ℕ} {k : GlWeight m} (l : GlWeight m)
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k j) :
    divE (q := q) (n := n) j a k (k + a • simpleRoot j) ≫
        divF j b (k + a • simpleRoot j) (k + a • simpleRoot j - b • simpleRoot j) ≫
        (divE i 1 (k + a • simpleRoot j - b • simpleRoot j)
              (k + a • simpleRoot j - b • simpleRoot j + simpleRoot i) ≫
            divE j 1 (k + a • simpleRoot j - b • simpleRoot j + simpleRoot i) l -
          q • (divE j 1 (k + a • simpleRoot j - b • simpleRoot j)
              (k + a • simpleRoot j - b • simpleRoot j + simpleRoot j) ≫
            divE i 1 (k + a • simpleRoot j - b • simpleRoot j + simpleRoot j) l)) =
      wordL i j (a + 1) b k l + (-(q ^ ((a : ℤ) + 1))) • wordM i j (a + 1) b k l +
        if 0 < b then (-(q ^ ((a : ℤ) + 1))) • wordM i j a (b - 1) k l else 0 := by
  have hij : i ≠ j := by rintro rfl; omega
  have hp : weightPairing (k + simpleRoot i) j = weightPairing k j - 1 := by
    simpa using weightPairing_add_simpleRoot_adj k hadj
  have e := quantumInteger_mul_q_sub_pred hq.sub_inv_ne_zero ((a : ℤ) + 1)
  rw [add_sub_cancel_right] at e
  have hx : k + a • simpleRoot j + 1 • simpleRoot i = k + simpleRoot i + a • simpleRoot j := by
    rw [one_nsmul]; abel
  have hy : k + simpleRoot i + a • simpleRoot j + simpleRoot j =
      k + simpleRoot i + (a + 1) • simpleRoot j := by
    rw [succ_nsmul, add_assoc]
  have hz : k + a • simpleRoot j + simpleRoot j = k + (a + 1) • simpleRoot j := by
    rw [succ_nsmul, add_assoc]
  -- The first term `E_j E_i F_j^{(b)} E_j^{(a)}`.
  have h1 : divE (q := q) (n := n) j a k (k + a • simpleRoot j) ≫
      divF j b (k + a • simpleRoot j) (k + a • simpleRoot j - b • simpleRoot j) ≫
      divE i 1 (k + a • simpleRoot j - b • simpleRoot j)
        (k + a • simpleRoot j - b • simpleRoot j + simpleRoot i) ≫
      divE j 1 (k + a • simpleRoot j - b • simpleRoot j + simpleRoot i) l =
      quantumInteger q (a : ℤ) • wordM i j (a + 1) b k l + wordL i j (a + 1) b k l +
        if 0 < b then quantumInteger q (a : ℤ) • wordM i j a (b - 1) k l else 0 := by
    rw [divF_comp_divE_of_ne_assoc hij 1 b _ rfl hx.symm,
      show k + a • simpleRoot j - b • simpleRoot j + simpleRoot i =
        k + simpleRoot i + a • simpleRoot j - b • simpleRoot j by abel,
      divF_comp_divE_one hq.sub_inv_ne_zero, Preadditive.comp_add, Preadditive.comp_add,
      divE_serre_right_assoc hq hadj a _ rfl (by abel) rfl rfl, hy, weightPairing_add_simpleRoot,
      hp, show weightPairing k j - 1 + 2 * (a : ℤ) + 1 - (b : ℤ) = (a : ℤ) by linarith]
    simp only [wordL, wordM, Preadditive.add_comp, Linear.smul_comp, Category.assoc]
    split_ifs
    · rw [Linear.comp_smul, Linear.comp_smul]
    · rw [Limits.comp_zero, Limits.comp_zero]
  -- The second term `E_i E_j F_j^{(b)} E_j^{(a)}`.
  have h2 : divE (q := q) (n := n) j a k (k + a • simpleRoot j) ≫
      divF j b (k + a • simpleRoot j) (k + a • simpleRoot j - b • simpleRoot j) ≫
      divE j 1 (k + a • simpleRoot j - b • simpleRoot j)
        (k + a • simpleRoot j - b • simpleRoot j + simpleRoot j) ≫
      divE i 1 (k + a • simpleRoot j - b • simpleRoot j + simpleRoot j) l =
      quantumInteger q ((a : ℤ) + 1) • wordM i j (a + 1) b k l +
        if 0 < b then quantumInteger q ((a : ℤ) + 1) • wordM i j a (b - 1) k l else 0 := by
    rw [divF_comp_divE_one_assoc hq.sub_inv_ne_zero, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc,
      divE_comp_divE_one_assoc hq.sub_inv_ne_zero j a _ rfl,
      divF_comp_divE_of_ne hij 1 b l (by abel)
        (show k + simpleRoot i + (a + 1) • simpleRoot j = _ by rw [succ_nsmul, one_nsmul]; abel),
      hz, weightPairing_add_simpleRoot,
      show weightPairing k j + 2 * (a : ℤ) + 1 - (b : ℤ) = (a : ℤ) + 1 by linarith]
    simp only [wordM, Linear.smul_comp, Nat.cast_add, Nat.cast_one]
    by_cases hb : 0 < b
    · have hb1 : k + a • simpleRoot j - b • simpleRoot j + simpleRoot j =
          k + a • simpleRoot j - (b - 1) • simpleRoot j := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.mpr hb
        rw [Nat.add_sub_cancel, succ_nsmul]
        abel
      simp only [hb, ↓reduceIte, Linear.smul_comp, Linear.comp_smul]
      rw [divF_comp_divE_of_ne hij 1 (b - 1) l hb1 hx.symm]
    · simp only [hb, ↓reduceIte, Limits.zero_comp, Limits.comp_zero]
  simp only [Preadditive.comp_sub, Linear.comp_smul]
  rw [h1, h2, show -(q ^ ((a : ℤ) + 1)) =
    quantumInteger q (a : ℤ) - q * quantumInteger q ((a : ℤ) + 1) by linear_combination e]
  split_ifs <;> module

private theorem wordL_zero (i j : Fin (m - 1)) (B : ℕ) (k l : GlWeight m) :
    wordL (q := q) (n := n) i j 0 B k l = wordM i j 0 B k l := by
  simp only [wordL, wordM]
  rw [show k + simpleRoot i + 0 • simpleRoot j = k + simpleRoot i by simp,
    show k + 0 • simpleRoot j = k by simp, divE_zero, divE_zero, Category.id_comp,
    Category.id_comp]

/-- Commutation of $T''_{j,-1}$ with an adjacent raising generator $E_i$, $|i - j| = 1$:
$T''_{j,-1} E_i \mathbf{1}_{\underline{k}} = (E_j E_i - q E_i E_j) T''_{j,-1}
\mathbf{1}_{\underline{k}}$ (Lusztig, 39.2.4). -/
theorem divE_comp_lusztigT''_adj (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {k a b c d : GlWeight m} (l : GlWeight m)
    (ha : a = k + simpleRoot i) (hb : b = swapWeight j k) (hc : c = b + simpleRoot i)
    (hd : d = b + simpleRoot j) :
    divE (q := q) (n := n) i 1 k a ≫ lusztigT'' j a l =
      lusztigT'' j k b ≫
        (divE i 1 b c ≫ divE j 1 c l - q • (divE j 1 b d ≫ divE i 1 d l)) := by
  subst ha hb hc hd
  have h0 : q ≠ 0 := hq.ne_zero
  have hp : weightPairing (k + simpleRoot i) j = weightPairing k j - 1 := by
    simpa using weightPairing_add_simpleRoot_adj k hadj
  let fL : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if -(A : ℤ) + (B : ℤ) = weightPairing k j - 1 then
      (-q) ^ (-(B : ℤ)) • wordL i j A B k l
    else 0
  let fM : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if -(A : ℤ) + (B : ℤ) = weightPairing k j - 1 then
      ((-q) ^ (-(B : ℤ)) * -(q ^ (A : ℤ))) • wordM i j A B k l
    else 0
  let gM : ℕ → ℕ → (dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) := fun A B ↦
    if 0 < B ∧ -(A : ℤ) + (B : ℤ) = weightPairing k j then
      ((-q) ^ (-(B : ℤ)) * -(q ^ ((A : ℤ) + 1))) • wordM i j A (B - 1) k l
    else 0
  have hL : divE (q := q) (n := n) i 1 k (k + simpleRoot i) ≫
      lusztigT'' j (k + simpleRoot i) l =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), fL A B := by
    rw [lusztigT''_eq_sum_sum_divE_comp_divF hq.ne_zero (Nat.le_succ n), Preadditive.comp_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [Preadditive.comp_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [fL, hp, wordL]
    split_ifs
    · rw [Linear.comp_smul]
    · rw [Limits.comp_zero]
  have hR : lusztigT'' (q := q) (n := n) j k (swapWeight j k) ≫
      (divE i 1 (swapWeight j k) (swapWeight j k + simpleRoot i) ≫
          divE j 1 (swapWeight j k + simpleRoot i) l -
        q • (divE j 1 (swapWeight j k) (swapWeight j k + simpleRoot j) ≫
          divE i 1 (swapWeight j k + simpleRoot j) l)) =
      ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1),
        (fL (A + 1) B + fM (A + 1) B + gM A B) := by
    rw [lusztigT''_eq_sum_sum_divE_comp_divF hq.ne_zero (Nat.le_succ n), Preadditive.sum_comp]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [Preadditive.sum_comp]
    refine sum_congr rfl fun B _ ↦ ?_
    simp only [fL, fM, gM]
    by_cases h : -(A : ℤ) + (B : ℤ) = weightPairing k j
    · have h' : -((A : ℤ) + 1) + (B : ℤ) = weightPairing k j - 1 := by linarith
      simp only [h, h', ↓reduceIte, and_true, Nat.cast_add, Nat.cast_one]
      rw [Linear.smul_comp, Category.assoc, ← swapWeight_eq_add_sub j k h,
        divE_comp_divF_comp_adj hq hadj l h, smul_add, smul_add, smul_smul]
      split_ifs
      · rw [smul_smul]
      · rw [smul_zero]
    · have h' : ¬ -((A : ℤ) + 1) + (B : ℤ) = weightPairing k j - 1 := fun h' ↦ h (by linarith)
      simp only [h, h', ↓reduceIte, and_false, Limits.zero_comp, add_zero, Nat.cast_add,
        Nat.cast_one]
  have hfLN (B : ℕ) : fL (n + 1 + 1) B = 0 := by
    simp only [fL, wordL, divE_eq_zero_of_gt j (show n < n + 1 + 1 by omega), Limits.zero_comp,
      Limits.comp_zero, smul_zero, ite_self]
  have hfMN (B : ℕ) : fM (n + 1 + 1) B = 0 := by
    simp only [fM, wordM, divE_eq_zero_of_gt j (show n < n + 1 + 1 by omega), Limits.zero_comp,
      smul_zero, ite_self]
  have hg0 (A : ℕ) : gM A 0 = 0 := by
    simp only [gM, lt_self_iff_false, false_and, ↓reduceIte]
  have hgN (A : ℕ) : gM A (n + 1 + 1) = 0 := by
    simp only [gM, wordM, divF_eq_zero_of_gt j (show n < n + 1 + 1 - 1 by omega),
      Limits.comp_zero, smul_zero, ite_self]
  have hgs (A B : ℕ) : gM A (B + 1) = -fM A B := by
    simp only [gM, fM, Nat.succ_pos, true_and, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    by_cases h : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1
    · have h' : -(A : ℤ) + ((B : ℤ) + 1) = weightPairing k j := by linarith
      simp only [h, h', ↓reduceIte, ← neg_smul]
      congr 1
      rw [neg_add (B : ℤ), zpow_add₀ (neg_ne_zero.mpr h0), zpow_neg_one, zpow_add₀ h0, zpow_one,
        inv_neg]
      linear_combination (-q) ^ (-(B : ℤ)) * q ^ (A : ℤ) * mul_inv_cancel₀ h0
    · have h' : ¬ -(A : ℤ) + ((B : ℤ) + 1) = weightPairing k j := fun h' ↦ h (by linarith)
      simp only [h, h', ↓reduceIte, neg_zero]
  have h0sum (B : ℕ) : fL 0 B + fM 0 B = 0 := by
    simp only [fL, fM, wordL_zero, Nat.cast_zero, zpow_zero, mul_neg, mul_one, neg_smul]
    split_ifs
    · rw [add_neg_cancel]
    · rw [add_zero]
  have e1 : ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), fL (A + 1) B +
      ∑ B ∈ range (n + 1 + 1), fL 0 B = ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), fL A B :=
    sum_range_succ_shift (fun A ↦ ∑ B ∈ range (n + 1 + 1), fL A B) (sum_eq_zero fun B _ ↦ hfLN B)
  have e2 : ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), fM (A + 1) B +
      ∑ B ∈ range (n + 1 + 1), fM 0 B = ∑ A ∈ range (n + 1 + 1), ∑ B ∈ range (n + 1 + 1), fM A B :=
    sum_range_succ_shift (fun A ↦ ∑ B ∈ range (n + 1 + 1), fM A B) (sum_eq_zero fun B _ ↦ hfMN B)
  have e3 (A : ℕ) : ∑ B ∈ range (n + 1 + 1), gM A B = -∑ B ∈ range (n + 1 + 1), fM A B := by
    rw [← sum_range_succ_shift (gM A) (hgN A), hg0, add_zero]
    simp only [hgs, sum_neg_distrib]
  have e4 : ∑ B ∈ range (n + 1 + 1), fL 0 B + ∑ B ∈ range (n + 1 + 1), fM 0 B = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun B _ ↦ h0sum B
  rw [hL, hR]
  simp only [sum_add_distrib, e3, sum_neg_distrib]
  rw [← e1, ← e2, eq_neg_of_add_eq_zero_left e4]
  abel

/-- For $|i - j| = 1$, the commutator of $F_i$ with $E_j E_i - q E_i E_j$:
$(E_j E_i - q E_i E_j) F_i \mathbf{1}_{\underline{k}} - F_i (E_j E_i - q E_i E_j)
\mathbf{1}_{\underline{k}} = -q^{\langle \underline{k}, \alpha_i \rangle} E_j
\mathbf{1}_{\underline{k}}$. -/
private theorem divF_comp_adj_sub_adj_comp_divF (hq : q - q⁻¹ ≠ 0)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k l : GlWeight m) :
    divF (q := q) (n := n) i 1 k (k - simpleRoot i) ≫
          (divE j 1 (k - simpleRoot i) (k - simpleRoot i + simpleRoot j) ≫
              divE i 1 (k - simpleRoot i + simpleRoot j) l -
            q • (divE i 1 (k - simpleRoot i) (k - simpleRoot i + simpleRoot i) ≫
              divE j 1 (k - simpleRoot i + simpleRoot i) l)) -
        (divE j 1 k (k + simpleRoot j) ≫
              divE i 1 (k + simpleRoot j) (k + simpleRoot j + simpleRoot i) -
            q • (divE i 1 k (k + simpleRoot i) ≫
              divE j 1 (k + simpleRoot i) (k + simpleRoot j + simpleRoot i))) ≫
          divF i 1 (k + simpleRoot j + simpleRoot i) l =
      (-(q ^ weightPairing k i)) • divE j 1 k l := by
  have hij : i ≠ j := by rintro rfl; omega
  have hpj : weightPairing (k + simpleRoot j) i = weightPairing k i - 1 := by
    simpa using weightPairing_add_simpleRoot_adj k hadj.symm
  have e := quantumInteger_mul_q_sub_pred hq (weightPairing k i)
  have z1 : divF (q := q) (n := n) i 1 k (k - simpleRoot i) ≫
      divE j 1 (k - simpleRoot i) (k - simpleRoot i + simpleRoot j) ≫
      divE i 1 (k - simpleRoot i + simpleRoot j) l =
      divE j 1 k (k + simpleRoot j) ≫
          divE i 1 (k + simpleRoot j) (k + simpleRoot j + simpleRoot i) ≫
          divF i 1 (k + simpleRoot j + simpleRoot i) l +
        quantumInteger q (weightPairing k i - 1) • divE j 1 k l := by
    rw [divF_comp_divE_of_ne_assoc hij.symm 1 1 _ (by rw [one_nsmul]) (by rw [one_nsmul] : _ = _),
      divF_succ_comp_divE_one hq i 0 l (by rw [zero_add, one_nsmul]; abel) rfl,
      Preadditive.comp_add, Linear.comp_smul, divE_comp_divF_zero j i 1 l (by rw [one_nsmul]),
      hpj, Nat.cast_zero, sub_zero]
  have z2 : divF (q := q) (n := n) i 1 k (k - simpleRoot i) ≫
      divE i 1 (k - simpleRoot i) (k - simpleRoot i + simpleRoot i) ≫
      divE j 1 (k - simpleRoot i + simpleRoot i) l =
      divE i 1 k (k + simpleRoot i) ≫
          divE j 1 (k + simpleRoot i) (k + simpleRoot j + simpleRoot i) ≫
          divF i 1 (k + simpleRoot j + simpleRoot i) l +
        quantumInteger q (weightPairing k i) • divE j 1 k l := by
    rw [show k - simpleRoot i + simpleRoot i = k by abel,
      divF_succ_comp_divE_one_assoc hq i 0 _ (by rw [zero_add, one_nsmul]) rfl,
      Preadditive.add_comp, Category.assoc, Linear.smul_comp, divF_zero, Category.id_comp,
      divF_comp_divE_of_ne hij.symm 1 1 l (by rw [one_nsmul]; abel)
        (show k + simpleRoot j + simpleRoot i = _ by rw [one_nsmul]; abel),
      Nat.cast_zero, sub_zero]
  rw [Preadditive.comp_sub, Linear.comp_smul, z1, z2, Preadditive.sub_comp, Linear.smul_comp,
    Category.assoc, Category.assoc, show -(q ^ weightPairing k i) =
      quantumInteger q (weightPairing k i - 1) - q * quantumInteger q (weightPairing k i) by
      linear_combination e]
  module

/-- For $|i - j| = 1$, the raising generator $E_i$ passes through $T''_{i,-1} T''_{j,-1}$ and
becomes $E_j$: $T''_{i,-1} T''_{j,-1} E_i \mathbf{1}_{\underline{k}} = E_j T''_{i,-1} T''_{j,-1}
\mathbf{1}_{\underline{k}}$ (the case $\phi = E_i$ in the proof of Lemma 6.1.3 `le:natural` of
`arXiv:1210.6437v4`; Lusztig, 39.2.4). -/
theorem divE_comp_lusztigT''_comp_lusztigT'' (hq : IsGenericQuantumParameter q)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {k a b c d : GlWeight m}
    (l : GlWeight m) (ha : a = k + simpleRoot i) (hb : b = swapWeight j a)
    (hc : c = swapWeight j k) (hd : d = swapWeight i c) :
    divE (q := q) (n := n) i 1 k a ≫ lusztigT'' j a b ≫ lusztigT'' i b l =
      lusztigT'' j k c ≫ lusztigT'' i c d ≫ divE j 1 d l := by
  subst ha hb hc hd
  have h0 : q ≠ 0 := hq.ne_zero
  have hb : swapWeight j (k + simpleRoot i) =
      swapWeight j k + simpleRoot i + simpleRoot j := by
    simpa using (swapWeight_add_simpleRoot_adj hadj k).symm
  have hs : swapWeight i (swapWeight j k + simpleRoot i) =
      swapWeight i (swapWeight j k) - simpleRoot i := by
    simpa using (swapWeight_add_simpleRoot_same i (swapWeight j k)).symm
  have ht : swapWeight i (swapWeight j k + simpleRoot j) =
      swapWeight i (swapWeight j k) + simpleRoot j + simpleRoot i := by
    simpa using (swapWeight_add_simpleRoot_adj hadj.symm (swapWeight j k)).symm
  have hpj : weightPairing (swapWeight j k + simpleRoot j) i =
      weightPairing (swapWeight j k) i - 1 := by
    simpa using weightPairing_add_simpleRoot_adj (swapWeight j k) hadj.symm
  have hA : divE (q := q) (n := n) i 1 (swapWeight j k) (swapWeight j k + simpleRoot i) ≫
      divE j 1 (swapWeight j k + simpleRoot i) (swapWeight j (k + simpleRoot i)) ≫
      lusztigT'' i (swapWeight j (k + simpleRoot i)) l =
      (-(q ^ weightPairing (swapWeight j k) i)) •
        (lusztigT'' i (swapWeight j k) (swapWeight i (swapWeight j k)) ≫
          divF i 1 (swapWeight i (swapWeight j k))
            (swapWeight i (swapWeight j k) - simpleRoot i) ≫
          (divE j 1 (swapWeight i (swapWeight j k) - simpleRoot i)
                (swapWeight i (swapWeight j k) - simpleRoot i + simpleRoot j) ≫
              divE i 1 (swapWeight i (swapWeight j k) - simpleRoot i + simpleRoot j) l -
            q • (divE i 1 (swapWeight i (swapWeight j k) - simpleRoot i)
                (swapWeight i (swapWeight j k) - simpleRoot i + simpleRoot i) ≫
              divE j 1 (swapWeight i (swapWeight j k) - simpleRoot i + simpleRoot i) l))) := by
    rw [divE_comp_lusztigT''_adj hq hadj.symm l hb rfl rfl rfl, ← Category.assoc,
      divE_comp_lusztigT''_self hq.sub_inv_ne_zero i _ rfl rfl, Linear.smul_comp, Category.assoc,
      hs]
  have hB : divE (q := q) (n := n) j 1 (swapWeight j k) (swapWeight j k + simpleRoot j) ≫
      divE i 1 (swapWeight j k + simpleRoot j) (swapWeight j (k + simpleRoot i)) ≫
      lusztigT'' i (swapWeight j (k + simpleRoot i)) l =
      (-(q ^ (weightPairing (swapWeight j k) i - 1))) •
        (lusztigT'' i (swapWeight j k) (swapWeight i (swapWeight j k)) ≫
          (divE j 1 (swapWeight i (swapWeight j k))
                (swapWeight i (swapWeight j k) + simpleRoot j) ≫
              divE i 1 (swapWeight i (swapWeight j k) + simpleRoot j)
                (swapWeight i (swapWeight j k) + simpleRoot j + simpleRoot i) -
            q • (divE i 1 (swapWeight i (swapWeight j k))
                (swapWeight i (swapWeight j k) + simpleRoot i) ≫
              divE j 1 (swapWeight i (swapWeight j k) + simpleRoot i)
                (swapWeight i (swapWeight j k) + simpleRoot j + simpleRoot i))) ≫
          divF i 1 (swapWeight i (swapWeight j k) + simpleRoot j + simpleRoot i) l) := by
    rw [divE_comp_lusztigT''_self hq.sub_inv_ne_zero i l (by rw [hb]; abel) rfl, hpj,
      Linear.comp_smul,
      ← Category.assoc, divE_comp_lusztigT''_adj hq hadj.symm _ rfl rfl rfl rfl,
      Category.assoc, ht]
  have hq1 : q * q ^ (weightPairing (swapWeight j k) i - 1) =
      q ^ weightPairing (swapWeight j k) i := by
    rw [← zpow_one_add₀ h0]; congr 1; ring
  rw [← Category.assoc, divE_comp_lusztigT''_adj hq hadj _ rfl rfl rfl rfl, Category.assoc,
    Preadditive.sub_comp, Linear.smul_comp, Category.assoc, Category.assoc, hA, hB, smul_smul,
    mul_neg, hq1, ← smul_sub, ← Preadditive.comp_sub,
    divF_comp_adj_sub_adj_comp_divF hq.sub_inv_ne_zero hadj]
  simp only [Linear.comp_smul, smul_smul]
  rw [weightPairing_swapWeight, neg_mul_neg, ← zpow_add₀ h0, add_neg_cancel, zpow_zero, one_smul]

/-- For $|i - j| = 1$, the raising generator $E_i$ passes through $T_i T_j$ and becomes $E_j$:
$T_i T_j E_i \mathbf{1}_{\underline{k}} = E_j T_i T_j \mathbf{1}_{\underline{k}}$ (the case
$\phi = E_i$ in the proof of Lemma 6.1.3 `le:natural` of `arXiv:1210.6437v4`). -/
theorem divE_comp_braidGenT_comp_braidGenT (hq : IsGenericQuantumParameter q) (v : Kˣ)
    {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {k a b c d : GlWeight m} (l : GlWeight m)
    (ha : a = k + simpleRoot i) (hb : b = swapWeight j a) (hc : c = swapWeight j k)
    (hd : d = swapWeight i c) :
    divE (q := q) (n := n) i 1 k a ≫ braidGenT v j a b ≫ braidGenT v i b l =
      braidGenT v j k c ≫ braidGenT v i c d ≫ divE j 1 d l := by
  subst ha hb hc hd
  simp only [braidGenT_def]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [divE_comp_lusztigT''_comp_lusztigT'' hq hadj l rfl rfl rfl rfl]
  congr 1
  have hm1 : (-1 : K) ≠ 0 := by norm_num
  have hu : q ≠ 0 := hq.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  have hcoord : ∀ (a b c : ℤ),
      ((-1 : K) ^ (a + a * b) * q ^ a * (v : K) ^ (-(a * b))) *
        ((-1 : K) ^ (c + c * b) * q ^ c * (v : K) ^ (-(c * b))) =
      (-1 : K) ^ ((a + c) + (a + c) * b) * q ^ (a + c) * (v : K) ^ (-((a + c) * b)) := by
    intro a b c
    calc ((-1 : K) ^ (a + a * b) * q ^ a * (v : K) ^ (-(a * b))) *
          ((-1 : K) ^ (c + c * b) * q ^ c * (v : K) ^ (-(c * b)))
        = ((-1 : K) ^ (a + a * b) * (-1 : K) ^ (c + c * b)) *
            (q ^ a * q ^ c) *
            ((v : K) ^ (-(a * b)) * (v : K) ^ (-(c * b))) := by ring
      _ = (-1 : K) ^ ((a + c) + (a + c) * b) * q ^ (a + c) *
            (v : K) ^ (-((a + c) * b)) := by
          rw [← zpow_add₀ hm1, ← zpow_add₀ hu, ← zpow_add₀ hv]
          congr 2 <;> congr 1 <;> ring
  rcases hadj with h | h
  · set a := k ⟨i.val, by omega⟩
    set b := k ⟨j.val, by omega⟩
    set c := k ⟨j.val + 1, by omega⟩
    have hc1 : (k + simpleRoot i) ⟨j.val, by omega⟩ = b - 1 := by
      simp only [Pi.add_apply, simpleRoot, ← h, show ¬ (i.val + 1 = i.val) by omega,
        ↓reduceIte, b]; ring
    have hc2 : (k + simpleRoot i) ⟨j.val + 1, by omega⟩ = c := by
      simp only [Pi.add_apply, simpleRoot, (show ¬ (j.val + 1 = i.val) by omega),
        (show ¬ (j.val + 1 = i.val + 1) by omega), ↓reduceIte, add_zero, c]
    have hc3 : swapWeight j (k + simpleRoot i) ⟨i.val, by omega⟩ = a + 1 := by
      simp only [swapWeight, Pi.add_apply, simpleRoot,
        (show ¬ (i.val = j.val) by omega), (show ¬ (i.val = j.val + 1) by omega), ↓reduceIte, a]
    have hc4 : swapWeight j (k + simpleRoot i) ⟨i.val + 1, by omega⟩ = c := by
      simp only [swapWeight, h, ↓reduceIte]; exact hc2
    have hc5 : swapWeight j k ⟨i.val, by omega⟩ = a := by
      simp only [swapWeight, show ¬ (i.val = j.val) by omega, show ¬ (i.val = j.val + 1) by omega,
        ↓reduceIte, a]
    have hc6 : swapWeight j k ⟨i.val + 1, by omega⟩ = c := by
      simp only [swapWeight, h, ↓reduceIte, c]
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    have hL := hcoord (a + 1) c (b - 1)
    have hR := hcoord a c b
    rw [show a + 1 + (b - 1) = a + b by ring] at hL
    rw [hL, hR]
  · have h1 : (⟨j.val + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := Fin.ext h
    set a := k ⟨j.val, by omega⟩
    set b := k ⟨i.val, by omega⟩
    set c := k ⟨i.val + 1, by omega⟩
    have hc1 : (k + simpleRoot i) ⟨j.val, by omega⟩ = a := by
      simp only [Pi.add_apply, simpleRoot, (show ¬ (j.val = i.val) by omega),
        (show ¬ (j.val = i.val + 1) by omega), ↓reduceIte, add_zero, a]
    have hc2 : (k + simpleRoot i) ⟨j.val + 1, by omega⟩ = b + 1 := by
      simp only [Pi.add_apply, simpleRoot, h1, ↓reduceIte, b]
    have hc3 : swapWeight j (k + simpleRoot i) ⟨i.val, by omega⟩ = a := by
      simp only [swapWeight, ← h, show ¬ (j.val + 1 = j.val) by omega, ↓reduceIte]; exact hc1
    have hc4 : swapWeight j (k + simpleRoot i) ⟨i.val + 1, by omega⟩ = c - 1 := by
      simp only [swapWeight, Pi.add_apply, simpleRoot,
        (show ¬ (i.val + 1 = j.val) by omega), (show ¬ (i.val + 1 = j.val + 1) by omega),
        (show ¬ (i.val + 1 = i.val) by omega), ↓reduceIte, c]; ring
    have hc5 : swapWeight j k ⟨i.val, by omega⟩ = a := by
      simp only [swapWeight, ← h, show ¬ (j.val + 1 = j.val) by omega, ↓reduceIte, a]
    have hc6 : swapWeight j k ⟨i.val + 1, by omega⟩ = c := by
      simp only [swapWeight, (show ¬ (i.val + 1 = j.val) by omega),
        (show ¬ (i.val + 1 = j.val + 1) by omega), ↓reduceIte, c]
    have hc7 : k ⟨j.val + 1, by omega⟩ = b := by rw [h1]
    rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    have hcomb2 : ∀ (x y z : ℤ),
        ((-1 : K) ^ (x + x * y) * q ^ x * (v : K) ^ (-(x * y))) *
          ((-1 : K) ^ (x + x * z) * q ^ x * (v : K) ^ (-(x * z))) =
        (-1 : K) ^ (2 * x + x * (y + z)) * q ^ (2 * x) * (v : K) ^ (-(x * (y + z))) := by
      intro x y z
      calc _ = ((-1 : K) ^ (x + x * y) * (-1 : K) ^ (x + x * z)) *
              (q ^ x * q ^ x) *
              ((v : K) ^ (-(x * y)) * (v : K) ^ (-(x * z))) := by ring
        _ = _ := by
            rw [← zpow_add₀ hm1, ← zpow_add₀ hu, ← zpow_add₀ hv]
            congr 2 <;> congr 1 <;> ring
    rw [hcomb2 a (c - 1) (b + 1), hcomb2 a c b, show c - 1 + (b + 1) = c + b by ring]

end LusztigCommutation

end Papers.arxiv_1210_6437

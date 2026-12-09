/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingDotGen

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutation Laws for Lusztig's Generators $T''_{i,-1}$ and $T_i$

Proves the three-strand raising-generator intertwining law in $\dot{U}^n(\mathfrak{gl}_m)$
(§6.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*, `arXiv:1210.6437v4`):

1. `lusztigT''_comp_E_same`: $T''_{i,-1} E_i \mathbf{1}_{\underline{k}} =
   -q^{\langle \underline{k}, \alpha_i \rangle} F_i T''_{i,-1} \mathbf{1}_{\underline{k}}$.
2. `lusztigT''_comp_E_adj`: $T''_{j,-1} E_i \mathbf{1}_{\underline{k}} =
   (E_j E_i - q E_i E_j) T''_{j,-1} \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$.
3. `lusztigT''_braid_E` and `braidGenT_braid_E`:
   $T_i T_j E_i \mathbf{1}_{\underline{k}} = E_j T_i T_j \mathbf{1}_{\underline{k}}$ for
   $|i - j| = 1$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LusztigCommutation

variable {K : Type u} [Field K] {q : K}

private theorem eqToHom_comp_lusztigT'' {m n : ℕ} (i : Fin (m - 1))
    {k₁ k₂ : GlWeight m} (h : k₁ = k₂) :
    eqToHom (congrArg (dotTruncObj (q := q) m n) h) ≫ lusztigT'' i k₂ =
      lusztigT'' i k₁ ≫ eqToHom (congrArg (dotTruncObj m n) (congrArg (swapWeight i) h)) := by
  subst h; simp

theorem swapWeight_add_simpleRoot_adj' {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    swapWeight j k + 1 • simpleRoot j + 1 • simpleRoot i = swapWeight j (k + 1 • simpleRoot i) := by
  rw [← swapWeight_add_simpleRoot_adj hadj k]; abel

private abbrev lusztigSameTerm {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m)
    (A B : ℕ) (h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i (k + 1 • simpleRoot i)) :=
  dotTruncF i B k ≫ dotTruncE i A (k - B • simpleRoot i) ≫
    eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add_plus_one i k h))

private theorem lusztigT''_comp_E_same_lhs_term (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) (a b : ℕ)
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2) :
    dotTruncE (q := q) (n := n) i 1 k ≫
      (((-q) ^ (-(b : ℤ))) •
        (dotTruncF i b (k + 1 • simpleRoot i) ≫
          dotTruncE i a (k + 1 • simpleRoot i - b • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n)
            (swapWeight_eq_sub_add i (k + 1 • simpleRoot i)
              (by rw [weightPairing_add_simpleRoot k i 1]; simpa using h))))) =
      ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
        lusztigSameTerm (q := q) (n := n) i k (a + 1) b (by push_cast; linarith) +
      if hb : 1 ≤ b then
        ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb
            linarith)
      else 0 := by
  have h1 : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  rw [Linear.comp_smul]
  have hsw := dotTrunc_switch (q := q) (n := n) i 1 b k
  cases b with
  | zero =>
    simp only [Nat.min_zero, zero_add, range_one, sum_singleton, qBinom_zero_right, one_smul,
      Nat.sub_zero, zero_le, and_self, ↓reduceDIte] at hsw
    have hfe : dotTruncE (q := q) (n := n) i 1 k ≫ dotTruncF i 0 (k + 1 • simpleRoot i) =
        dotTruncF i 0 k ≫ dotTruncE i 1 (k - 0 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
      have hsw' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n)
        (by ext x; simp : k - 0 • simpleRoot i + 1 • simpleRoot i =
          k + 1 • simpleRoot i - 0 • simpleRoot i))) hsw
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using hsw'.symm
    rw [← Category.assoc (dotTruncE i 1 k), hfe]
    have h0k : k + 1 • simpleRoot i - 0 • simpleRoot i =
        k - 0 • simpleRoot i + 1 • simpleRoot i := by ext x; simp
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0k.symm)),
      eqToHom_comp_dotTruncE i a h0k.symm]
    simp only [Category.assoc]
    rw [← Category.assoc (dotTruncE i 1 _),
      dotTrunc_div_E, Linear.smul_comp, Linear.comp_smul, smul_smul]
    have hbin : qBinom q ((1 + a : ℕ) : ℤ) 1 = quantumInteger q ((a + 1 : ℕ) : ℤ) := by
      rw [qBinom_one_right h1]; congr 1; push_cast; ring
    rw [hbin]
    simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceDIte, add_zero, Category.assoc,
      eqToHom_trans, lusztigSameTerm]
    congr 1; congr 1
    rw [← dotTruncE_cast i (Nat.add_comm a 1) (k - 0 • simpleRoot i)]
    simp only [Category.assoc, eqToHom_trans]
  | succ b' =>
    have hmin : min 1 (b' + 1) = 1 := Nat.min_eq_left (Nat.succ_pos b')
    have hb1 : 1 ≤ b' + 1 := Nat.succ_le_succ (Nat.zero_le b')
    rw [hmin] at hsw
    simp only [Nat.reduceAdd, sum_range_succ, range_one, sum_singleton, qBinom_zero_right,
      one_smul, qBinom_one_right h1, Nat.sub_zero, zero_le, and_self, ↓reduceDIte,
      le_refl, hb1, Nat.reduceSub, Nat.cast_one] at hsw
    have hsub_b : b' + 1 - 1 = b' := Nat.add_sub_cancel b' 1
    have hcoeff : quantumInteger q (weightPairing k i + 1 - ((b' + 1 : ℕ) : ℤ)) =
        -quantumInteger q ((a + 1 : ℕ) : ℤ) := by
      rw [show weightPairing k i + 1 - ((b' + 1 : ℕ) : ℤ) = -((a + 1 : ℕ) : ℤ) by
        push_cast at h ⊢; linarith, quantumInteger_neg]
    rw [hcoeff] at hsw
    have hEF : dotTruncE (q := q) (n := n) i 1 k ≫
        dotTruncF i (b' + 1) (k + 1 • simpleRoot i) =
        dotTruncF i (b' + 1) k ≫ dotTruncE i 1 (k - (b' + 1) • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by abel)) +
        quantumInteger q ((a + 1 : ℕ) : ℤ) •
          (dotTruncF i b' k ≫
            eqToHom (congrArg (dotTruncObj m n) (by rw [add_nsmul]; abel))) := by
      have h0E : dotTruncE (q := q) (n := n) i 0 k ≫
          dotTruncF i (b' + 1 - 1) (k + 0 • simpleRoot i) =
          dotTruncF i b' k ≫ eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
        have h0 : k + 0 • simpleRoot i = k := by simp
        calc dotTruncE (q := q) (n := n) i 0 k ≫ dotTruncF i b' (k + 0 • simpleRoot i)
            = (dotTruncE i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h0)) ≫
                dotTruncF i b' k ≫ eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
              simp only [Category.assoc]
              rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0)),
                eqToHom_comp_dotTruncF i b' h0]
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          _ = _ := by rw [dotTruncE_zero, Category.id_comp]
      rw [← Category.assoc (dotTruncE i 0 k), h0E, Category.assoc, eqToHom_trans,
        neg_smul] at hsw
      have hsub : dotTruncE (q := q) (n := n) i 1 k ≫
          dotTruncF i (b' + 1) (k + 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by abel)) =
          dotTruncF i (b' + 1) k ≫ dotTruncE i 1 (k - (b' + 1) • simpleRoot i) +
          quantumInteger q ((a + 1 : ℕ) : ℤ) •
            (dotTruncF i b' k ≫
              eqToHom (congrArg (dotTruncObj m n) (by rw [add_nsmul]; abel))) := by
        rw [hsw]; abel
      have hsub' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n)
        (by abel :
          k - (b' + 1) • simpleRoot i + 1 • simpleRoot i =
            k + 1 • simpleRoot i - (b' + 1) • simpleRoot i))) hsub
      simpa only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id] using hsub'
    rw [← Category.assoc (dotTruncE i 1 k), hEF, Preadditive.add_comp, smul_add]
    congr 1
    · have h1b : k - (b' + 1) • simpleRoot i + 1 • simpleRoot i =
          k + 1 • simpleRoot i - (b' + 1) • simpleRoot i := by abel
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h1b)),
        eqToHom_comp_dotTruncE i a h1b]
      simp only [Category.assoc]
      rw [← Category.assoc (dotTruncE i 1 _),
        dotTrunc_div_E, Linear.smul_comp, Linear.comp_smul, smul_smul]
      have hbin : qBinom q ((1 + a : ℕ) : ℤ) 1 = quantumInteger q ((a + 1 : ℕ) : ℤ) := by
        rw [qBinom_one_right h1]; congr 1; push_cast; ring
      rw [hbin]
      simp only [Category.assoc, eqToHom_trans, lusztigSameTerm]
      congr 1; congr 1
      rw [← dotTruncE_cast i (Nat.add_comm a 1) (k - (b' + 1) • simpleRoot i)]
      simp only [Category.assoc, eqToHom_trans]
    · have h2b : k - b' • simpleRoot i =
          k + 1 • simpleRoot i - (b' + 1) • simpleRoot i := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
          Pi.natCast_apply, Nat.cast_one, one_mul]; push_cast; ring
      simp only [hb1, ↓reduceDIte, Linear.smul_comp, smul_smul, Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h2b)),
        eqToHom_comp_dotTruncE i a h2b]
      simp only [Category.assoc, eqToHom_trans, lusztigSameTerm]
      cases hsub_b; rfl

private theorem lusztigT''_comp_E_same_lhs_shift1 {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2 then
        ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k (a + 1) b (by push_cast; linarith)
      else 0) =
    ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-q) ^ (-(B : ℤ)) * quantumInteger q (A : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k A B h
      else 0 := by
  conv_lhs => rw [sum_range_succ (n := n + 1)]
  conv_rhs => rw [sum_range_succ' (n := n + 1)]
  have htop0 : ∑ b ∈ range (n + 2),
      (if h : -((n + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing k i + 2 then
        ((-q) ^ (-(b : ℤ)) * quantumInteger q ((n + 1 + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k (n + 1 + 1) b (by push_cast at h ⊢; linarith)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · dsimp only [lusztigSameTerm]
      rw [dotTruncE_eq_zero_of_gt (r := n + 1 + 1) i (by omega), Limits.zero_comp,
        Limits.comp_zero, smul_zero]
    · rfl
  rw [htop0]; simp only [add_zero, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul,
    dite_eq_ite, ite_self, Finset.sum_const_zero]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hiff : (-(a : ℤ) + (b : ℤ) = weightPairing k i + 2) ↔
      (-((a + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing k i + 1) := by
    push_cast; constructor <;> intro h <;> linarith
  by_cases hR : -((a + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing k i + 1
  · have hL := hiff.mpr hR
    rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
  · have hL := mt hiff.mp hR
    rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

private theorem lusztigT''_comp_E_same_lhs_shift2 {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2 ∧ 1 ≤ b then
        ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub h.right; linarith [h.left])
      else 0) =
    ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-q) ^ (-((B + 1 : ℕ) : ℤ)) * quantumInteger q ((A + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k A B h
      else 0 := by
  refine sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [sum_range_succ' (n := n + 1)]
  conv_rhs => rw [sum_range_succ (n := n + 1)]
  have htop0 : (if h : -(a : ℤ) + ((n + 1 : ℕ) : ℤ) = weightPairing k i + 1 then
      ((-q) ^ (-((n + 1 + 1 : ℕ) : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
        lusztigSameTerm (q := q) (n := n) i k a (n + 1) h
    else 0) = 0 := by
    split_ifs with h
    · dsimp only [lusztigSameTerm]
      rw [dotTruncF_eq_zero_of_gt (r := n + 1) i (by omega), Limits.zero_comp, smul_zero]
    · rfl
  simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, and_false, ↓reduceDIte, add_zero]
  rw [htop0]; simp only [add_zero]
  refine sum_congr rfl fun B _ ↦ ?_
  have hiff : (-(a : ℤ) + ((B + 1 : ℕ) : ℤ) = weightPairing k i + 2 ∧ 1 ≤ B + 1) ↔
      (-(a : ℤ) + (B : ℤ) = weightPairing k i + 1) := by
    constructor <;> intro h
    · have h1 := h.left; push_cast at h1; linarith
    · exact ⟨by push_cast; linarith, Nat.succ_le_succ (Nat.zero_le B)⟩
  by_cases hR : -(a : ℤ) + (B : ℤ) = weightPairing k i + 1
  · have hL := hiff.mpr hR
    rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
    rfl
  · have hL := mt hiff.mp hR
    rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

private theorem lusztigT''_comp_E_same_lhs (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 1 k ≫ lusztigT'' i (k + 1 • simpleRoot i) =
      ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
        if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
          ((-q) ^ (-(B : ℤ)) * (-(q ^ (-((A : ℤ) + 1))))) •
            lusztigSameTerm (q := q) (n := n) i k A B h
        else 0 := by
  have h0 : q ≠ 0 := hq.ne_zero
  have hpairE : weightPairing (k + 1 • simpleRoot i) i = weightPairing k i + 2 := by
    simpa using weightPairing_add_simpleRoot k i 1
  rw [lusztigT''_eq_single_sum hq, ← lusztigT''SingleEF_eq_of_ge (Nat.le_succ n),
    lusztigT''SingleEF_def, Preadditive.comp_sum]
  have hstep : ∀ a ∈ range (n + 2),
      dotTruncE (q := q) (n := n) i 1 k ≫
        ∑ b ∈ range (n + 2),
          (if h : -(a : ℤ) + (b : ℤ) = weightPairing (k + 1 • simpleRoot i) i then
            ((-q) ^ (-(b : ℤ))) •
              (dotTruncF i b (k + 1 • simpleRoot i) ≫
                dotTruncE i a (k + 1 • simpleRoot i - b • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n)
                  (swapWeight_eq_sub_add i (k + 1 • simpleRoot i) h)))
          else 0) =
      ∑ b ∈ range (n + 2),
        ((if h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2 then
            ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
              lusztigSameTerm (q := q) (n := n) i k (a + 1) b (by push_cast; linarith)
          else 0) +
        (if h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2 ∧ 1 ≤ b then
            ((-q) ^ (-(b : ℤ)) * quantumInteger q ((a + 1 : ℕ) : ℤ)) •
              lusztigSameTerm (q := q) (n := n) i k a (b - 1) (by
                have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub h.right
                linarith [h.left])
          else 0)) := by
    intro a _
    rw [Preadditive.comp_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases h : -(a : ℤ) + (b : ℤ) = weightPairing k i + 2
    · have h' : -(a : ℤ) + (b : ℤ) = weightPairing (k + 1 • simpleRoot i) i := by
        rw [hpairE]; exact h
      rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
      simp only [h, true_and]
      exact lusztigT''_comp_E_same_lhs_term hq i k a b h
    · have h' : ¬ (-(a : ℤ) + (b : ℤ) = weightPairing (k + 1 • simpleRoot i) i) := by
        rw [hpairE]; exact h
      have h2 : ¬ (-(a : ℤ) + (b : ℤ) = weightPairing k i + 2 ∧ 1 ≤ b) := fun hc ↦ h hc.left
      rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false h2), Limits.comp_zero, add_zero]
  rw [Finset.sum_congr rfl hstep]
  simp_rw [Finset.sum_add_distrib]
  rw [lusztigT''_comp_E_same_lhs_shift1, lusztigT''_comp_E_same_lhs_shift2,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  split_ifs with h
  · rw [← add_smul]
    congr 1
    have hneg : (-q) ^ (-((B + 1 : ℕ) : ℤ)) = -((-q) ^ (-(B : ℤ)) * q⁻¹) := by
      rw [show -((B + 1 : ℕ) : ℤ) = -(B : ℤ) + (-1 : ℤ) by push_cast; ring,
        zpow_add₀ (neg_ne_zero.mpr h0), zpow_neg_one, inv_neg]; ring
    rw [hneg]
    have hqi := quantumInteger_sub_q_inv_succ hq (A : ℤ)
    rw [show ((A + 1 : ℕ) : ℤ) = (A : ℤ) + 1 by push_cast; ring]
    linear_combination (-q) ^ (-(B : ℤ)) * hqi
  · simp

private theorem lusztigT''_comp_E_same_rhs_term (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) (a b : ℕ)
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    (-(q ^ weightPairing k i)) •
      ((((-q) ^ (-(b : ℤ))) •
        (dotTruncF (q := q) (n := n) i b k ≫ dotTruncE i a (k - b • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)))) ≫
        dotTruncF i 1 (swapWeight i k) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_same i k))) =
      ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
          quantumInteger q ((b + 1 : ℕ) : ℤ)) •
        lusztigSameTerm (q := q) (n := n) i k a (b + 1) (by push_cast; linarith) +
      if ha : 1 ≤ a then
        ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
            quantumInteger q ((b + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k (a - 1) b (by
            have hac : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub ha
            linarith)
      else 0 := by
  have h1 : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  simp only [Linear.smul_comp, smul_smul, Category.assoc]
  have hsw_eq := swapWeight_eq_sub_add i k h
  rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_eq)),
    eqToHom_comp_dotTruncF i 1 hsw_eq, Category.assoc, eqToHom_trans]
  have hsw := dotTrunc_switch (q := q) (n := n) i a 1 (k - b • simpleRoot i)
  cases a with
  | zero =>
    simp only [Nat.zero_min, zero_add, range_one, sum_singleton, qBinom_zero_right, one_smul,
      Nat.sub_zero, zero_le, and_self, ↓reduceDIte] at hsw
    have hEF : dotTruncE (q := q) (n := n) i 0 (k - b • simpleRoot i) ≫
        dotTruncF i 1 (k - b • simpleRoot i + 0 • simpleRoot i) =
        dotTruncF i 1 (k - b • simpleRoot i) ≫
          dotTruncE i 0 (k - b • simpleRoot i - 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
      have hsw' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n)
        (by ext x; simp : k - b • simpleRoot i - 1 • simpleRoot i + 0 • simpleRoot i =
          k - b • simpleRoot i + 0 • simpleRoot i - 1 • simpleRoot i))) hsw
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] using hsw'.symm
    rw [← Category.assoc (dotTruncE i 0 _), hEF, ← Category.assoc (dotTruncF i b k),
      ← Category.assoc (dotTruncF i b k),
      dotTrunc_div_F, Linear.smul_comp, Linear.smul_comp, smul_smul]
    have hbin : qBinom q ((b + 1 : ℕ) : ℤ) b = quantumInteger q ((b + 1 : ℕ) : ℤ) := by
      rw [← qBinom_symm hq (Nat.le_succ b), show b + 1 - b = 1 by omega, qBinom_one_right h1]
    rw [hbin]
    have hFb : k - b • simpleRoot i - 1 • simpleRoot i = k - (b + 1) • simpleRoot i := by
      ext x; simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceDIte, add_zero, Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hFb.symm)),
      eqToHom_comp_dotTruncE i 0 hFb.symm]
    simp only [Category.assoc, eqToHom_trans, lusztigSameTerm]
  | succ a' =>
    have hmin : min (a' + 1) 1 = 1 := Nat.min_eq_right (Nat.succ_pos a')
    have ha1 : 1 ≤ a' + 1 := Nat.succ_le_succ (Nat.zero_le a')
    rw [hmin] at hsw
    simp only [Nat.reduceAdd, sum_range_succ, range_one, sum_singleton, qBinom_zero_right,
      one_smul, qBinom_one_right h1, Nat.sub_zero, zero_le, and_self, ↓reduceDIte,
      ha1, le_refl, Nat.reduceSub, Nat.cast_one] at hsw
    have hcoeff : quantumInteger q (weightPairing (k - b • simpleRoot i) i +
        ((a' + 1 : ℕ) : ℤ) - 1) = -quantumInteger q ((b + 1 : ℕ) : ℤ) := by
      have harg : weightPairing k i - 2 * (b : ℤ) + ((a' + 1 : ℕ) : ℤ) - 1 =
          -((b + 1 : ℕ) : ℤ) := by push_cast at h ⊢; linarith
      rw [weightPairing_sub_simpleRoot, harg, quantumInteger_neg]
    rw [hcoeff] at hsw
    have hEF : dotTruncE (q := q) (n := n) i (a' + 1) (k - b • simpleRoot i) ≫
        dotTruncF i 1 (k - b • simpleRoot i + (a' + 1) • simpleRoot i) =
        dotTruncF i 1 (k - b • simpleRoot i) ≫
          dotTruncE i (a' + 1) (k - b • simpleRoot i - 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by abel)) +
        quantumInteger q ((b + 1 : ℕ) : ℤ) •
          (dotTruncE i a' (k - b • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by rw [add_nsmul]; abel))) := by
      have h0F : dotTruncE (q := q) (n := n) i (a' + 1 - 1) (k - b • simpleRoot i) ≫
          dotTruncF i 0 (k - b • simpleRoot i + (a' + 1 - 1) • simpleRoot i) =
          dotTruncE i a' (k - b • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
        have hF0 : k - b • simpleRoot i + a' • simpleRoot i - 0 • simpleRoot i =
            k - b • simpleRoot i + a' • simpleRoot i := by simp
        calc dotTruncE (q := q) (n := n) i a' (k - b • simpleRoot i) ≫
              dotTruncF i 0 (k - b • simpleRoot i + a' • simpleRoot i)
            = dotTruncE i a' (k - b • simpleRoot i) ≫
                (dotTruncF i 0 (k - b • simpleRoot i + a' • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) hF0)) ≫
                eqToHom (congrArg (dotTruncObj m n) hF0.symm) := by
              simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          _ = _ := by rw [dotTruncF_zero, Category.id_comp]
      rw [← Category.assoc (dotTruncE i (a' + 1 - 1) _), h0F, Category.assoc, eqToHom_trans,
        neg_smul] at hsw
      have hsub : dotTruncE (q := q) (n := n) i (a' + 1) (k - b • simpleRoot i) ≫
          dotTruncF i 1 (k - b • simpleRoot i + (a' + 1) • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by abel)) =
          dotTruncF i 1 (k - b • simpleRoot i) ≫
            dotTruncE i (a' + 1) (k - b • simpleRoot i - 1 • simpleRoot i) +
          quantumInteger q ((b + 1 : ℕ) : ℤ) •
            (dotTruncE i a' (k - b • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by rw [add_nsmul]; abel))) := by
        rw [hsw]; abel
      have hsub' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n)
        (by abel :
          k - b • simpleRoot i - 1 • simpleRoot i + (a' + 1) • simpleRoot i =
            k - b • simpleRoot i + (a' + 1) • simpleRoot i - 1 • simpleRoot i))) hsub
      simpa only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id] using hsub'
    rw [← Category.assoc (dotTruncE i (a' + 1) _), hEF, Preadditive.add_comp,
      Preadditive.comp_add, smul_add]
    congr 1
    · rw [← Category.assoc (dotTruncF i b k), ← Category.assoc (dotTruncF i b k),
        dotTrunc_div_F, Linear.smul_comp, Linear.smul_comp, smul_smul]
      have hbin : qBinom q ((b + 1 : ℕ) : ℤ) b = quantumInteger q ((b + 1 : ℕ) : ℤ) := by
        rw [← qBinom_symm hq (Nat.le_succ b), show b + 1 - b = 1 by omega,
          qBinom_one_right h1]
      rw [hbin]
      have hFb : k - b • simpleRoot i - 1 • simpleRoot i = k - (b + 1) • simpleRoot i := by
        ext x; simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        push_cast; ring
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hFb.symm)),
        eqToHom_comp_dotTruncE i (a' + 1) hFb.symm]
      simp only [Category.assoc, eqToHom_trans, lusztigSameTerm]
    · have hsub_a : a' + 1 - 1 = a' := Nat.add_sub_cancel a' 1
      simp only [ha1, ↓reduceDIte, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Category.assoc, eqToHom_trans, lusztigSameTerm]
      cases hsub_a; rfl

private theorem lusztigT''_comp_E_same_rhs_shift1 (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k i then
        ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
            quantumInteger q ((b + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k a (b + 1) (by push_cast; linarith)
      else 0) =
    ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        (q ^ (weightPairing k i + 1) * (-q) ^ (-(B : ℤ)) * quantumInteger q (B : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k A B h
      else 0 := by
  have h0 : q ≠ 0 := hq.ne_zero
  refine sum_congr rfl fun a _ ↦ ?_
  conv_lhs => rw [sum_range_succ (n := n + 1)]
  conv_rhs => rw [sum_range_succ' (n := n + 1)]
  have htop0 : (if h : -(a : ℤ) + ((n + 1 : ℕ) : ℤ) = weightPairing k i then
      ((-(q ^ weightPairing k i)) * (-q) ^ (-((n + 1 : ℕ) : ℤ)) *
          quantumInteger q ((n + 1 + 1 : ℕ) : ℤ)) •
        lusztigSameTerm (q := q) (n := n) i k a (n + 1 + 1) (by push_cast at h ⊢; linarith)
    else 0) = 0 := by
    split_ifs with h
    · dsimp only [lusztigSameTerm]
      rw [dotTruncF_eq_zero_of_gt (r := n + 1 + 1) i (by omega), Limits.zero_comp, smul_zero]
    · rfl
  rw [htop0]; simp only [add_zero, Nat.cast_zero, quantumInteger_zero, mul_zero, zero_smul,
    dite_eq_ite, ite_self]
  refine sum_congr rfl fun b _ ↦ ?_
  have hiff : (-(a : ℤ) + (b : ℤ) = weightPairing k i) ↔
      (-(a : ℤ) + ((b + 1 : ℕ) : ℤ) = weightPairing k i + 1) := by
    push_cast; constructor <;> intro h <;> linarith
  by_cases hR : -(a : ℤ) + ((b + 1 : ℕ) : ℤ) = weightPairing k i + 1
  · have hL := hiff.mpr hR
    rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
    congr 1
    have hp : (-q) ^ (-((b + 1 : ℕ) : ℤ)) = (-q) ^ (-(b : ℤ)) * (-q)⁻¹ := by
      rw [show -((b + 1 : ℕ) : ℤ) = -(b : ℤ) + (-1 : ℤ) by push_cast; ring,
        zpow_add₀ (neg_ne_zero.mpr h0), zpow_neg_one]
    rw [hp, zpow_add₀ h0, zpow_one, inv_neg]; field_simp [h0]
  · have hL := mt hiff.mp hR
    rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

private theorem lusztigT''_comp_E_same_rhs_shift2 {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k i ∧ 1 ≤ a then
        ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
            quantumInteger q ((b + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k (a - 1) b (by
            have hac : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub h.right; linarith [h.left])
      else 0) =
    ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-(q ^ weightPairing k i)) * (-q) ^ (-(B : ℤ)) *
            quantumInteger q ((B + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k A B h
      else 0 := by
  conv_lhs => rw [sum_range_succ' (n := n + 1)]
  conv_rhs => rw [sum_range_succ (n := n + 1)]
  have htop0 : ∑ B ∈ range (n + 2),
      (if h : -((n + 1 : ℕ) : ℤ) + (B : ℤ) = weightPairing k i + 1 then
        ((-(q ^ weightPairing k i)) * (-q) ^ (-(B : ℤ)) *
            quantumInteger q ((B + 1 : ℕ) : ℤ)) •
          lusztigSameTerm (q := q) (n := n) i k (n + 1) B h
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs with h
    · dsimp only [lusztigSameTerm]
      rw [dotTruncE_eq_zero_of_gt (r := n + 1) i (by omega), Limits.zero_comp,
        Limits.comp_zero, smul_zero]
    · rfl
  simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, and_false, ↓reduceDIte, Finset.sum_const_zero,
    add_zero]
  rw [htop0]; simp only [add_zero]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  have hiff : (-((A + 1 : ℕ) : ℤ) + (B : ℤ) = weightPairing k i ∧ 1 ≤ A + 1) ↔
      (-(A : ℤ) + (B : ℤ) = weightPairing k i + 1) := by
    constructor <;> intro h
    · have h1 := h.left; push_cast at h1; linarith
    · exact ⟨by push_cast; linarith, Nat.succ_le_succ (Nat.zero_le A)⟩
  by_cases hR : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1
  · have hL := hiff.mpr hR
    rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
    rfl
  · have hL := mt hiff.mp hR
    rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

private theorem lusztigT''_comp_E_same_rhs (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    (-(q ^ weightPairing k i)) •
      (lusztigT'' (q := q) (n := n) i k ≫ dotTruncF i 1 (swapWeight i k) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_same i k))) =
      ∑ A ∈ range (n + 2), ∑ B ∈ range (n + 2),
        if h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1 then
          ((-q) ^ (-(B : ℤ)) * (-(q ^ (-((A : ℤ) + 1))))) •
            lusztigSameTerm (q := q) (n := n) i k A B h
        else 0 := by
  have h0 : q ≠ 0 := hq.ne_zero
  rw [lusztigT''_eq_single_sum hq, ← lusztigT''SingleEF_eq_of_ge (Nat.le_succ n),
    lusztigT''SingleEF_def, Preadditive.sum_comp, Finset.smul_sum]
  have hstep : ∀ a ∈ range (n + 2),
      (-(q ^ weightPairing k i)) •
        ((∑ b ∈ range (n + 2),
          if h : -(a : ℤ) + (b : ℤ) = weightPairing k i then
            ((-q) ^ (-(b : ℤ))) •
              (dotTruncF (q := q) (n := n) i b k ≫ dotTruncE i a (k - b • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)))
          else 0) ≫ dotTruncF i 1 (swapWeight i k) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_same i k))) =
      ∑ b ∈ range (n + 2),
        ((if h : -(a : ℤ) + (b : ℤ) = weightPairing k i then
            ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
                quantumInteger q ((b + 1 : ℕ) : ℤ)) •
              lusztigSameTerm (q := q) (n := n) i k a (b + 1) (by push_cast; linarith)
          else 0) +
        (if h : -(a : ℤ) + (b : ℤ) = weightPairing k i ∧ 1 ≤ a then
            ((-(q ^ weightPairing k i)) * (-q) ^ (-(b : ℤ)) *
                quantumInteger q ((b + 1 : ℕ) : ℤ)) •
              lusztigSameTerm (q := q) (n := n) i k (a - 1) b (by
                have hac : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := Nat.cast_sub h.right
                linarith [h.left])
          else 0)) := by
    intro a _
    rw [Preadditive.sum_comp, Finset.smul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases h : -(a : ℤ) + (b : ℤ) = weightPairing k i
    · simp only [h, true_and, ↓reduceDIte]
      exact lusztigT''_comp_E_same_rhs_term hq i k a b h
    · simp [h]
  rw [Finset.sum_congr rfl hstep]
  simp_rw [Finset.sum_add_distrib]
  rw [lusztigT''_comp_E_same_rhs_shift1 hq, lusztigT''_comp_E_same_rhs_shift2,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  split_ifs with h
  · rw [← add_smul]
    congr 1
    have hqi := quantumInteger_sub_q_inv_succ hq (B : ℤ)
    have hqB : q * quantumInteger q (B : ℤ) - quantumInteger q ((B + 1 : ℕ) : ℤ) =
        -(q ^ (-(B : ℤ))) := by
      rw [show ((B + 1 : ℕ) : ℤ) = (B : ℤ) + 1 by push_cast; ring]
      have h' := congrArg (q * ·) hqi
      have hqmul : q * q ^ (-((B : ℤ) + 1)) = q ^ (-(B : ℤ)) := by
        rw [← zpow_one_add₀ h0]; congr 1; ring
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, mul_neg, hqmul] at h'
      exact h'
    have hpow : q ^ weightPairing k i * q ^ (-(B : ℤ)) = q ^ (-((A : ℤ) + 1)) := by
      rw [← zpow_add₀ h0]; congr 1; linarith
    rw [zpow_add₀ h0, zpow_one]
    calc q ^ weightPairing k i * q * (-q) ^ (-(B : ℤ)) * quantumInteger q (B : ℤ) +
          -(q ^ weightPairing k i) * (-q) ^ (-(B : ℤ)) * quantumInteger q ((B + 1 : ℕ) : ℤ)
        = (-q) ^ (-(B : ℤ)) * q ^ weightPairing k i *
            (q * quantumInteger q (B : ℤ) - quantumInteger q ((B + 1 : ℕ) : ℤ)) := by ring
      _ = (-q) ^ (-(B : ℤ)) * -(q ^ weightPairing k i * q ^ (-(B : ℤ))) := by rw [hqB]; ring
      _ = (-q) ^ (-(B : ℤ)) * -(q ^ (-((A : ℤ) + 1))) := by rw [hpow]
  · simp

/-- Commutation of $T''_{i,-1}$ with the same raising generator $E_i$:
$T''_{i,-1} E_i \mathbf{1}_{\underline{k}} = -q^{\langle \underline{k}, \alpha_i \rangle}
F_i T''_{i,-1} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_comp_E_same (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 1 k ≫ lusztigT'' i (k + 1 • simpleRoot i) =
      (-(q ^ weightPairing k i)) •
        (lusztigT'' i k ≫ dotTruncF i 1 (swapWeight i k) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_same i k))) :=
  (lusztigT''_comp_E_same_lhs hq i k).trans (lusztigT''_comp_E_same_rhs hq i k).symm

private theorem dotTruncF_comp_dotTruncE_one (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (j : Fin (m - 1)) (b : ℕ) (w : GlWeight m) :
    dotTruncF (q := q) (n := n) j b w ≫ dotTruncE j 1 (w - b • simpleRoot j) =
      dotTruncE j 1 w ≫ dotTruncF j b (w + 1 • simpleRoot j) ≫
          eqToHom (congrArg (dotTruncObj m n) (by abel)) +
        (if hb : 1 ≤ b then
          quantumInteger q (weightPairing w j + 1 - (b : ℤ)) •
            (dotTruncF j (b - 1) w ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                  Pi.natCast_apply, Nat.cast_one, one_mul]
                have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb
                rw [hbc]; ring)))
        else 0) := by
  have h1 : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  rw [dotTrunc_switch j 1 b w]
  cases b with
  | zero =>
    simp only [Nat.min_zero, zero_add, range_one, sum_singleton, qBinom_zero_right, one_smul,
      Nat.sub_zero, zero_le, and_self, ↓reduceDIte, show ¬ (1 ≤ (0 : ℕ)) by omega, add_zero]
  | succ b' =>
    have hmin : min 1 (b' + 1) = 1 := Nat.min_eq_left (Nat.succ_pos b')
    have hb1 : 1 ≤ b' + 1 := Nat.succ_le_succ (Nat.zero_le b')
    rw [hmin]
    simp only [Nat.reduceAdd, sum_range_succ, range_one, sum_singleton, qBinom_zero_right,
      one_smul, qBinom_one_right h1, Nat.sub_zero, zero_le, and_self, ↓reduceDIte,
      Nat.reduceSub, hb1, Nat.cast_one]
    congr 1; congr 1
    have h0 : w + 0 • simpleRoot j = w := by simp
    calc dotTruncE (q := q) (n := n) j 0 w ≫ dotTruncF j b' (w + 0 • simpleRoot j) ≫
          eqToHom (congrArg (dotTruncObj m n) (by rw [h0, add_nsmul]; abel))
        = (dotTruncE j 0 w ≫ eqToHom (congrArg (dotTruncObj m n) h0)) ≫ dotTruncF j b' w ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                Pi.natCast_apply, Nat.cast_one, one_mul]; push_cast; ring)) := by
          simp only [Category.assoc]
          rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0)),
            eqToHom_comp_dotTruncF j b' h0]
          simp only [Category.assoc, eqToHom_trans]
      _ = dotTruncF j b' w ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                Pi.natCast_apply, Nat.cast_one, one_mul]; push_cast; ring)) := by
          rw [dotTruncE_zero, Category.id_comp]

private theorem lusztigT''_comp_E_adj_step (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (a b : ℕ) (h : -(a : ℤ) + (b : ℤ) = weightPairing k j) :
    let hwt_eq : ∀ (A B : ℕ), -(A : ℤ) + (B : ℤ) = weightPairing k j - 1 →
        k + 1 • simpleRoot i + A • simpleRoot j - B • simpleRoot j =
          swapWeight j (k + 1 • simpleRoot i) := fun A B hAB ↦
      swapWeight_eq_add_sub j (k + 1 • simpleRoot i)
        (by rw [weightPairing_add_simpleRoot_adj k hadj]; exact hAB)
    let termL (A B : ℕ) (hAB : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1) :=
      dotTruncE (q := q) (n := n) i 1 k ≫ dotTruncE j A (k + 1 • simpleRoot i) ≫
        dotTruncF j B (k + 1 • simpleRoot i + A • simpleRoot j) ≫
        eqToHom (congrArg (dotTruncObj m n) (hwt_eq A B hAB))
    let termM (A B : ℕ) (hAB : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1) :=
      dotTruncE (q := q) (n := n) j A k ≫ dotTruncE i 1 (k + A • simpleRoot j) ≫
        dotTruncF j B (k + A • simpleRoot j + 1 • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by rw [← hwt_eq A B hAB]; abel))
    ((-q) ^ (-(b : ℤ))) •
      ((dotTruncE (q := q) (n := n) j a k ≫ dotTruncF j b (k + a • simpleRoot j) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub j k h))) ≫
        (dotTruncE i 1 (swapWeight j k) ≫
            dotTruncE j 1 (swapWeight j k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj hadj k)) -
          q • (dotTruncE j 1 (swapWeight j k) ≫
            dotTruncE i 1 (swapWeight j k + 1 • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj' hadj k))))) =
    ((-q) ^ (-(b : ℤ))) • termL (a + 1) b (by push_cast; linarith) +
      ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) • termM (a + 1) b (by push_cast; linarith) +
      if hb : 1 ≤ b then
        ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) • termM a (b - 1) (by
          have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith)
      else 0 := by
  intro hwt_eq termL termM
  have h1 : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hij : i ≠ j := by intro he; subst he; omega
  have hsw_ab := swapWeight_eq_add_sub j k h
  have hT1 : dotTruncE (q := q) (n := n) j a k ≫ dotTruncF j b (k + a • simpleRoot j) ≫
      eqToHom (congrArg (dotTruncObj m n) hsw_ab) ≫
      dotTruncE i 1 (swapWeight j k) ≫ dotTruncE j 1 (swapWeight j k + 1 • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj hadj k)) =
      (quantumInteger q (a : ℤ) • termM (a + 1) b (by push_cast; linarith) +
        termL (a + 1) b (by push_cast; linarith)) +
      (if hb : 1 ≤ b then
        quantumInteger q (a : ℤ) • termM a (b - 1) (by
          have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith)
      else 0) := by
    have hsw_ab_i : k + a • simpleRoot j - b • simpleRoot j + 1 • simpleRoot i =
        swapWeight j k + 1 • simpleRoot i := by rw [hsw_ab]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ab)),
      eqToHom_comp_dotTruncE i 1 hsw_ab]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ab_i)),
      eqToHom_comp_dotTruncE j 1 hsw_ab_i]
    simp only [Category.assoc, eqToHom_trans]
    have hcomm_eq : k + a • simpleRoot j + 1 • simpleRoot i - b • simpleRoot j =
        k + a • simpleRoot j - b • simpleRoot j + 1 • simpleRoot i := by abel
    rw [← Category.assoc (dotTruncF j b _), dotTrunc_comm_EF hij 1 b (k + a • simpleRoot j),
      Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hcomm_eq)),
      eqToHom_comp_dotTruncE j 1 hcomm_eq]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (dotTruncF j b _),
      dotTruncF_comp_dotTruncE_one hq j b (k + a • simpleRoot j + 1 • simpleRoot i)]
    have hp : weightPairing (k + a • simpleRoot j + 1 • simpleRoot i) j + 1 - (b : ℤ) =
        (a : ℤ) := by
      rw [weightPairing_add_simpleRoot_adj _ hadj, weightPairing_add_simpleRoot]; linarith
    rw [hp, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
    congr 1
    · have hSerre := (dotTrunc_serre_E_gen (q := q) (n := n) hq hadj a).left k
      simp only [Category.assoc]
      rw [← Category.assoc (dotTruncE i 1 _) (dotTruncE j 1 _),
        ← Category.assoc (dotTruncE j a k) (dotTruncE i 1 _ ≫ dotTruncE j 1 _),
        hSerre, Preadditive.add_comp, Linear.smul_comp]
      simp only [Category.assoc]
      have hS1 : k + (a + 1) • simpleRoot j + 1 • simpleRoot i =
          k + a • simpleRoot j + 1 • simpleRoot i + 1 • simpleRoot j := by
        ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        push_cast; ring
      have hS2 : k + 1 • simpleRoot i + (a + 1) • simpleRoot j =
          k + a • simpleRoot j + 1 • simpleRoot i + 1 • simpleRoot j := by
        ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        push_cast; ring
      congr 1
      · congr 1
        rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hS1)),
          eqToHom_comp_dotTruncF j b hS1]
        simp only [Category.assoc, eqToHom_trans, termM]
      · rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hS2)),
          eqToHom_comp_dotTruncF j b hS2]
        simp only [Category.assoc, eqToHom_trans, termL]
    · split_ifs with hb
      · simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, eqToHom_trans, termM]
      · simp
  have hT2 : dotTruncE (q := q) (n := n) j a k ≫ dotTruncF j b (k + a • simpleRoot j) ≫
      eqToHom (congrArg (dotTruncObj m n) hsw_ab) ≫
      dotTruncE j 1 (swapWeight j k) ≫ dotTruncE i 1 (swapWeight j k + 1 • simpleRoot j) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj' hadj k)) =
      quantumInteger q ((a + 1 : ℕ) : ℤ) • termM (a + 1) b (by push_cast; linarith) +
      (if hb : 1 ≤ b then
        quantumInteger q ((a + 1 : ℕ) : ℤ) • termM a (b - 1) (by
          have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith)
      else 0) := by
    have hsw_ab_j : k + a • simpleRoot j - b • simpleRoot j + 1 • simpleRoot j =
        swapWeight j k + 1 • simpleRoot j := by rw [hsw_ab]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ab)),
      eqToHom_comp_dotTruncE j 1 hsw_ab]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ab_j)),
      eqToHom_comp_dotTruncE i 1 hsw_ab_j]
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc (dotTruncF j b _),
      dotTruncF_comp_dotTruncE_one hq j b (k + a • simpleRoot j)]
    have hp : weightPairing (k + a • simpleRoot j) j + 1 - (b : ℤ) = ((a + 1 : ℕ) : ℤ) := by
      rw [weightPairing_add_simpleRoot]; push_cast; linarith
    rw [hp, Preadditive.add_comp, Preadditive.comp_add]
    congr 1
    · have hE2 : k + a • simpleRoot j + 1 • simpleRoot j - b • simpleRoot j =
          k + a • simpleRoot j - b • simpleRoot j + 1 • simpleRoot j := by abel
      have hEa : k + (a + 1) • simpleRoot j = k + a • simpleRoot j + 1 • simpleRoot j := by
        ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        push_cast; ring
      have hEb : k + (a + 1) • simpleRoot j - b • simpleRoot j =
          k + a • simpleRoot j + 1 • simpleRoot j - b • simpleRoot j := by rw [hEa]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hE2)),
        eqToHom_comp_dotTruncE i 1 hE2, ← Category.assoc (dotTruncE j a k),
        dotTrunc_div_E, Linear.smul_comp]
      have hbin : qBinom q ((a + 1 : ℕ) : ℤ) a = quantumInteger q ((a + 1 : ℕ) : ℤ) := by
        rw [← qBinom_symm hq (Nat.le_succ a), show a + 1 - a = 1 by omega, qBinom_one_right h1]
      rw [hbin]
      congr 1
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hEa)),
        eqToHom_comp_dotTruncF j b hEa]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hEb)),
        eqToHom_comp_dotTruncE i 1 hEb]
      simp only [Category.assoc]
      rw [← Category.assoc (dotTruncF j b _),
        dotTrunc_comm_EF hij 1 b (k + (a + 1) • simpleRoot j)]
      simp only [Category.assoc, eqToHom_trans, termM]
    · split_ifs with hb
      · have hE3 : k + a • simpleRoot j - (b - 1) • simpleRoot j =
            k + a • simpleRoot j - b • simpleRoot j + 1 • simpleRoot j := by
          ext x; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
            Pi.natCast_apply, Nat.cast_one, one_mul]
          rw [Nat.cast_sub hb]; ring
        simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
        congr 1
        rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hE3)),
          eqToHom_comp_dotTruncE i 1 hE3]
        simp only [Category.assoc]
        rw [← Category.assoc (dotTruncF j (b - 1) _),
          dotTrunc_comm_EF hij 1 (b - 1) (k + a • simpleRoot j)]
        simp only [Category.assoc, eqToHom_trans, termM]
      · simp
  have hq_diff : quantumInteger q (a : ℤ) - q * quantumInteger q ((a + 1 : ℕ) : ℤ) =
      -(q ^ ((a : ℤ) + 1)) := by
    have h' := quantumInteger_mul_q_sub_pred hq ((a : ℤ) + 1)
    rw [show (a : ℤ) + 1 - 1 = (a : ℤ) by ring] at h'
    rw [show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by push_cast; ring]
    linear_combination -h'
  simp only [Preadditive.comp_sub, Linear.comp_smul, smul_sub, Category.assoc]
  rw [hT1, hT2, smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hmid :
      ((-q) ^ (-(b : ℤ)) * quantumInteger q (a : ℤ)) •
        termM (a + 1) b (by push_cast; linarith) -
      ((-q) ^ (-(b : ℤ)) * (q * quantumInteger q ((a + 1 : ℕ) : ℤ))) •
        termM (a + 1) b (by push_cast; linarith) =
      ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
        termM (a + 1) b (by push_cast; linarith) := by
    rw [← sub_smul]; congr 1; linear_combination (-q) ^ (-(b : ℤ)) * hq_diff
  split_ifs with hb
  · rw [smul_smul, smul_smul, smul_smul]
    have htail :
        ((-q) ^ (-(b : ℤ)) * quantumInteger q (a : ℤ)) •
          termM a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith) -
        ((-q) ^ (-(b : ℤ)) * (q * quantumInteger q ((a + 1 : ℕ) : ℤ))) •
          termM a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith) =
        ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
          termM a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith) := by
      rw [← sub_smul]; congr 1; linear_combination (-q) ^ (-(b : ℤ)) * hq_diff
    rw [← hmid, ← htail]
    simp only [mul_assoc]
    generalize termL (a + 1) b (by push_cast; linarith) = X
    generalize termM (a + 1) b (by push_cast; linarith) = Y
    generalize termM a (b - 1) (by
      have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb; linarith) = Z
    abel
  · simp only [smul_zero, add_zero]
    rw [← hmid]
    simp only [mul_assoc]
    generalize termL (a + 1) b (by push_cast; linarith) = X
    generalize termM (a + 1) b (by push_cast; linarith) = Y
    abel

/-- Commutation of $T''_{j,-1}$ with an adjacent raising generator $E_i$ ($|i - j| = 1$):
$T''_{j,-1} E_i \mathbf{1}_{\underline{k}} = (E_j E_i - q E_i E_j) T''_{j,-1}
\mathbf{1}_{\underline{k}}$. -/
private abbrev lusztigAdjTermL {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (A B : ℕ) (h : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight j (k + 1 • simpleRoot i)) :=
  dotTruncE i 1 k ≫ dotTruncE j A (k + 1 • simpleRoot i) ≫
    dotTruncF j B (k + 1 • simpleRoot i + A • simpleRoot j) ≫
    eqToHom (congrArg (dotTruncObj m n)
      (swapWeight_eq_add_sub j (k + 1 • simpleRoot i)
        (by rw [weightPairing_add_simpleRoot_adj k hadj]; exact h)))

private abbrev lusztigAdjTermM {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (A B : ℕ) (h : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight j (k + 1 • simpleRoot i)) :=
  dotTruncE j A k ≫ dotTruncE i 1 (k + A • simpleRoot j) ≫
    dotTruncF j B (k + A • simpleRoot j + 1 • simpleRoot i) ≫
    eqToHom (congrArg (dotTruncObj m n)
      (by
        rw [← swapWeight_eq_add_sub j (k + 1 • simpleRoot i)
          (by rw [weightPairing_add_simpleRoot_adj k hadj]; exact h)]
        abel))

private theorem lusztigT''_comp_E_adj_S3 (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k j ∧ 1 ≤ b then
        ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
          lusztigAdjTermM (q := q) (n := n) hadj k a (b - 1) (by
            have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub h.right; linarith [h.left])
      else 0) =
    (∑ B ∈ range (n + 2),
      if h : -((0 : ℕ) : ℤ) + (B : ℤ) = weightPairing k j - 1 then
        ((-q) ^ (-(B : ℤ))) • lusztigAdjTermL (q := q) (n := n) hadj k 0 B h
      else 0) +
    (∑ a ∈ range (n + 1), ∑ B ∈ range (n + 2),
      if h : -(a : ℤ) + (B : ℤ) = weightPairing k j then
        ((-q) ^ (-(B : ℤ)) * (q ^ ((a : ℤ) + 1))) •
          lusztigAdjTermM (q := q) (n := n) hadj k (a + 1) B (by push_cast; linarith)
      else 0) := by
  have h0 : q ≠ 0 := hq.ne_zero
  have hwt_eq : ∀ (a b : ℕ), -(a : ℤ) + (b : ℤ) = weightPairing k j - 1 →
      k + 1 • simpleRoot i + a • simpleRoot j - b • simpleRoot j =
        swapWeight j (k + 1 • simpleRoot i) := fun a b h ↦
    swapWeight_eq_add_sub j (k + 1 • simpleRoot i)
      (by rw [weightPairing_add_simpleRoot_adj k hadj]; exact h)
  have hshift_b : ∀ A ∈ range (n + 2),
      (∑ b ∈ range (n + 2),
        if h : -(A : ℤ) + (b : ℤ) = weightPairing k j ∧ 1 ≤ b then
          ((-q) ^ (-(b : ℤ)) * (-(q ^ ((A : ℤ) + 1)))) •
            lusztigAdjTermM (q := q) (n := n) hadj k A (b - 1) (by
              have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub h.right
              linarith [h.left])
        else 0) =
      ∑ B ∈ range (n + 2),
        if h : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1 then
          ((-q) ^ (-(B : ℤ)) * (q ^ (A : ℤ))) •
            lusztigAdjTermM (q := q) (n := n) hadj k A B h
        else 0 := by
    intro A _
    conv_lhs => rw [sum_range_succ' (n := n + 1)]
    conv_rhs => rw [sum_range_succ (n := n + 1)]
    have htop0 : (if h : -(A : ℤ) + ((n + 1 : ℕ) : ℤ) = weightPairing k j - 1 then
        ((-q) ^ (-((n + 1 : ℕ) : ℤ)) * (q ^ (A : ℤ))) •
          lusztigAdjTermM (q := q) (n := n) hadj k A (n + 1) h
      else 0) = 0 := by
      split_ifs with h
      · dsimp only [lusztigAdjTermM]
        rw [dotTruncF_eq_zero_of_gt (r := n + 1) j (by omega), Limits.zero_comp,
          Limits.comp_zero, Limits.comp_zero, smul_zero]
      · rfl
    simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, and_false, ↓reduceDIte, add_zero]
    rw [htop0]; simp only [add_zero]
    refine sum_congr rfl fun B _ ↦ ?_
    have hiff : (-(A : ℤ) + ((B + 1 : ℕ) : ℤ) = weightPairing k j ∧ 1 ≤ B + 1) ↔
        (-(A : ℤ) + (B : ℤ) = weightPairing k j - 1) := by
      constructor <;> intro h
      · have h1 := h.left; push_cast at h1; linarith
      · exact ⟨by push_cast; linarith, Nat.succ_le_succ (Nat.zero_le B)⟩
    by_cases hR : -(A : ℤ) + (B : ℤ) = weightPairing k j - 1
    · have hL := hiff.mpr hR
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
      have hp1 : (-q) ^ (-((B + 1 : ℕ) : ℤ)) = (-q) ^ (-(B : ℤ)) * (-q)⁻¹ := by
        rw [show -((B + 1 : ℕ) : ℤ) = -(B : ℤ) + (-1 : ℤ) by push_cast; ring,
          zpow_add₀ (neg_ne_zero.mpr h0), zpow_neg_one]
      congr 1
      rw [hp1, zpow_add₀ h0, zpow_one, inv_neg]; field_simp [h0]
    · have hL := mt hiff.mp hR
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]
  rw [Finset.sum_congr rfl hshift_b, sum_range_succ' (n := n + 1)]
  refine (add_comm _ _).trans ?_
  congr 1
  · refine sum_congr rfl fun B _ ↦ ?_
    split_ifs with h
    · simp only [Nat.cast_zero, zpow_zero, mul_one]
      congr 1
      have h0k : k + 0 • simpleRoot j = k := by simp
      have h0ki : k + 0 • simpleRoot j + 1 • simpleRoot i = k + 1 • simpleRoot i := by
        rw [h0k]
      have h0ki' : k + 1 • simpleRoot i + 0 • simpleRoot j = k + 1 • simpleRoot i := by simp
      calc lusztigAdjTermM (q := q) (n := n) hadj k 0 B h
          = (dotTruncE j 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h0k)) ≫
              dotTruncE i 1 k ≫ dotTruncF j B (k + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by rw [← hwt_eq 0 B h]; ext x; simp)) := by
            dsimp only [lusztigAdjTermM]; simp only [Category.assoc]
            rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0k)),
              eqToHom_comp_dotTruncE i 1 h0k]
            simp only [Category.assoc]
            rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0ki)),
              eqToHom_comp_dotTruncF j B h0ki]
            simp only [Category.assoc, eqToHom_trans]
        _ = dotTruncE i 1 k ≫
              (dotTruncE j 0 (k + 1 • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n) h0ki')) ≫
              dotTruncF j B (k + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by rw [← hwt_eq 0 B h]; ext x; simp)) := by
            rw [dotTruncE_zero, dotTruncE_zero, Category.id_comp, Category.id_comp]
        _ = lusztigAdjTermL hadj k 0 B h := by
            dsimp only [lusztigAdjTermL]; simp only [Category.assoc]
            rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) h0ki')),
              eqToHom_comp_dotTruncF j B h0ki']
            simp only [Category.assoc, eqToHom_trans]
    · rfl
  · refine sum_congr rfl fun a _ ↦ sum_congr rfl fun B _ ↦ ?_
    have hiff : (-((a + 1 : ℕ) : ℤ) + (B : ℤ) = weightPairing k j - 1) ↔
        (-(a : ℤ) + (B : ℤ) = weightPairing k j) := by
      push_cast; constructor <;> intro h <;> linarith
    by_cases hR : -(a : ℤ) + (B : ℤ) = weightPairing k j
    · have hL := hiff.mpr hR
      rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hR)]
      congr 1
    · have hL := mt hiff.mp hR
      rw [dite_eq_right_of_eq_false (eq_false hL), dite_eq_right_of_eq_false (eq_false hR)]

private theorem lusztigT''_comp_E_adj_S2_cancel {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
        ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
          lusztigAdjTermM (q := q) (n := n) hadj k (a + 1) b (by push_cast; linarith)
      else 0) +
    (∑ a ∈ range (n + 1), ∑ B ∈ range (n + 2),
      if h : -(a : ℤ) + (B : ℤ) = weightPairing k j then
        ((-q) ^ (-(B : ℤ)) * (q ^ ((a : ℤ) + 1))) •
          lusztigAdjTermM (q := q) (n := n) hadj k (a + 1) B (by push_cast; linarith)
      else 0) = 0 := by
  rw [sum_range_succ (n := n + 1)]
  have htop0 : ∑ b ∈ range (n + 2),
      (if h : -((n + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing k j then
        ((-q) ^ (-(b : ℤ)) * (-(q ^ (((n + 1 : ℕ) : ℤ) + 1)))) •
          lusztigAdjTermM (q := q) (n := n) hadj k (n + 1 + 1) b (by push_cast at h ⊢; linarith)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · dsimp only [lusztigAdjTermM]
      rw [dotTruncE_eq_zero_of_gt (r := n + 1 + 1) j (by omega), Limits.zero_comp, smul_zero]
    · rfl
  rw [htop0]; simp only [add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with h
  · rw [← add_smul, show (-q) ^ (-(b : ℤ)) * -(q ^ ((a : ℤ) + 1)) +
      (-q) ^ (-(b : ℤ)) * q ^ ((a : ℤ) + 1) = 0 by ring, zero_smul]
  · simp

private theorem lusztigT''_comp_E_adj_S1_trim {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (∑ a ∈ range (n + 2), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
        ((-q) ^ (-(b : ℤ))) •
          lusztigAdjTermL (q := q) (n := n) hadj k (a + 1) b (by push_cast; linarith)
      else 0) =
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 2),
      if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
        ((-q) ^ (-(b : ℤ))) •
          lusztigAdjTermL (q := q) (n := n) hadj k (a + 1) b (by push_cast; linarith)
      else 0 := by
  rw [sum_range_succ (n := n + 1)]
  have htop1 : ∑ b ∈ range (n + 2),
      (if h : -((n + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing k j then
        ((-q) ^ (-(b : ℤ))) •
          lusztigAdjTermL (q := q) (n := n) hadj k (n + 1 + 1) b (by push_cast at h ⊢; linarith)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · dsimp only [lusztigAdjTermL]
      rw [dotTruncE_eq_zero_of_gt (r := n + 1 + 1) j (by omega), Limits.zero_comp,
        Limits.comp_zero, smul_zero]
    · rfl
  rw [htop1]; simp only [add_zero]

theorem lusztigT''_comp_E_adj (hq : IsGenericQuantumParameter q) {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 1 k ≫ lusztigT'' j (k + 1 • simpleRoot i) =
      lusztigT'' j k ≫
        (dotTruncE i 1 (swapWeight j k) ≫
            dotTruncE j 1 (swapWeight j k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj hadj k)) -
          q • (dotTruncE j 1 (swapWeight j k) ≫
            dotTruncE i 1 (swapWeight j k + 1 • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj' hadj k)))) := by
  have hpairE : weightPairing (k + 1 • simpleRoot i) j = weightPairing k j - 1 :=
    weightPairing_add_simpleRoot_adj k hadj
  rw [lusztigT''_eq_single_sum_FE hq j (k + 1 • simpleRoot i),
    ← lusztigT''SingleFE_eq_of_ge (Nat.le_succ n),
    lusztigT''_eq_single_sum_FE hq j k,
    ← lusztigT''SingleFE_eq_of_ge (Nat.le_succ n),
    lusztigT''SingleFE_def, lusztigT''SingleFE_def,
    Preadditive.comp_sum, Preadditive.sum_comp]
  have hRterm : ∀ a ∈ range (n + 2),
      (∑ b ∈ range (n + 2),
        if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
          ((-q) ^ (-(b : ℤ))) •
            (dotTruncE (q := q) (n := n) j a k ≫ dotTruncF j b (k + a • simpleRoot j) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub j k h)))
        else 0) ≫
        (dotTruncE i 1 (swapWeight j k) ≫
            dotTruncE j 1 (swapWeight j k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj hadj k)) -
          q • (dotTruncE j 1 (swapWeight j k) ≫
            dotTruncE i 1 (swapWeight j k + 1 • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_add_simpleRoot_adj' hadj k)))) =
      ∑ b ∈ range (n + 2),
        ((if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
            ((-q) ^ (-(b : ℤ))) •
              lusztigAdjTermL (q := q) (n := n) hadj k (a + 1) b (by push_cast; linarith)
          else 0) +
        (if h : -(a : ℤ) + (b : ℤ) = weightPairing k j then
            ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
              lusztigAdjTermM (q := q) (n := n) hadj k (a + 1) b (by push_cast; linarith)
          else 0) +
        (if h : -(a : ℤ) + (b : ℤ) = weightPairing k j ∧ 1 ≤ b then
            ((-q) ^ (-(b : ℤ)) * (-(q ^ ((a : ℤ) + 1)))) •
              lusztigAdjTermM (q := q) (n := n) hadj k a (b - 1) (by
                have hbc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub h.right
                linarith [h.left])
          else 0)) := by
    intro a _
    rw [Preadditive.sum_comp]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases h : -(a : ℤ) + (b : ℤ) = weightPairing k j
    · simp only [h, true_and, ↓reduceDIte, Linear.smul_comp]
      exact lusztigT''_comp_E_adj_step hq hadj k a b h
    · simp [h]
  rw [Finset.sum_congr rfl hRterm]
  simp_rw [Finset.sum_add_distrib]
  rw [lusztigT''_comp_E_adj_S3 hq hadj k]
  have hS2 := lusztigT''_comp_E_adj_S2_cancel (q := q) (n := n) hadj k
  have hS1 := lusztigT''_comp_E_adj_S1_trim (q := q) (n := n) hadj k
  have hrearr : ∀ (s1 s2 s3a s3b : dotTruncObj (q := q) m n k ⟶
      dotTruncObj m n (swapWeight j (k + 1 • simpleRoot i))),
      s1 + s2 + (s3a + s3b) = s1 + s3a + (s2 + s3b) := fun _ _ _ _ ↦ by abel
  rw [hrearr, hS2, add_zero, hS1, sum_range_succ' (n := n + 1)]
  congr 1
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [Preadditive.comp_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have hiff : (-((a + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing (k + 1 • simpleRoot i) j) ↔
        (-(a : ℤ) + (b : ℤ) = weightPairing k j) := by
      rw [hpairE]; push_cast; constructor <;> intro h <;> linarith
    by_cases h2 : -(a : ℤ) + (b : ℤ) = weightPairing k j
    · have h1 := hiff.mpr h2
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
        Linear.comp_smul]
    · have h1 : ¬ (-((a + 1 : ℕ) : ℤ) + (b : ℤ) = weightPairing (k + 1 • simpleRoot i) j) :=
        mt hiff.mp h2
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
        Limits.comp_zero]
  · rw [Preadditive.comp_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    have hiff : (-((0 : ℕ) : ℤ) + (B : ℤ) = weightPairing (k + 1 • simpleRoot i) j) ↔
        (-((0 : ℕ) : ℤ) + (B : ℤ) = weightPairing k j - 1) := by rw [hpairE]
    by_cases h2 : -((0 : ℕ) : ℤ) + (B : ℤ) = weightPairing k j - 1
    · have h1 := hiff.mpr h2
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
        Linear.comp_smul]
    · have h1 : ¬ (-((0 : ℕ) : ℤ) + (B : ℤ) = weightPairing (k + 1 • simpleRoot i) j) :=
        mt hiff.mp h2
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
        Limits.comp_zero]

/-- Three-strand braiding-generator intertwining for $T''$:
$T''_{i,-1} T''_{j,-1} E_i \mathbf{1}_{\underline{k}} = E_j T''_{i,-1} T''_{j,-1}
\mathbf{1}_{\underline{k}}$ when $|i - j| = 1$. -/
theorem lusztigT''_braid_E (hq : IsGenericQuantumParameter q) {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 1 k ≫
        lusztigT'' j (k + 1 • simpleRoot i) ≫
        lusztigT'' i (swapWeight j (k + 1 • simpleRoot i)) =
      lusztigT'' j k ≫
        lusztigT'' i (swapWeight j k) ≫
        dotTruncE j 1 (swapWeight i (swapWeight j k)) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_braid_add_simpleRoot hadj k)) := by
  have h0 : q ≠ 0 := hq.ne_zero
  have h1 : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hij : i ≠ j := by intro he; subst he; omega
  have hji : j ≠ i := hij.symm
  have hadj' : j.val + 1 = i.val ∨ i.val + 1 = j.val := hadj.symm
  let w : GlWeight m := swapWeight j k
  have hwt_ij : w + 1 • simpleRoot i + 1 • simpleRoot j = swapWeight j (k + 1 • simpleRoot i) :=
    swapWeight_add_simpleRoot_adj hadj k
  have hwt_ji : w + 1 • simpleRoot j + 1 • simpleRoot i = swapWeight j (k + 1 • simpleRoot i) :=
    swapWeight_add_simpleRoot_adj' hadj k
  have htgt : swapWeight i w + 1 • simpleRoot j =
      swapWeight i (swapWeight j (k + 1 • simpleRoot i)) :=
    swapWeight_braid_add_simpleRoot hadj k
  -- Commute `E_i` past `T''_j`
  rw [← Category.assoc, lusztigT''_comp_E_adj hq hadj k, Category.assoc]
  congr 1
  rw [Preadditive.sub_comp, Linear.smul_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, eqToHom_comp_lusztigT'' i hwt_ij, eqToHom_comp_lusztigT'' i hwt_ji]
  -- Define the four words appearing after `lusztigT'' i w`
  let mFji : dotTruncObj (q := q) m n (swapWeight i w) ⟶
      dotTruncObj m n (swapWeight i (swapWeight j (k + 1 • simpleRoot i))) :=
    dotTruncF i 1 (swapWeight i w) ≫
      dotTruncE j 1 (swapWeight i w - 1 • simpleRoot i) ≫
      dotTruncE i 1 (swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot j) ≫
      eqToHom (congrArg (dotTruncObj m n) (by rw [← htgt]; abel))
  let mFij : dotTruncObj (q := q) m n (swapWeight i w) ⟶
      dotTruncObj m n (swapWeight i (swapWeight j (k + 1 • simpleRoot i))) :=
    dotTruncF i 1 (swapWeight i w) ≫
      dotTruncE i 1 (swapWeight i w - 1 • simpleRoot i) ≫
      dotTruncE j 1 (swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (by rw [← htgt]; ext x; simp))
  let mjiF : dotTruncObj (q := q) m n (swapWeight i w) ⟶
      dotTruncObj m n (swapWeight i (swapWeight j (k + 1 • simpleRoot i))) :=
    dotTruncE j 1 (swapWeight i w) ≫
      dotTruncE i 1 (swapWeight i w + 1 • simpleRoot j) ≫
      dotTruncF i 1 (swapWeight i w + 1 • simpleRoot j + 1 • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (by rw [← htgt]; ext x; simp))
  let mijF : dotTruncObj (q := q) m n (swapWeight i w) ⟶
      dotTruncObj m n (swapWeight i (swapWeight j (k + 1 • simpleRoot i))) :=
    dotTruncE i 1 (swapWeight i w) ≫
      dotTruncE j 1 (swapWeight i w + 1 • simpleRoot i) ≫
      dotTruncF i 1 (swapWeight i w + 1 • simpleRoot i + 1 • simpleRoot j) ≫
      eqToHom (congrArg (dotTruncObj m n) (by rw [← htgt]; abel))
  have hterm1 :
      dotTruncE (q := q) (n := n) i 1 w ≫ dotTruncE j 1 (w + 1 • simpleRoot i) ≫
          lusztigT'' i (w + 1 • simpleRoot i + 1 • simpleRoot j) ≫
          eqToHom (congrArg (dotTruncObj m n) (congrArg (swapWeight i) hwt_ij)) =
      (-(q ^ weightPairing w i)) • (lusztigT'' i w ≫ mFji) -
        (-(q ^ (weightPairing w i + 1))) • (lusztigT'' i w ≫ mFij) := by
    rw [← Category.assoc (dotTruncE j 1 _), lusztigT''_comp_E_adj hq hadj' (w + 1 • simpleRoot i)]
    rw [Category.assoc, ← Category.assoc (dotTruncE i 1 w), lusztigT''_comp_E_same hq i w]
    simp only [Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
      smul_smul, Category.assoc, eqToHom_trans, mFji, mFij]
    have hsw_i : swapWeight i w - 1 • simpleRoot i = swapWeight i (w + 1 • simpleRoot i) :=
      swapWeight_add_simpleRoot_same i w
    have hsw_ij : swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot j =
        swapWeight i (w + 1 • simpleRoot i) + 1 • simpleRoot j := by rw [hsw_i]
    have hsw_ii : swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i =
        swapWeight i (w + 1 • simpleRoot i) + 1 • simpleRoot i := by rw [hsw_i]
    congr 1
    · congr 1
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_i)),
        eqToHom_comp_dotTruncE j 1 hsw_i]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ij)),
        eqToHom_comp_dotTruncE i 1 hsw_ij]
      simp only [Category.assoc, eqToHom_trans]
    · congr 1
      · rw [zpow_add₀ h0, zpow_one]; ring
      · rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_i)),
          eqToHom_comp_dotTruncE i 1 hsw_i]
        simp only [Category.assoc]
        rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_ii)),
          eqToHom_comp_dotTruncE j 1 hsw_ii]
        simp only [Category.assoc, eqToHom_trans]
  have hterm2 :
      q • (dotTruncE (q := q) (n := n) j 1 w ≫ dotTruncE i 1 (w + 1 • simpleRoot j) ≫
          lusztigT'' i (w + 1 • simpleRoot j + 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (congrArg (swapWeight i) hwt_ji))) =
      (-(q ^ weightPairing w i)) • (lusztigT'' i w ≫ mjiF) -
        (-(q ^ (weightPairing w i + 1))) • (lusztigT'' i w ≫ mijF) := by
    rw [← Category.assoc (dotTruncE i 1 _), lusztigT''_comp_E_same hq i (w + 1 • simpleRoot j),
      weightPairing_add_simpleRoot_adj w hadj', Linear.smul_comp, Linear.comp_smul, smul_smul]
    have hq_cancel : q * -(q ^ (weightPairing w i - 1)) = -(q ^ weightPairing w i) := by
      rw [zpow_sub₀ h0, zpow_one]; field_simp [h0]
    rw [hq_cancel, ← Category.assoc (dotTruncE j 1 w), ← Category.assoc (dotTruncE j 1 w),
      lusztigT''_comp_E_adj hq hadj' w]
    simp only [Preadditive.sub_comp, Linear.smul_comp, Preadditive.comp_sub, Linear.comp_smul,
      smul_sub, smul_smul, Category.assoc, eqToHom_trans, mjiF, mijF]
    have hsw_j1 : swapWeight i w + 1 • simpleRoot j + 1 • simpleRoot i =
        swapWeight i (w + 1 • simpleRoot j) := swapWeight_add_simpleRoot_adj hadj' w
    have hsw_j2 : swapWeight i w + 1 • simpleRoot i + 1 • simpleRoot j =
        swapWeight i (w + 1 • simpleRoot j) := swapWeight_add_simpleRoot_adj' hadj' w
    congr 1
    · congr 1
      rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_j1)),
        eqToHom_comp_dotTruncF i 1 hsw_j1]
      simp only [Category.assoc, eqToHom_trans]
    · congr 1
      · rw [zpow_add₀ h0, zpow_one]; ring
      · rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hsw_j2)),
          eqToHom_comp_dotTruncF i 1 hsw_j2]
        simp only [Category.assoc, eqToHom_trans]
  rw [hterm1, hterm2]
  have hsw11 : ∀ u : GlWeight m,
      dotTruncF (q := q) (n := n) i 1 u ≫ dotTruncE i 1 (u - 1 • simpleRoot i) -
        dotTruncE i 1 u ≫ dotTruncF i 1 (u + 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) =
      quantumInteger q (weightPairing u i) •
        eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
    intro u
    rw [dotTrunc_switch i 1 1 u]
    simp only [min_self, Nat.reduceAdd, sum_range_succ, range_one, sum_singleton,
      qBinom_zero_right, one_smul, qBinom_one_right h1, Nat.sub_zero, zero_le, and_self,
      ↓reduceDIte, le_refl, Nat.reduceSub, add_sub_cancel_right]
    have hT : u + 0 • simpleRoot i - 0 • simpleRoot i =
        u - 1 • simpleRoot i + 1 • simpleRoot i := by ext x; simp
    have h00 : dotTruncE (q := q) (n := n) i 0 u ≫ dotTruncF i 0 (u + 0 • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) hT) =
        eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
      have hE0 : u + 0 • simpleRoot i = u := by simp
      have hF0 : u - 0 • simpleRoot i = u := by simp
      calc dotTruncE (q := q) (n := n) i 0 u ≫ dotTruncF i 0 (u + 0 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) hT)
          = (dotTruncE i 0 u ≫ eqToHom (congrArg (dotTruncObj m n) hE0)) ≫
              (dotTruncF i 0 u ≫ eqToHom (congrArg (dotTruncObj m n) hF0)) ≫
              eqToHom (congrArg (dotTruncObj m n) (by ext x; simp)) := by
            simp only [Category.assoc]
            rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hE0)),
              eqToHom_comp_dotTruncF i 0 hE0]
            simp only [Category.assoc, eqToHom_trans]
        _ = _ := by rw [dotTruncE_zero, dotTruncF_zero, Category.id_comp, Category.id_comp]
    rw [h00]; abel
  have hpairA : mFji - mjiF =
      quantumInteger q (-weightPairing w i - 1) •
        (dotTruncE j 1 (swapWeight i w) ≫ eqToHom (congrArg (dotTruncObj m n) htgt)) := by
    dsimp only [mFji, mjiF]
    have hcommA : swapWeight i w + 1 • simpleRoot j - 1 • simpleRoot i =
        swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot j := by abel
    rw [← Category.assoc (dotTruncF i 1 _), dotTrunc_comm_EF hji 1 1 (swapWeight i w),
      Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hcommA)),
      eqToHom_comp_dotTruncE i 1 hcommA]
    simp only [Category.assoc, eqToHom_trans]
    have hsw := hsw11 (swapWeight i w + 1 • simpleRoot j)
    rw [weightPairing_add_simpleRoot_adj _ hadj', weightPairing_swapWeight] at hsw
    have hwtA : swapWeight i w + 1 • simpleRoot j - 1 • simpleRoot i + 1 • simpleRoot i =
        swapWeight i (swapWeight j (k + 1 • simpleRoot i)) := by rw [← htgt]; ext x; simp
    have hpre := congrArg (fun f ↦ dotTruncE (q := q) (n := n) j 1 (swapWeight i w) ≫ f ≫
      eqToHom (congrArg (dotTruncObj m n) hwtA)) hsw
    simpa only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, eqToHom_trans] using hpre
  have hpairB : mFij - mijF =
      quantumInteger q (-weightPairing w i) •
        (dotTruncE j 1 (swapWeight i w) ≫ eqToHom (congrArg (dotTruncObj m n) htgt)) := by
    dsimp only [mFij, mijF]
    have hsw := hsw11 (swapWeight i w)
    rw [weightPairing_swapWeight] at hsw
    have hwtB : swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i + 1 • simpleRoot j =
        swapWeight i (swapWeight j (k + 1 • simpleRoot i)) := by rw [← htgt]; ext x; simp
    have hpost := congrArg (fun f ↦ f ≫
      dotTruncE (q := q) (n := n) j 1 (swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) hwtB)) hsw
    simp only [Preadditive.sub_comp, Linear.smul_comp, Category.assoc] at hpost
    have hswB1 : swapWeight i w + 1 • simpleRoot i - 1 • simpleRoot i =
        swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i := by ext x; simp
    have hswB2 : swapWeight i w =
        swapWeight i w - 1 • simpleRoot i + 1 • simpleRoot i := by ext x; simp
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hswB1)),
      eqToHom_comp_dotTruncE j 1 hswB1,
      ← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hswB2)),
      eqToHom_comp_dotTruncE j 1 hswB2] at hpost
    simp only [Category.assoc] at hpost
    rw [← Category.assoc (dotTruncF i 1 (swapWeight i w + 1 • simpleRoot i)),
      dotTrunc_comm_EF hji 1 1 (swapWeight i w + 1 • simpleRoot i)] at hpost
    simpa only [Category.assoc, eqToHom_trans] using hpost
  have hcomb :
      (-(q ^ weightPairing w i)) • (lusztigT'' (q := q) (n := n) i w ≫ (mFji - mjiF)) -
        (-(q ^ (weightPairing w i + 1))) • (lusztigT'' i w ≫ (mFij - mijF)) =
      lusztigT'' i w ≫ dotTruncE j 1 (swapWeight i w) ≫
        eqToHom (congrArg (dotTruncObj m n) htgt) := by
    rw [hpairA, hpairB, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, ← sub_smul]
    have hscalar :
        -(q ^ weightPairing w i) * quantumInteger q (-weightPairing w i - 1) -
          -(q ^ (weightPairing w i + 1)) * quantumInteger q (-weightPairing w i) = 1 := by
      have hqi := quantumInteger_mul_q_sub_pred hq (-weightPairing w i)
      rw [zpow_add₀ h0, zpow_one]
      have hprod : q ^ weightPairing w i * q ^ (-weightPairing w i) = 1 := by
        rw [← zpow_add₀ h0, add_neg_cancel, zpow_zero]
      linear_combination q ^ weightPairing w i * hqi + hprod
    rw [hscalar, one_smul K]
  rw [← hcomb]
  simp only [Preadditive.comp_sub, smul_sub]
  abel

/-- Three-strand braiding-generator intertwining for $T_i$:
$T_i T_j E_i \mathbf{1}_{\underline{k}} = E_j T_i T_j \mathbf{1}_{\underline{k}}$ when
$|i - j| = 1$. -/
theorem braidGenT_braid_E {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    dotTruncE (q := (u : K)) (n := n) i 1 k ≫
        braidGenT v j (k + 1 • simpleRoot i) ≫
        braidGenT v i (swapWeight j (k + 1 • simpleRoot i)) =
      braidGenT v j k ≫
        braidGenT v i (swapWeight j k) ≫
        dotTruncE j 1 (swapWeight i (swapWeight j k)) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_braid_add_simpleRoot hadj k)) := by
  simp only [braidGenT_def]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [lusztigT''_braid_E hq hadj k]
  congr 1
  have hm1 : (-1 : K) ≠ 0 := by norm_num
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  have hcoord : ∀ (a b c : ℤ),
      ((-1 : K) ^ (a + a * b) * (u : K) ^ a * (v : K) ^ (-(a * b))) *
        ((-1 : K) ^ (c + c * b) * (u : K) ^ c * (v : K) ^ (-(c * b))) =
      (-1 : K) ^ ((a + c) + (a + c) * b) * (u : K) ^ (a + c) * (v : K) ^ (-((a + c) * b)) := by
    intro a b c
    calc ((-1 : K) ^ (a + a * b) * (u : K) ^ a * (v : K) ^ (-(a * b))) *
          ((-1 : K) ^ (c + c * b) * (u : K) ^ c * (v : K) ^ (-(c * b)))
        = ((-1 : K) ^ (a + a * b) * (-1 : K) ^ (c + c * b)) *
            ((u : K) ^ a * (u : K) ^ c) *
            ((v : K) ^ (-(a * b)) * (v : K) ^ (-(c * b))) := by ring
      _ = (-1 : K) ^ ((a + c) + (a + c) * b) * (u : K) ^ (a + c) *
            (v : K) ^ (-((a + c) * b)) := by
          rw [← zpow_add₀ hm1, ← zpow_add₀ hu, ← zpow_add₀ hv]
          congr 2 <;> congr 1 <;> ring
  rcases hadj with h | h
  · set a := k ⟨i.val, by omega⟩
    set b := k ⟨j.val, by omega⟩
    set c := k ⟨j.val + 1, by omega⟩
    have hc1 : (k + 1 • simpleRoot i) ⟨j.val, by omega⟩ = b - 1 := by
      simp only [Pi.add_apply, one_nsmul, simpleRoot, ← h, show ¬ (i.val + 1 = i.val) by omega,
        ↓reduceIte, b]; ring
    have hc2 : (k + 1 • simpleRoot i) ⟨j.val + 1, by omega⟩ = c := by
      simp only [Pi.add_apply, one_nsmul, simpleRoot, (show ¬ (j.val + 1 = i.val) by omega),
        (show ¬ (j.val + 1 = i.val + 1) by omega), ↓reduceIte, add_zero, c]
    have hc3 : swapWeight j (k + 1 • simpleRoot i) ⟨i.val, by omega⟩ = a + 1 := by
      simp only [swapWeight, Pi.add_apply, one_nsmul, simpleRoot,
        (show ¬ (i.val = j.val) by omega), (show ¬ (i.val = j.val + 1) by omega), ↓reduceIte, a]
    have hc4 : swapWeight j (k + 1 • simpleRoot i) ⟨i.val + 1, by omega⟩ = c := by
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
    have hc1 : (k + 1 • simpleRoot i) ⟨j.val, by omega⟩ = a := by
      simp only [Pi.add_apply, one_nsmul, simpleRoot, (show ¬ (j.val = i.val) by omega),
        (show ¬ (j.val = i.val + 1) by omega), ↓reduceIte, add_zero, a]
    have hc2 : (k + 1 • simpleRoot i) ⟨j.val + 1, by omega⟩ = b + 1 := by
      simp only [Pi.add_apply, one_nsmul, simpleRoot, h1, ↓reduceIte, b]
    have hc3 : swapWeight j (k + 1 • simpleRoot i) ⟨i.val, by omega⟩ = a := by
      simp only [swapWeight, ← h, show ¬ (j.val + 1 = j.val) by omega, ↓reduceIte]; exact hc1
    have hc4 : swapWeight j (k + 1 • simpleRoot i) ⟨i.val + 1, by omega⟩ = c - 1 := by
      simp only [swapWeight, Pi.add_apply, one_nsmul, simpleRoot,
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
        ((-1 : K) ^ (x + x * y) * (u : K) ^ x * (v : K) ^ (-(x * y))) *
          ((-1 : K) ^ (x + x * z) * (u : K) ^ x * (v : K) ^ (-(x * z))) =
        (-1 : K) ^ (2 * x + x * (y + z)) * (u : K) ^ (2 * x) * (v : K) ^ (-(x * (y + z))) := by
      intro x y z
      calc _ = ((-1 : K) ^ (x + x * y) * (-1 : K) ^ (x + x * z)) *
              ((u : K) ^ x * (u : K) ^ x) *
              ((v : K) ^ (-(x * y)) * (v : K) ^ (-(x * z))) := by ring
        _ = _ := by
            rw [← zpow_add₀ hm1, ← zpow_add₀ hu, ← zpow_add₀ hv]
            congr 2 <;> congr 1 <;> ring
    rw [hcomb2 a (c - 1) (b + 1), hcomb2 a c b, show c - 1 + (b + 1) = c + b by ring]

end LusztigCommutation

end Papers.arxiv_1210_6437

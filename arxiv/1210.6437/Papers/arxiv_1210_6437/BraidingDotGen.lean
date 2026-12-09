/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingDotSerre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lusztig's Braid Group Generators $T''_{i,-1}$ and $T_i$ in $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the definitions, Lemma 6.1.1 (`le:singlesum`), and base-case specializations of §6.1
of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. Lusztig's element $T''_{i,-1} \mathbf{1}_{\underline{k}}$ (`lusztigT''`, Eq. (6.2) `eq:temp3`)
   and **Lemma 6.1.1 (`le:singlesum`)** (`lusztigT''_eq_single_sum` and
   `lusztigT''_eq_single_sum_FE`), proved directly from `DotRelPred.rel_switch` and the
   $q$-binomial alternating sum identity `qBinom_alt_sum`.
2. The rescaled generator $T_i \mathbf{1}_{\underline{k}}$ (`braidGenT`) and its specializations
   at zero-strands (`braidGenT_zero_left`, `braidGenT_zero_right`) and $(1, 1)$
   (`braidGenT_one_one`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 3. Lusztig's $T''_{i,-1}$, Lemma 6.1.1 (`le:singlesum`), and $T_i$ -/

section LusztigT

variable {K : Type u} [Field K] {q : K}

/-- Lusztig's braiding element $T''_{i,-1} \mathbf{1}_{\underline{k}} \in
\mathbf{1}_{s_i(\underline{k})} \dot{U}^n(\mathfrak{gl}_m) \mathbf{1}_{\underline{k}}$
(Eq. (6.2) `eq:temp3` of `arXiv:1210.6437v4`). -/
def lusztigT'' {q : K} {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
    if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i then
      ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
        (dotTruncE i c k ≫
          dotTruncF i b (k + c • simpleRoot i) ≫
          dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)))
    else 0

/-- Single-sum `F E` expression for $T''_{i,-1}$ over `range (N + 1)`. -/
def lusztigT''SingleFE {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1), if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then
    ((-q) ^ (-(B : ℤ))) • (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h))) else 0

/-- Single-sum `E F` expression for $T''_{i,-1}$ over `range (N + 1)`. -/
def lusztigT''SingleEF {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1), if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then
    ((-q) ^ (-(B : ℤ))) • (dotTruncF i B k ≫ dotTruncE i A (k - B • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h))) else 0

theorem lusztigT''SingleFE_def {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleFE (q := q) (n := n) N i k = ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then ((-q) ^ (-(B : ℤ))) • (dotTruncE i A k ≫
        dotTruncF i B (k + A • simpleRoot i) ≫ eqToHom (congrArg (dotTruncObj m n)
          (swapWeight_eq_add_sub i k h))) else 0 := by rfl

theorem lusztigT''SingleEF_def {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then ((-q) ^ (-(B : ℤ))) • (dotTruncF i B k ≫
        dotTruncE i A (k - B • simpleRoot i) ≫ eqToHom (congrArg (dotTruncObj m n)
          (swapWeight_eq_sub_add i k h))) else 0 := by rfl

theorem lusztigT''SingleFE_eq_of_ge {m n : ℕ} {N : ℕ} (hN : n ≤ N)
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleFE (q := q) (n := n) N i k = lusztigT''SingleFE n i k := by
  unfold lusztigT''SingleFE
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · refine sum_congr rfl fun A _ ↦ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
      fun B _ hBn ↦ ?_).symm
    simp only [mem_range, not_lt] at hBn
    split_ifs with h
    · rw [dotTruncF_eq_zero_of_gt i (by omega), Limits.zero_comp, Limits.comp_zero, smul_zero]
    · rfl
  · intro A _ hAn
    simp only [mem_range, not_lt] at hAn
    exact Finset.sum_eq_zero fun B _ ↦ by
      split_ifs with h
      · rw [dotTruncE_eq_zero_of_gt i (by omega), Limits.zero_comp, smul_zero]
      · rfl

theorem lusztigT''SingleEF_eq_of_ge {m n : ℕ} {N : ℕ} (hN : n ≤ N)
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = lusztigT''SingleEF n i k := by
  unfold lusztigT''SingleEF
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · refine sum_congr rfl fun A _ ↦ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
      fun B _ hBn ↦ ?_).symm
    simp only [mem_range, not_lt] at hBn
    split_ifs with h
    · rw [dotTruncF_eq_zero_of_gt i (by omega), Limits.zero_comp, smul_zero]
    · rfl
  · intro A _ hAn
    simp only [mem_range, not_lt] at hAn
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs with h
    · rw [dotTruncE_eq_zero_of_gt i (by omega), Limits.zero_comp, Limits.comp_zero, smul_zero]
    · rfl

/-- When $-A + B = \langle \underline{k}, \alpha_i \rangle$, $E_i^{(A)} F_i^{(B)}
\mathbf{1}_{\underline{k}} = F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$. -/
theorem dotTrunc_switch_zero_pairing (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) = weightPairing k i) :
    dotTruncF (q := q) (n := n) i B k ≫
        dotTruncE i A (k - B • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)) =
      dotTruncE i A k ≫
        dotTruncF i B (k + A • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h)) := by
  have hsw := dotTrunc_switch (q := q) (n := n) i A B k
  have htop : weightPairing k i + (A : ℤ) - (B : ℤ) = 0 := by linarith
  rw [htop] at hsw
  have hsum : ∑ t ∈ range (min A B + 1),
      qBinom q (0 : ℤ) t •
        (if ht : t ≤ A ∧ t ≤ B then
          dotTruncE (q := q) (n := n) i (A - t) k ≫
          dotTruncF i (B - t) (k + (A - t) • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (weight_switch_eq k i ht))
        else 0) =
      dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring)) := by
    rw [Finset.sum_eq_single 0]
    · simp [qBinom_zero_right]
    · intro t _ ht0
      have hz : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [hz, qBinom_eq_zero_of_nat_lt hq (Nat.pos_of_ne_zero ht0), zero_smul]
    · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
  rw [hsum] at hsw
  rw [← Category.assoc, hsw]
  simp only [Category.assoc, eqToHom_trans]

theorem lusztigT''SingleEF_eq_FE (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = lusztigT''SingleFE N i k := by
  unfold lusztigT''SingleEF lusztigT''SingleFE
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  split_ifs with h
  · rw [dotTrunc_switch_zero_pairing hq i k h]
  · rfl

private theorem lusztigT''_triple_expand {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m)
    (a b c : ℕ) (h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i) :
    dotTruncE (q := q) (n := n) i c k ≫
      dotTruncF i b (k + c • simpleRoot i) ≫
      dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)) =
    ∑ t ∈ range (min a b + 1),
      (qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
        (if ht : t ≤ a ∧ t ≤ b then
          dotTruncE i (a + c - t) k ≫
          dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
            have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
              Nat.cast_sub (by omega)
            have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub ht.right
            linarith)))
        else 0) := by
  rw [← Category.assoc (dotTruncF i b _), dotTrunc_switch i a b (k + c • simpleRoot i)]
  have htop : weightPairing (k + c • simpleRoot i) i + (a : ℤ) - (b : ℤ) = (c : ℤ) := by
    rw [weightPairing_add_simpleRoot]; linarith
  rw [htop, Preadditive.sum_comp, Preadditive.comp_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Linear.smul_comp, Linear.comp_smul]
  split_ifs with ht
  · have hE := dotTrunc_div_E (q := q) (n := n) i c (a - t) k
    have hsum_eq : c + (a - t) = a + c - t := by omega
    have hbin_eq : qBinom q ((c + (a - t) : ℕ) : ℤ) c = qBinom q ((a + c - t : ℕ) : ℤ) c := by
      rw [hsum_eq]
    rw [hbin_eq] at hE
    have hE' : dotTruncE (q := q) (n := n) i c k ≫
        dotTruncE i (a - t) (k + c • simpleRoot i) =
        qBinom q ((a + c - t : ℕ) : ℤ) c •
          (dotTruncE i (a + c - t) k ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              rw [Nat.cast_sub ht.left, Nat.cast_sub (show t ≤ a + c by omega), Nat.cast_add]
              ring))) := by
      rw [hE, ← dotTruncE_cast i hsum_eq k, Category.assoc, eqToHom_trans]
    rw [← Category.assoc (dotTruncE i c k), ← Category.assoc (dotTruncE i c k), hE',
      Linear.smul_comp, Linear.smul_comp, smul_smul, Category.assoc, Category.assoc]
    congr 1
    have hEqW : k + (a + c - t) • simpleRoot i =
        k + c • simpleRoot i + (a - t) • simpleRoot i := by
      ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [Nat.cast_sub ht.left, Nat.cast_sub (show t ≤ a + c by omega), Nat.cast_add]; ring
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hEqW)),
      eqToHom_comp_dotTruncF i (b - t) hEqW]
    simp only [Category.assoc, eqToHom_trans]
  · simp

private theorem lusztigT''_lhs_to_quad (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k =
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧
          t ≤ c ∧ a + c - t ≤ n then
        ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
          (dotTruncE i (a + c - t) k ≫
            dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
              have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                Nat.cast_sub (by omega)
              have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) :=
                Nat.cast_sub h.right.right.left
              linarith [h.left]))))
      else 0 := by
  unfold lusztigT''
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ sum_congr rfl fun c hc ↦ ?_
  simp only [mem_range] at ha hb hc
  by_cases h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i
  · simp only [h, ↓reduceDIte, lusztigT''_triple_expand i k a b c h, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (show min a b + 1 ≤ n + 1 by omega))]
    · refine sum_congr rfl fun t ht ↦ ?_; simp only [mem_range] at ht
      have htab : t ≤ a ∧ t ≤ b := ⟨by omega, by omega⟩
      simp only [htab, true_and, and_self, ↓reduceDIte, smul_smul, mul_assoc]
      split_ifs with hcond
      · rfl
      · by_cases htc : t ≤ c
        · have hAn : n < a + c - t := by
            by_contra hle; exact hcond ⟨htc, Nat.le_of_not_lt hle⟩
          rw [dotTruncE_eq_zero_of_gt i hAn, Limits.zero_comp, smul_zero]
        · rw [qBinom_eq_zero_of_nat_lt hq (by omega), zero_mul, mul_zero, mul_zero, zero_smul]
    · intro t _ ht; simp only [mem_range, not_lt] at ht
      split_ifs with hcond
      · omega
      · rfl
  · simp [h]

private theorem lusztigT''_rhs_to_quad {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
      if hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i then
        (∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1),
          (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
            qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
          (dotTruncE (q := q) (n := n) i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k hAB)))
      else 0) =
    ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
        ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
          (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.left)))
      else 0 := by
  refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
  simp only [mem_range] at hA hB
  by_cases hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i
  · simp only [hAB, true_and, ↓reduceDIte, Finset.sum_smul]
    by_cases hkA : IsNBounded n (k + A • simpleRoot i)
    · have hBA_le : B + A ≤ n := by
        have h1 := hkA ⟨i.val, by omega⟩; have h2 := hkA ⟨i.val + 1, by omega⟩
        simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
          ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega] at h1 h2
        simp only [weightPairing] at hAB; omega
      rw [← Finset.sum_subset (Finset.range_mono (show A + 1 ≤ n + 1 by omega))]
      · refine sum_congr rfl fun c hc ↦ ?_; simp only [mem_range] at hc
        rw [← Finset.sum_subset (Finset.range_mono (show c + 1 ≤ n + 1 by omega))]
        · refine sum_congr rfl fun t ht ↦ ?_; simp only [mem_range] at ht
          split_ifs with hcond
          · rfl
          · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
        · intro t _ ht; simp only [mem_range, not_lt] at ht
          split_ifs with hcond
          · omega
          · rfl
      · intro c _ hc; simp only [mem_range, not_lt] at hc
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        split_ifs with hcond
        · omega
        · rfl
    · have hE0 : dotTruncE (q := q) (n := n) i A k = 0 :=
        dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hkA _
      simp [hE0]
  · simp [hAB]

private theorem lusztigT''_quad_bij {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧
          t ≤ c ∧ a + c - t ≤ n then
        ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
          (dotTruncE (q := q) (n := n) i (a + c - t) k ≫
            dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
              have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                Nat.cast_sub (by omega)
              have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) :=
                Nat.cast_sub h.right.right.left
              linarith [h.left]))))
      else 0) =
    ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
        ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
          (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.left)))
      else 0 := by
  let S := (range (n + 1) ×ˢ range (n + 1)) ×ˢ (range (n + 1) ×ˢ range (n + 1))
  have hfoldL :
      (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
        if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧
            t ≤ c ∧ a + c - t ≤ n then
          ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) *
            qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
            (dotTruncE (q := q) (n := n) i (a + c - t) k ≫
              dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                  Nat.cast_sub (by omega)
                have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) :=
                  Nat.cast_sub h.right.right.left
                linarith [h.left]))))
        else 0) =
      ∑ p ∈ S.filter (fun p ↦
          -(p.fst.fst : ℤ) + (p.fst.snd : ℤ) - (p.snd.fst : ℤ) = weightPairing k i ∧
          p.snd.snd ≤ p.fst.fst ∧ p.snd.snd ≤ p.fst.snd ∧ p.snd.snd ≤ p.snd.fst ∧
          p.fst.fst + p.snd.fst - p.snd.snd ≤ n),
        if h : -(p.fst.fst : ℤ) + (p.fst.snd : ℤ) - (p.snd.fst : ℤ) = weightPairing k i ∧
            p.snd.snd ≤ p.fst.fst ∧ p.snd.snd ≤ p.fst.snd ∧ p.snd.snd ≤ p.snd.fst ∧
            p.fst.fst + p.snd.fst - p.snd.snd ≤ n then
          ((-1 : K) ^ p.fst.snd * q ^ ((p.fst.fst : ℤ) * (p.snd.fst : ℤ) - (p.fst.snd : ℤ)) *
            qBinom q (p.snd.fst : ℤ) p.snd.snd *
            qBinom q ((p.fst.fst + p.snd.fst - p.snd.snd : ℕ) : ℤ) p.snd.fst) •
            (dotTruncE i (p.fst.fst + p.snd.fst - p.snd.snd) k ≫
              dotTruncF i (p.fst.snd - p.snd.snd)
                (k + (p.fst.fst + p.snd.fst - p.snd.snd) • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                have ha : ((p.fst.fst + p.snd.fst - p.snd.snd : ℕ) : ℤ) =
                    (p.fst.fst : ℤ) + (p.snd.fst : ℤ) - (p.snd.snd : ℤ) :=
                  Nat.cast_sub (by omega)
                have hb : ((p.fst.snd - p.snd.snd : ℕ) : ℤ) =
                    (p.fst.snd : ℤ) - (p.snd.snd : ℤ) :=
                  Nat.cast_sub h.right.right.left
                linarith [h.left]))))
        else 0 := by
    rw [Finset.sum_filter]; simp only [S, Finset.sum_product]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun c _ ↦ sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> rfl
  have hfoldR :
      (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
        if h : -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
          ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
            qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
            (dotTruncE (q := q) (n := n) i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.left)))
        else 0) =
      ∑ p ∈ S.filter (fun p ↦ -(p.fst.fst : ℤ) + (p.fst.snd : ℤ) = weightPairing k i ∧
          p.snd.snd ≤ p.snd.fst ∧ p.snd.fst ≤ p.fst.fst ∧ p.fst.snd + p.snd.snd ≤ n),
        if h : -(p.fst.fst : ℤ) + (p.fst.snd : ℤ) = weightPairing k i ∧
            p.snd.snd ≤ p.snd.fst ∧ p.snd.fst ≤ p.fst.fst ∧ p.fst.snd + p.snd.snd ≤ n then
          ((-1 : K) ^ (p.fst.snd + p.snd.snd) *
            q ^ (((p.fst.fst - p.snd.fst + p.snd.snd : ℕ) : ℤ) * (p.snd.fst : ℤ) -
              ((p.fst.snd + p.snd.snd : ℕ) : ℤ)) *
            qBinom q (p.snd.fst : ℤ) p.snd.snd * qBinom q (p.fst.fst : ℤ) p.snd.fst) •
            (dotTruncE i p.fst.fst k ≫ dotTruncF i p.fst.snd (k + p.fst.fst • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.left)))
        else 0 := by
    rw [Finset.sum_filter]; simp only [S, Finset.sum_product]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦
      sum_congr rfl fun c _ ↦ sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> rfl
  rw [hfoldL, hfoldR]
  refine Finset.sum_bij
    (fun p _ ↦ ((p.fst.fst + p.snd.fst - p.snd.snd, p.fst.snd - p.snd.snd),
      (p.snd.fst, p.snd.snd)))
    ?_ ?_ ?_ ?_
  · intro ⟨⟨a, b⟩, ⟨c, t⟩⟩ hp
    simp only [S, mem_filter, mem_product, mem_range] at hp ⊢
    rcases hp with ⟨⟨⟨ha, hb⟩, ⟨hc, ht⟩⟩, hpair, hta, htb, htc, hAn⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨hc, ht⟩⟩, ?_, htc, by omega, by omega⟩
    have h1 : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) := Nat.cast_sub (by omega)
    have h2 : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub htb
    linarith
  · intro ⟨⟨a₁, b₁⟩, ⟨c₁, t₁⟩⟩ hp₁ ⟨⟨a₂, b₂⟩, ⟨c₂, t₂⟩⟩ hp₂ heq
    simp only [S, mem_filter, mem_product, mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨hA, hB⟩, ⟨hc, ht⟩⟩
    subst hc; subst ht
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    subst ha; subst hb; rfl
  · intro ⟨⟨A, B⟩, ⟨c, t⟩⟩ hp
    simp only [S, mem_filter, mem_product, mem_range] at hp
    rcases hp with ⟨⟨⟨hA, hB⟩, ⟨hc, ht⟩⟩, hpair, htc, hcA, hBt⟩
    refine ⟨((A - c + t, B + t), (c, t)), ?_, ?_⟩
    · simp only [S, mem_filter, mem_product, mem_range]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hc, ht⟩⟩, ?_, by omega, by omega, htc, by omega⟩
      have h1 : ((A - c + t : ℕ) : ℤ) = (A : ℤ) - (c : ℤ) + (t : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub hcA]
      have h2 : ((B + t : ℕ) : ℤ) = (B : ℤ) + (t : ℤ) := Nat.cast_add B t
      linarith
    · ext <;> dsimp <;> omega
  · intro ⟨⟨a, b⟩, ⟨c, t⟩⟩ hp
    simp only [S, mem_filter, mem_product, mem_range] at hp
    rcases hp with ⟨⟨⟨ha, hb⟩, ⟨hc, ht⟩⟩, hpair, hta, htb, htc, hAn⟩
    have h1 : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧
        t ≤ a ∧ t ≤ b ∧ t ≤ c ∧ a + c - t ≤ n := ⟨hpair, hta, htb, htc, hAn⟩
    have h2 : -((a + c - t : ℕ) : ℤ) + ((b - t : ℕ) : ℤ) = weightPairing k i ∧
        t ≤ c ∧ c ≤ a + c - t ∧ b - t + t ≤ n := by
      refine ⟨?_, htc, by omega, by omega⟩
      have ha' : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) := Nat.cast_sub (by omega)
      have hb' : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub htb
      linarith
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    congr 1
    rw [show a + c - t - c + t = a by omega, Nat.sub_add_cancel htb]

private theorem lusztigT''_inner_coeff_sum (hq : IsGenericQuantumParameter q) (A B : ℕ) :
    ∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1),
      (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
        qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
    (-q) ^ (-(B : ℤ)) := by
  have h0 : q ≠ 0 := hq.ne_zero
  have hinner : ∀ c ∈ range (A + 1),
      ∑ t ∈ range (c + 1),
        (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
      if c = 0 then (-q) ^ (-(B : ℤ)) else 0 := by
    intro c hc
    simp only [mem_range] at hc
    have hfac :
        ∑ t ∈ range (c + 1),
          (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
            qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
        ((-1 : K) ^ B * q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) * qBinom q (A : ℤ) c) *
          ∑ t ∈ range (c + 1),
            (-1 : K) ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      have hpow1 : (-1 : K) ^ (B + t) = (-1 : K) ^ B * (-1 : K) ^ t := pow_add _ B t
      have hpowq : q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) =
          q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) *
            q ^ (((c : ℤ) - 1) * (t : ℤ)) := by
        rw [← zpow_add₀ h0]; congr 1; push_cast; ring
      rw [hpow1, hpowq]; ring
    rw [hfac, qBinom_alt_sum hq c]
    split_ifs with hc0
    · subst hc0
      simp only [Nat.cast_zero, mul_zero, zero_sub, qBinom_zero_right, mul_one]
      have hnegB : (-1 : K) ^ (-(B : ℤ)) = (-1 : K) ^ B := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
      rw [neg_eq_neg_one_mul q, mul_zpow, hnegB]
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- **Lemma 6.1.1 (`le:singlesum`, `F E` form)**: in $\dot{U}^n(\mathfrak{gl}_m)$,
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{-A + B = k_i - k_{i+1}} (-q)^{-B}
F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_eq_single_sum_FE (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k = lusztigT''SingleFE n i k := by
  by_cases hk : IsNBounded n k
  · rw [lusztigT''_lhs_to_quad hq i k, lusztigT''_quad_bij i k, ← lusztigT''_rhs_to_quad i k]
    unfold lusztigT''SingleFE
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    split_ifs with hAB
    · rw [lusztigT''_inner_coeff_sum hq A B]
    · rfl
  · exact (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).trans
      (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).symm

/-- **Lemma 6.1.1 (`le:singlesum`, `E F` form)**:
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{-A + B = k_i - k_{i+1}} (-q)^{-B}
E_i^{(A)} F_i^{(B)} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_eq_single_sum (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k = lusztigT''SingleEF n i k := by
  rw [lusztigT''_eq_single_sum_FE hq i k, lusztigT''SingleEF_eq_FE hq n i k]

/-- The rescaled braiding generator $T_i \mathbf{1}_{\underline{k}} =
(-1)^{k_i + k_i k_{i+1}} q^{k_i} v^{-k_i k_{i+1}} T''_{i,-1} \mathbf{1}_{\underline{k}}$
(§6.1 of `arXiv:1210.6437v4`, with $v = q^{1/n}$). -/
def braidGenT {u : Kˣ} (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := (u : K)) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ((-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
    (u : K) ^ (k ⟨i.val, by omega⟩) *
    (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩))) •
    lusztigT'' (q := (u : K)) (n := n) i k

theorem braidGenT_def {u : Kˣ} (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    braidGenT (u := u) v (n := n) i k =
      ((-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
        (u : K) ^ (k ⟨i.val, by omega⟩) *
        (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩))) •
        lusztigT'' (q := (u : K)) (n := n) i k := by rfl

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_i = 0$:
$T_i \mathbf{1}_{\underline{k}} = E_i^{(k_{i+1})} \mathbf{1}_{\underline{k}}$. -/
theorem braidGenT_zero_left {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk0 : k ⟨i.val, by omega⟩ = 0) :
    braidGenT (u := u) v (n := n) i k =
      dotTruncE i (k ⟨i.val + 1, by omega⟩).toNat k ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          have hl_nn : 0 ≤ k ⟨i.val + 1, by omega⟩ := (hk ⟨i.val + 1, by omega⟩).left
          have hpair : -((k ⟨i.val + 1, by omega⟩).toNat : ℤ) + (0 : ℕ) = weightPairing k i := by
            simp [weightPairing, hk0, Int.toNat_of_nonneg hl_nn]
          simpa only [zero_smul, sub_zero] using swapWeight_eq_add_sub i k hpair)) := by
  have hl_nn : 0 ≤ k ⟨i.val + 1, by omega⟩ := (hk ⟨i.val + 1, by omega⟩).left
  have hl_le : (k ⟨i.val + 1, by omega⟩).toNat ≤ n := by
    have h := (hk ⟨i.val + 1, by omega⟩).right; omega
  unfold braidGenT
  simp only [hk0, zero_mul, add_zero, neg_zero, zpow_zero, mul_one, one_smul]
  rw [lusztigT''_eq_single_sum hq]
  unfold lusztigT''SingleEF
  rw [Finset.sum_eq_single (k ⟨i.val + 1, by omega⟩).toNat]
  · rw [Finset.sum_eq_single 0]
    · have hpair : -((k ⟨i.val + 1, by omega⟩).toNat : ℤ) + ((0 : ℕ) : ℤ) = weightPairing k i := by
        simp [weightPairing, hk0, Int.toNat_of_nonneg hl_nn]
      rw [dite_eq_left_of_eq_true (eq_true hpair)]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul]
      have h1 : k - 0 • simpleRoot i = k := by simp
      have h2 : k + (k ⟨i.val + 1, by omega⟩).toNat • simpleRoot i = swapWeight i k := by
        rw [← swapWeight_eq_sub_add i k hpair, h1]
      calc dotTruncF (q := (u : K)) (n := n) i 0 k ≫
            dotTruncE i (k ⟨i.val + 1, by omega⟩).toNat (k - 0 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k hpair))
          = (dotTruncF i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h1)) ≫
              dotTruncE i (k ⟨i.val + 1, by omega⟩).toNat k ≫
              eqToHom (congrArg (dotTruncObj m n) h2) := by
            rw [Category.assoc, ← Category.assoc (eqToHom (congrArg _ h1)),
              eqToHom_comp_dotTruncE i _ h1, Category.assoc, eqToHom_trans]
        _ = _ := by rw [dotTruncF_zero, Category.id_comp]
    · intro b _ hb0
      split_ifs with h
      · have hnot : ¬ IsNBounded n (k - b • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.val, by omega⟩).left
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i b k),
          Limits.zero_comp, smul_zero]
      · rfl
    · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · cases b with
      | zero =>
        simp only [weightPairing, hk0, Nat.cast_zero, add_zero, zero_sub, neg_inj] at h
        exact False.elim (ha (by omega))
      | succ b' =>
        have hnot : ¬ IsNBounded n (k - (b' + 1) • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.val, by omega⟩).left
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i (b' + 1) k),
          Limits.zero_comp, smul_zero]
    · rfl
  · intro hmem; exact False.elim (hmem (mem_range.mpr (by omega)))

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_{i+1} = 0$:
$T_i \mathbf{1}_{\underline{k}} = F_i^{(k_i)} \mathbf{1}_{\underline{k}}$. -/
theorem braidGenT_zero_right {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk1 : k ⟨i.val + 1, by omega⟩ = 0) :
    braidGenT (u := u) v (n := n) i k =
      dotTruncF i (k ⟨i.val, by omega⟩).toNat k ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          have ha_nn : 0 ≤ k ⟨i.val, by omega⟩ := (hk ⟨i.val, by omega⟩).left
          have hpair : -(0 : ℕ) + ((k ⟨i.val, by omega⟩).toNat : ℤ) = weightPairing k i := by
            simp [weightPairing, hk1, Int.toNat_of_nonneg ha_nn]
          simpa only [zero_smul, add_zero] using swapWeight_eq_sub_add i k hpair)) := by
  have ha_nn : 0 ≤ k ⟨i.val, by omega⟩ := (hk ⟨i.val, by omega⟩).left
  have ha_le : (k ⟨i.val, by omega⟩).toNat ≤ n := by
    have h := (hk ⟨i.val, by omega⟩).right; omega
  have hu : (u : K) ≠ 0 := u.ne_zero
  unfold braidGenT
  simp only [hk1, mul_zero, add_zero, neg_zero, zpow_zero, mul_one]
  rw [lusztigT''_eq_single_sum_FE hq]
  unfold lusztigT''SingleFE
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (k ⟨i.val, by omega⟩).toNat]
    · have hpair : -((0 : ℕ) : ℤ) + ((k ⟨i.val, by omega⟩).toNat : ℤ) = weightPairing k i := by
        simp [weightPairing, hk1, Int.toNat_of_nonneg ha_nn]
      rw [dite_eq_left_of_eq_true (eq_true hpair), smul_smul]
      have hsc : (-1 : K) ^ k ⟨i.val, by omega⟩ * (u : K) ^ k ⟨i.val, by omega⟩ *
          (-(u : K)) ^ (-((k ⟨i.val, by omega⟩).toNat : ℤ)) = 1 := by
        rw [Int.toNat_of_nonneg ha_nn]
        have hmul : (-1 : K) ^ k ⟨i.val, by omega⟩ * (u : K) ^ k ⟨i.val, by omega⟩ =
            (-(u : K)) ^ k ⟨i.val, by omega⟩ := by
          rw [neg_eq_neg_one_mul (u : K), mul_zpow]
        rw [hmul, ← zpow_add₀ (neg_ne_zero.mpr hu), add_neg_cancel, zpow_zero]
      rw [hsc, one_smul]
      have h1 : k + 0 • simpleRoot i = k := by simp
      have h2 : k - (k ⟨i.val, by omega⟩).toNat • simpleRoot i = swapWeight i k := by
        rw [← swapWeight_eq_add_sub i k hpair, h1]
      calc dotTruncE (q := (u : K)) (n := n) i 0 k ≫
            dotTruncF i (k ⟨i.val, by omega⟩).toNat (k + 0 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k hpair))
          = (dotTruncE i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h1)) ≫
              dotTruncF i (k ⟨i.val, by omega⟩).toNat k ≫
              eqToHom (congrArg (dotTruncObj m n) h2) := by
            rw [Category.assoc, ← Category.assoc (eqToHom (congrArg _ h1)),
              eqToHom_comp_dotTruncF i _ h1, Category.assoc, eqToHom_trans]
        _ = _ := by rw [dotTruncE_zero, Category.id_comp]
    · intro b _ hb
      split_ifs with h
      · simp only [weightPairing, hk1, Nat.cast_zero, neg_zero, zero_add, sub_zero] at h
        exact False.elim (hb (by omega))
      · rfl
    · intro hmem; exact False.elim (hmem (mem_range.mpr (by omega)))
  · intro a _ ha0
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · have hnot : ¬ IsNBounded n (k + a • simpleRoot i) := by
        intro hbd
        have h1 := (hbd ⟨i.val + 1, by omega⟩).left
        simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
          Nat.succ_ne_self i.val, ↓reduceIte, hk1] at h1
        omega
      rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncE i a k),
        Limits.zero_comp, smul_zero]
    · rfl
  · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_i = k_{i+1} = 1$:
$T_i \mathbf{1}_{\underline{k}} = u v^{-1} (\mathbf{1}_{\underline{k}} - u^{-1} E_i F_i
\mathbf{1}_{\underline{k}})$. -/
theorem braidGenT_one_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk0 : k ⟨i.val, by omega⟩ = 1) (hk1 : k ⟨i.val + 1, by omega⟩ = 1) :
    braidGenT (u := u) v (n := n) i k =
      ((u : K) * (v : K)⁻¹) •
        (eqToHom (congrArg (dotTruncObj m n) (by
            ext j; simp only [swapWeight]
            by_cases h0 : (j : ℕ) = i.val
            · rw [show j = ⟨i.val, by omega⟩ from Fin.ext h0]; simp [hk0, hk1]
            · by_cases h1 : (j : ℕ) = i.val + 1
              · rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext h1]
                simp [hk0, hk1]
              · simp only [h0, h1, ↓reduceIte])) -
          (u : K)⁻¹ • (dotTruncF i 1 k ≫ dotTruncE i 1 (k - 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              have hpair : -((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = weightPairing k i := by
                simp [weightPairing, hk0, hk1]
              exact swapWeight_eq_sub_add i k hpair)))) := by
  have hn1 : 1 ≤ n := by have h := (hk ⟨i.val, by omega⟩).right; omega
  have hpair0 : weightPairing k i = 0 := by simp [weightPairing, hk0, hk1]
  unfold braidGenT
  have hsc : (-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
      (u : K) ^ k ⟨i.val, by omega⟩ *
      (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩)) = (u : K) * (v : K)⁻¹ := by
    simp only [hk0, hk1, mul_one, zpow_one, zpow_neg_one]
    have h2 : (-1 : K) ^ ((1 : ℤ) + 1) = 1 := by norm_num
    rw [h2, one_mul]
  rw [hsc]
  congr 1
  rw [lusztigT''_eq_single_sum hq]
  unfold lusztigT''SingleEF
  have hinner : ∀ a ∈ range (n + 1),
      (∑ b ∈ range (n + 1),
        if h : -(a : ℤ) + (b : ℤ) = weightPairing k i then
          ((-(u : K)) ^ (-(b : ℤ))) •
            (dotTruncF (q := (u : K)) (n := n) i b k ≫
              dotTruncE i a (k - b • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)))
        else 0) =
      if ha : a ≤ 1 then
        ((-(u : K)) ^ (-(a : ℤ))) •
          (dotTruncF i a k ≫ dotTruncE i a (k - a • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k (by rw [hpair0]; ring))))
      else 0 := by
    intro a ha
    simp only [mem_range] at ha
    rw [Finset.sum_eq_single a]
    · have hpair_a : -(a : ℤ) + (a : ℤ) = weightPairing k i := by rw [hpair0]; ring
      simp only [hpair_a, ↓reduceDIte]
      split_ifs with ha1
      · rfl
      · have hnot : ¬ IsNBounded n (k - a • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.val, by omega⟩).left
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i a k),
          Limits.zero_comp, smul_zero]
    · intro b _ hba
      split_ifs with h
      · rw [hpair0] at h; exact False.elim (hba (by omega))
      · rfl
    · intro hmem; exact False.elim (hmem (mem_range.mpr ha))
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ n + 1 by omega))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_le, le_refl, ↓reduceDIte, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
      Nat.cast_one, zpow_neg_one, inv_neg, neg_smul, ← sub_eq_add_neg]
    congr 1
    have hF0 : k - 0 • simpleRoot i = k := by simp
    have hE0 : k + 0 • simpleRoot i = k := by simp
    have hswap0 : k = swapWeight i k := by
      ext j; simp only [swapWeight]
      by_cases h0 : (j : ℕ) = i.val
      · rw [show j = ⟨i.val, by omega⟩ from Fin.ext h0]; simp [hk0, hk1]
      · by_cases h1 : (j : ℕ) = i.val + 1
        · rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext h1]; simp [hk0, hk1]
        · simp only [h0, h1, ↓reduceIte]
    have h00 : k - 0 • simpleRoot i + 0 • simpleRoot i = swapWeight i k := by
      simpa only [hF0, hE0] using hswap0
    calc dotTruncF (q := (u : K)) (n := n) i 0 k ≫ dotTruncE i 0 (k - 0 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) h00)
        = (dotTruncF i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) hF0)) ≫
            (dotTruncE i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) hE0)) ≫
            eqToHom (congrArg (dotTruncObj m n) hswap0) := by
          simp only [Category.assoc]
          rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hF0)),
            eqToHom_comp_dotTruncE i 0 hF0]
          simp only [Category.assoc, eqToHom_trans]
      _ = _ := by rw [dotTruncF_zero, dotTruncE_zero, Category.id_comp, Category.id_comp]
  · intro a _ ha
    simp only [mem_range, not_lt] at ha
    simp [show ¬ (a ≤ 1) by omega]

end LusztigT

end Papers.arxiv_1210_6437

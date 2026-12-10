/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweLadder
public import Papers.arxiv_1210_6437.SpiderSerreSym

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor-Product Ladder Operators and Relations in $\mathcal{S}p(\mathrm{SL}_n)$

Defines `spiderUpTensor K q n k` and the multi-strand ladder operators
`spiderTensorLadderF` and `spiderTensorLadderE` on upward-oriented objects in `Spider K q n`,
and verifies the diagrammatic ladder relations (5.1)–(5.4) (zero-rung, divided-power
composition, distant-rung isotopy, adjacent and distant $E/F$ commutation, and the in-bounds and
out-of-bounds square-switch relations).

The divided-power Serre relations (5.5) on `spiderUpTensor` are proved in `SpiderLaddersSerre.lean`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Signed Quantum Binomial Cancellation and Out-of-Bounds Square Switch -/

section QBinomCancel

variable {K : Type u} [Field K] {q : K}

private theorem qBinom_neg_mul_sum_step (hq : IsGenericQuantumParameter q) (m w : ℕ) :
    ∑ t ∈ Finset.range (w + 1), qBinom q (-(m + 1 : ℕ) : ℤ) t * qBinom q (m + 1 : ℕ) (w - t) =
      q ^ (w : ℤ) * ∑ t ∈ Finset.range (w + 1),
        qBinom q (-(m : ℕ) : ℤ) t * qBinom q (m : ℕ) (w - t) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hL : ∑ t ∈ Finset.range (w + 1),
      qBinom q (-(m + 1 : ℕ) : ℤ) t * qBinom q (m + 1 : ℕ) (w - t) =
      (∑ t ∈ Finset.range (w + 1),
        qBinom q (-(m + 1 : ℕ) : ℤ) t * (q ^ ((w - t : ℕ) : ℤ) * qBinom q (m : ℕ) (w - t))) +
      (∑ t ∈ Finset.range w,
        qBinom q (-(m + 1 : ℕ) : ℤ) t *
          (q ^ (-((m : ℤ) - ((w - 1 - t : ℕ) : ℤ))) * qBinom q (m : ℕ) (w - 1 - t))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, qBinom_zero_right,
      qBinom_zero_right, Nat.cast_zero, zpow_zero, one_mul, add_assoc]
    have hcomm : ∀ a b c : K, a + (b + c) = (a + c) + b := fun _ _ _ ↦ by ring
    rw [hcomm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t < w := Finset.mem_range.mp ht
    have hsub : w - t = (w - 1 - t) + 1 := by omega
    rw [hsub, Nat.cast_succ, qBinom_add_one_succ hq (m : ℤ) (w - 1 - t), Nat.cast_succ]
    ring
  rw [hL, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, qBinom_zero_right, one_mul]
  have hsh : ∑ t ∈ Finset.range w,
      qBinom q (-(m + 1 : ℕ) : ℤ) t *
        (q ^ (-((m : ℤ) - ((w - 1 - t : ℕ) : ℤ))) * qBinom q (m : ℕ) (w - 1 - t)) =
      ∑ t ∈ Finset.range w,
        qBinom q (-(m + 1 : ℕ) : ℤ) t *
          (q ^ (-((m : ℤ) - ((w - (t + 1) : ℕ) : ℤ))) * qBinom q (m : ℕ) (w - (t + 1))) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have heq : w - 1 - t = w - (t + 1) := by omega
    rw [heq]
  rw [hsh]
  have hregroup : ∀ a b c : K, (a + b) + c = (a + c) + b := fun _ _ _ ↦ by ring
  rw [hregroup, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < w := Finset.mem_range.mp ht
  have hrec : qBinom q (-(m : ℕ) : ℤ) (t + 1) =
      q ^ (-(t + 1 : ℤ)) * qBinom q (-(m + 1 : ℕ) : ℤ) (t + 1) +
      q ^ ((-(m + 1 : ℕ) : ℤ) - t) * qBinom q (-(m + 1 : ℕ) : ℤ) t := by
    have h1 := qBinom_add_one_succ' hq (-(m + 1 : ℕ) : ℤ) t
    have hm : (-(m + 1 : ℕ) : ℤ) + 1 = -(m : ℕ) := by push_cast; ring
    rwa [hm] at h1
  rw [hrec]
  have hexp1 : q ^ (w : ℤ) * q ^ (-(t + 1 : ℤ)) = q ^ ((w - (t + 1) : ℕ) : ℤ) := by
    rw [← zpow_add₀ hq0]; congr 1; omega
  have hexp2 : q ^ (w : ℤ) * q ^ ((-(m + 1 : ℕ) : ℤ) - t) =
      q ^ (-((m : ℤ) - ((w - (t + 1) : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hq0]; congr 1; push_cast; omega
  calc
    qBinom q (-(m + 1 : ℕ) : ℤ) (t + 1) *
        (q ^ ((w - (t + 1) : ℕ) : ℤ) * qBinom q (m : ℕ) (w - (t + 1))) +
      qBinom q (-(m + 1 : ℕ) : ℤ) t *
        (q ^ (-((m : ℤ) - ((w - (t + 1) : ℕ) : ℤ))) * qBinom q (m : ℕ) (w - (t + 1)))
      = (q ^ (w : ℤ) * q ^ (-(t + 1 : ℤ)) * qBinom q (-(m + 1 : ℕ) : ℤ) (t + 1) +
          q ^ (w : ℤ) * q ^ ((-(m + 1 : ℕ) : ℤ) - t) * qBinom q (-(m + 1 : ℕ) : ℤ) t) *
          qBinom q (m : ℕ) (w - (t + 1)) := by
        rw [hexp1, hexp2]; ring
    _ = q ^ (w : ℤ) *
          ((q ^ (-(t + 1 : ℤ)) * qBinom q (-(m + 1 : ℕ) : ℤ) (t + 1) +
            q ^ ((-(m + 1 : ℕ) : ℤ) - t) * qBinom q (-(m + 1 : ℕ) : ℤ) t) *
            qBinom q (m : ℕ) (w - (t + 1))) := by ring

/-- Signed quantum Chu-Vandermonde cancellation:
$\sum_{t=0}^w \begin{bmatrix} -m \\ t \end{bmatrix}_q \begin{bmatrix} m \\ w - t \end{bmatrix}_q
= 0$ for all $m \in \mathbb{N}$ and $w \ge 1$. -/
theorem qBinom_neg_mul_sum_eq_zero (hq : IsGenericQuantumParameter q) (m : ℕ) {w : ℕ}
    (hw : 1 ≤ w) :
    ∑ t ∈ Finset.range (w + 1), qBinom q (-(m : ℕ) : ℤ) t * qBinom q (m : ℕ) (w - t) = 0 := by
  induction m with
  | zero =>
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.cast_zero, neg_zero, qBinom_zero_right, one_mul, Nat.sub_zero]
      rw [h0]; exact qBinom_eq_zero_of_nat_lt hq (by omega)
    · simp only [Nat.cast_zero, neg_zero]
      rw [h0, qBinom_eq_zero_of_nat_lt hq (by omega), zero_mul]
  | succ m ih =>
    rw [qBinom_neg_mul_sum_step hq m w, ih, mul_zero]

/-- Out-of-bounds square switch in `Spider K q n`: when `k, l, k - s + r, l + s - r ∈ [0, n]`
but `¬ (s ≤ k ∧ l + s ≤ n)`, the RHS sum of Eq. (2.10) vanishes in `Spider K q n`. -/
theorem Spider.square_switch_FE_of_out (hq : IsGenericQuantumParameter q) {n : ℕ}
    (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hkr0 : (0 : ℤ) ≤ (k : ℤ) - s + r) (_hkrn : (k : ℤ) - s + r ≤ n)
    (hls0 : (0 : ℤ) ≤ (l : ℤ) + s - r) (hlsn : (l : ℤ) + s - r ≤ n)
    (hout : ¬ (s ≤ k ∧ l + s ≤ n)) :
    (∑ t ∈ Finset.range (min r s + 1),
      if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
        qBinom q ((k : ℤ) - l + r - s) t •
          (Spider.ladderF K q n k l (r - t) ≫
            Spider.ladderE K q n (k + (r - t)) (l - (r - t)) (s - t) ≫
            ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
              (by omega : k + (r - t) - (s - t) = ((k : ℤ) - s + r).toNat))).hom ⊗ₘ
              (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                (by omega : l - (r - t) + (s - t) = ((l : ℤ) + s - r).toNat))).hom))
      else 0 :
      Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up ⟶
        Spider.strandObj K q n ((k : ℤ) - s + r).toNat .up ⊗
          Spider.strandObj K q n ((l : ℤ) + s - r).toNat .up) = 0 := by
  set M : ℤ := (k : ℤ) - l + r - s
  by_cases hM : 0 ≤ M
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with ht
    · have hgt : M.toNat < t := by
        have h1 : k < s ∨ n < l + s := by omega
        rcases h1 with hks | hnls <;> omega
      have hqb : qBinom q M t = 0 := by
        have hMeq : M = (M.toNat : ℤ) := (Int.toNat_of_nonneg hM).symm
        rw [hMeq]; exact qBinom_eq_zero_of_nat_lt hq hgt
      rw [hqb, zero_smul]
    · rfl
  · push Not at hM
    set m : ℕ := (-M).toNat
    have hm_eq : (m : ℤ) = -M := Int.toNat_of_nonneg (by omega)
    have hM_eq : M = -(m : ℤ) := by omega
    have hEF : ∀ t ∈ Finset.range (min r s + 1),
        (if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
          qBinom q M t •
            (Spider.ladderF K q n k l (r - t) ≫
              Spider.ladderE K q n (k + (r - t)) (l - (r - t)) (s - t) ≫
              ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                (by omega : k + (r - t) - (s - t) = ((k : ℤ) - s + r).toNat))).hom ⊗ₘ
                (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                  (by omega : l - (r - t) + (s - t) = ((l : ℤ) + s - r).toNat))).hom))
        else 0) =
        ∑ u ∈ Finset.range (min r s + 1 - t),
          if hw : t + u ≤ min r s ∧ s - (t + u) ≤ k ∧ l + (s - (t + u)) ≤ n then
            (qBinom q (-(m : ℤ)) t * qBinom q (m : ℤ) u) •
              (Spider.ladderE K q n k l (s - (t + u)) ≫
                Spider.ladderF K q n (k - (s - (t + u))) (l + (s - (t + u))) (r - (t + u)) ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                  (by omega : k - (s - (t + u)) + (r - (t + u)) =
                    ((k : ℤ) - s + r).toNat))).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                    (by omega : l + (s - (t + u)) - (r - (t + u)) =
                      ((l : ℤ) + s - r).toNat))).hom))
          else 0 := by
      intro t ht_mem
      have ht_le : t ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
      by_cases ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n
      · rw [dite_eq_left_of_eq_true (eq_true ht)]
        have hsw := Spider.square_switch_EF (K := K) (q := q) (n := n)
          k l (r - t) (s - t) hk hl ht.right.left ht.right.right (by omega) (by omega)
        have hmin : min (r - t) (s - t) + 1 = min r s + 1 - t := by omega
        rw [← Category.assoc, hsw, Preadditive.sum_comp, Finset.smul_sum, hmin]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_le : u ≤ min r s - t := by
          have := Finset.mem_range.mp hu; omega
        have hcond : (u ≤ min (r - t) (s - t) ∧ s - t - u ≤ k ∧ l + (s - t - u) ≤ n) ↔
            (t + u ≤ min r s ∧ s - (t + u) ≤ k ∧ l + (s - (t + u)) ≤ n) := by omega
        by_cases hw : t + u ≤ min r s ∧ s - (t + u) ≤ k ∧ l + (s - (t + u)) ≤ n
        · rw [dite_eq_left_of_eq_true (eq_true (hcond.mpr hw)),
            dite_eq_left_of_eq_true (eq_true hw), Linear.smul_comp, smul_smul]
          have harg : (l : ℤ) - k + ((s - t : ℕ) : ℤ) - ((r - t : ℕ) : ℤ) = (m : ℤ) := by omega
          rw [hM_eq, harg]; congr 1
          have h1 : ∀ (a b : ℕ) (ha : a = s - (t + u)) (hb : b = r - (t + u))
              (q1 : k - a + b = k + (r - t) - (s - t))
              (q2 : l + a - b = l - (r - t) + (s - t))
              (q3 : k + (r - t) - (s - t) = ((k : ℤ) - s + r).toNat)
              (q4 : l - (r - t) + (s - t) = ((l : ℤ) + s - r).toNat)
              (q5 : k - (s - (t + u)) + (r - (t + u)) = ((k : ℤ) - s + r).toNat)
              (q6 : l + (s - (t + u)) - (r - (t + u)) = ((l : ℤ) + s - r).toNat),
              Spider.ladderE K q n k l a ≫ Spider.ladderF K q n (k - a) (l + a) b ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q1)).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q2)).hom) ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q3)).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q4)).hom) =
              Spider.ladderE K q n k l (s - (t + u)) ≫
                Spider.ladderF K q n (k - (s - (t + u))) (l + (s - (t + u))) (r - (t + u)) ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q5)).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) q6)).hom) := by
            intro a b ha hb q1 q2 q3 q4 q5 q6; subst ha hb
            simp only [tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans]
          simpa only [Category.assoc] using
            h1 (s - t - u) (r - t - u) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hw (hcond.mp h))),
            dite_eq_right_of_eq_false (eq_false hw), Limits.zero_comp, smul_zero]
      · rw [dite_eq_right_of_eq_false (eq_false ht)]
        symm
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        split_ifs with hw
        · have hmu : m < u := by
            have h1 : l < r - t ∨ n < k + (r - t) := by omega
            rcases h1 with h1 | h1 <;> omega
          rw [qBinom_eq_zero_of_nat_lt hq hmu, mul_zero, zero_smul]
        · rfl
    rw [Finset.sum_congr rfl hEF]
    let g : ℕ → (Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up ⟶
        Spider.strandObj K q n ((k : ℤ) - s + r).toNat .up ⊗
          Spider.strandObj K q n ((l : ℤ) + s - r).toNat .up) := fun w ↦
      if hw : w ≤ min r s ∧ s - w ≤ k ∧ l + (s - w) ≤ n then
        Spider.ladderE K q n k l (s - w) ≫
          Spider.ladderF K q n (k - (s - w)) (l + (s - w)) (r - w) ≫
          ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
            (by omega : k - (s - w) + (r - w) = ((k : ℤ) - s + r).toNat))).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
              (by omega : l + (s - w) - (r - w) = ((l : ℤ) + s - r).toNat))).hom)
      else 0
    have hrew : ∀ t ∈ Finset.range (min r s + 1),
        (∑ u ∈ Finset.range (min r s + 1 - t),
          if hw : t + u ≤ min r s ∧ s - (t + u) ≤ k ∧ l + (s - (t + u)) ≤ n then
            (qBinom q (-(m : ℤ)) t * qBinom q (m : ℤ) u) •
              (Spider.ladderE K q n k l (s - (t + u)) ≫
                Spider.ladderF K q n (k - (s - (t + u))) (l + (s - (t + u))) (r - (t + u)) ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                  (by omega : k - (s - (t + u)) + (r - (t + u)) =
                    ((k : ℤ) - s + r).toNat))).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                    (by omega : l + (s - (t + u)) - (r - (t + u)) =
                      ((l : ℤ) + s - r).toNat))).hom))
          else 0) =
        ∑ w ∈ Finset.range (min r s + 1),
          if t ≤ w then (qBinom q (-(m : ℤ)) t * qBinom q (m : ℤ) (w - t)) • g w else 0 := by
      intro t ht_mem
      have ht_le : t ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ ↦ t + u) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_range.mp hu; omega
      · intro u₁ _ u₂ _ h; omega
      · intro w hw; rw [Finset.mem_filter, Finset.mem_range] at hw
        exact ⟨w - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro u _
        simp only [Nat.add_sub_cancel_left, g]
        split_ifs with hw
        · rfl
        · rw [smul_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w hw_mem ↦ ?_
    have hw_le : w ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw_mem)
    by_cases hw0 : w = 0
    · subst hw0
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs
      · have hg0 : g 0 = 0 := by
          dsimp only [g]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        rw [hg0, smul_zero]
      · rfl
    · have hfilt : (∑ t ∈ Finset.range (min r s + 1),
          if t ≤ w then (qBinom q (-(m : ℤ)) t * qBinom q (m : ℤ) (w - t)) • g w else 0) =
          (∑ t ∈ Finset.range (w + 1),
            qBinom q (-(m : ℤ)) t * qBinom q (m : ℤ) (w - t)) • g w := by
        rw [← Finset.sum_filter, Finset.sum_smul]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, qBinom_neg_mul_sum_eq_zero hq m (by omega), zero_smul]

end QBinomCancel

/-! ### 2. Structurally Recursive Weight Shifts and `spiderUpTensor` -/

section SpiderTensorLadders

variable {K : Type u} [Field K] {q : K}

/-- Definitional `Fin.cons` (`finCons a t 0 = a` and `finCons a t j.succ = t j` by `rfl`). -/
@[expose]
def finCons {m : ℕ} (a : ℕ) (t : Fin m → ℕ) : Fin (m + 1) → ℕ
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => t ⟨j, Nat.lt_of_succ_lt_succ hj⟩

@[simp] theorem finCons_zero {m : ℕ} (a : ℕ) (t : Fin m → ℕ) : finCons a t 0 = a := rfl
@[simp] theorem finCons_succ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (j : Fin m) :
    finCons a t j.succ = t j := rfl
@[simp] theorem finCons_one {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) :
    finCons a (finCons b t) 1 = b := rfl

/-- Structurally recursive raising-shifted tuple `(k_p + r, k_{p+1} - r)`.
Using `finCons` ensures `spiderUpTensor (natWeightAddR k p r)` reduces definitionally at both
`p = 0` and `p = p'.succ`. -/
@[expose]
def natWeightAddR : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → ℕ → (Fin m → ℕ)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | _ + 2, k, p, r =>
    match p with
    | ⟨0, _⟩ => finCons (k 0 + r) (finCons (k 1 - r) (fun j ↦ k j.succ.succ))
    | ⟨i + 1, hi⟩ => finCons (k 0) (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)

/-- Structurally recursive lowering-shifted tuple `(k_p - r, k_{p+1} + r)`. -/
@[expose]
def natWeightSubR : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → ℕ → (Fin m → ℕ)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | _ + 2, k, p, r =>
    match p with
    | ⟨0, _⟩ => finCons (k 0 - r) (finCons (k 1 + r) (fun j ↦ k j.succ.succ))
    | ⟨i + 1, hi⟩ => finCons (k 0) (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)

theorem natWeightAddR_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ) (j : Fin m),
      natWeightAddR k p r j =
        if j = ⟨p.val + 1, by omega⟩ then k ⟨p.val + 1, by omega⟩ - r
        else if j = ⟨p.val, by omega⟩ then k ⟨p.val, by omega⟩ + r
        else k j
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [natWeightAddR]
    · simp [natWeightAddR]
    · simp [natWeightAddR, Fin.ext_iff]
  | m + 2, k, ⟨i + 1, hi⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [natWeightAddR, Fin.ext_iff]
    · -- Unfold `natWeightAddR` on `m + 2` at `j'.succ`
      change natWeightAddR (fun t ↦ k t.succ) ⟨i, by omega⟩ r j' = _
      rw [natWeightAddR_apply]
      have h1 : (j' = ⟨i + 1, by omega⟩) ↔ (j'.succ = ⟨i + 1 + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      have h2 : (j' = ⟨i, by omega⟩) ↔ (j'.succ = ⟨i + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> rfl

theorem natWeightSubR_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ) (j : Fin m),
      natWeightSubR k p r j =
        if j = ⟨p.val + 1, by omega⟩ then k ⟨p.val + 1, by omega⟩ + r
        else if j = ⟨p.val, by omega⟩ then k ⟨p.val, by omega⟩ - r
        else k j
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [natWeightSubR]
    · simp [natWeightSubR]
    · simp [natWeightSubR, Fin.ext_iff]
  | m + 2, k, ⟨i + 1, hi⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [natWeightSubR, Fin.ext_iff]
    · -- Unfold `natWeightSubR` on `m + 2` at `j'.succ`
      change natWeightSubR (fun t ↦ k t.succ) ⟨i, by omega⟩ r j' = _
      rw [natWeightSubR_apply]
      have h1 : (j' = ⟨i + 1, by omega⟩) ↔ (j'.succ = ⟨i + 1 + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      have h2 : (j' = ⟨i, by omega⟩) ↔ (j'.succ = ⟨i + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> rfl

theorem natWeightAddR_one {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightAddR k p 1 = natWeightAdd k p := by
  ext j; rw [natWeightAddR_apply, natWeightAdd_apply]

theorem natWeightSubR_one {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightSubR k p 1 = natWeightSub k p := by
  ext j; rw [natWeightSubR_apply, natWeightSub_apply]

theorem natWeightAddR_zero {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightAddR k p 0 = k := by
  ext j; rw [natWeightAddR_apply]; split_ifs with h1 h2 <;> simp_all

theorem natWeightSubR_zero {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightSubR k p 0 = k := by
  ext j; rw [natWeightSubR_apply]; split_ifs with h1 h2 <;> simp_all

theorem toNat_add_nsmul_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)} {r : ℕ}
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot p)) :
    (fun j : Fin m ↦ ((k + r • simpleRoot p) j).toNat) =
      natWeightAddR (fun j ↦ (k j).toNat) p r := by
  ext j; rw [natWeightAddR_apply]
  have hkj := hk j; have hlj := hl j
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at hlj ⊢
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : p.val + 1 ≠ p.val := by omega
    rw [h1] at hkj hlj ⊢
    simp only [hne, ↓reduceIte] at hlj ⊢; omega
  · have h1v : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : j = ⟨p.val, by omega⟩
    · rw [h2] at h1 hkj hlj ⊢
      simp only [h1, ↓reduceIte] at hlj ⊢; omega
    · have h2v : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      simp only [h1, h2, h1v, h2v, ↓reduceIte] at hkj hlj ⊢; omega

theorem toNat_sub_nsmul_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)} {r : ℕ}
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot p)) :
    (fun j : Fin m ↦ ((k - r • simpleRoot p) j).toNat) =
      natWeightSubR (fun j ↦ (k j).toNat) p r := by
  ext j; rw [natWeightSubR_apply]
  have hkj := hk j; have hlj := hl j
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at hlj ⊢
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : p.val + 1 ≠ p.val := by omega
    rw [h1] at hkj hlj ⊢
    simp only [hne, ↓reduceIte] at hlj ⊢; omega
  · have h1v : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : j = ⟨p.val, by omega⟩
    · rw [h2] at h1 hkj hlj ⊢
      simp only [h1, ↓reduceIte] at hlj ⊢; omega
    · have h2v : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      simp only [h1, h2, h1v, h2v, ↓reduceIte] at hkj hlj ⊢; omega

/-- Right-nested upward tensor product of strands in `Spider K q n`, matching `fundTensorObj`. -/
@[expose]
def spiderUpTensor (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → Spider K q n
  | 0, _ => 𝟙_ (Spider K q n)
  | _ + 1, k => Spider.strandObj K q n (k 0) .up ⊗ spiderUpTensor K q n (fun j ↦ k j.succ)

/-- Multi-strand raising ladder operator $F_p^{(r)}$ (`id ⊗ ladderF r ⊗ id`) on
`spiderUpTensor K q n k` at adjacent slots `(p, p + 1)`. -/
@[expose]
def spiderTensorLadderF (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      spiderUpTensor K q n k ⟶ spiderUpTensor K q n (natWeightAddR k p r)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r =>
    (α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)
      (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
    (Spider.ladderF K q n (k 0) (k 1) r ▷
      spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
    (α_ (Spider.strandObj K q n (k 0 + r) .up) (Spider.strandObj K q n (k 1 - r) .up)
      (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).hom
  | _ + 2, k, ⟨i + 1, hi⟩, r =>
    Spider.strandObj K q n (k 0) .up ◁
      spiderTensorLadderF K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ r

/-- Multi-strand lowering ladder operator $E_p^{(r)}$ (`id ⊗ ladderE r ⊗ id`) on
`spiderUpTensor K q n k` at adjacent slots `(p, p + 1)`. -/
@[expose]
def spiderTensorLadderE (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      spiderUpTensor K q n k ⟶ spiderUpTensor K q n (natWeightSubR k p r)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r =>
    (α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)
      (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
    (Spider.ladderE K q n (k 0) (k 1) r ▷
      spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
    (α_ (Spider.strandObj K q n (k 0 - r) .up) (Spider.strandObj K q n (k 1 + r) .up)
      (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).hom
  | _ + 2, k, ⟨i + 1, hi⟩, r =>
    Spider.strandObj K q n (k 0) .up ◁
      spiderTensorLadderE K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ r

theorem eqToIso_spiderUpTensor_cons {n m : ℕ} (a : ℕ) {t₁ t₂ : Fin m → ℕ} (h : t₁ = t₂) :
    (eqToIso (congrArg (spiderUpTensor K q n) (congrArg (finCons a) h))).hom =
      Spider.strandObj K q n a .up ◁ (eqToIso (congrArg (spiderUpTensor K q n) h)).hom := by
  subst h; simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id]; rfl

theorem whiskerLeft_eqToIso_cons {n m : ℕ} (a : ℕ) {t₁ t₂ : Fin m → ℕ} (h : t₁ = t₂) :
    Spider.strandObj K q n a .up ◁ (eqToIso (congrArg (spiderUpTensor K q n) h)).hom =
      (eqToIso (show Spider.strandObj K q n a .up ⊗ spiderUpTensor K q n t₁ =
        Spider.strandObj K q n a .up ⊗ spiderUpTensor K q n t₂ by rw [h])).hom := by
  subst h; simp

private theorem eqToIso_tensor2 {n : ℕ} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (T : Spider K q n) :
    (eqToIso (show Spider.strandObj K q n a₁ .up ⊗ (Spider.strandObj K q n b₁ .up ⊗ T) =
      Spider.strandObj K q n a₂ .up ⊗ (Spider.strandObj K q n b₂ .up ⊗ T) by rw [ha, hb])).hom =
      (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom ⊗ₘ 𝟙 T) := by
  subst ha hb; simp

private theorem ladderF_eq_of_eq {n k l r r' : ℕ} (h : r = r') :
    Spider.ladderF K q n k l r = Spider.ladderF K q n k l r' ≫
      ((eqToIso (by rw [h])).hom ⊗ₘ (eqToIso (by rw [h])).hom) := by
  subst h; simp

private theorem ladderE_eq_of_eq {n k l r r' : ℕ} (h : r = r') :
    Spider.ladderE K q n k l r = Spider.ladderE K q n k l r' ≫
      ((eqToIso (by rw [h])).hom ⊗ₘ (eqToIso (by rw [h])).hom) := by
  subst h; simp

theorem eqToIso_spiderUpTensor_cons2 {n m : ℕ} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (t : Fin m → ℕ) :
    (eqToIso (congrArg (spiderUpTensor K q n) (show finCons a₁ (finCons b₁ t) =
      finCons a₂ (finCons b₂ t) by rw [ha, hb]))).hom =
      (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom ⊗ₘ
          𝟙 (spiderUpTensor K q n t)) := by
  subst ha hb
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight]; rfl

theorem eqToIso_spiderUpTensor_cons3 {n m : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (t : Fin m → ℕ) :
    (eqToIso (congrArg (spiderUpTensor K q n) (show finCons a₁ (finCons b₁ (finCons c₁ t)) =
      finCons a₂ (finCons b₂ (finCons c₂ t)) by rw [ha, hb, hc]))).hom =
      (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom ⊗ₘ
          ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hc)).hom ⊗ₘ
            𝟙 (spiderUpTensor K q n t))) := by
  subst ha hb hc
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight]; rfl

theorem iso_conj_comp2 {C : Type*} [Category* C] {A B C' D E F : C}
    (i1 : A ≅ B) (i2 : C' ≅ D) (i3 : E ≅ F) (f : A ⟶ C') (g : C' ⟶ E) :
    i1.inv ≫ (f ≫ g) ≫ i3.hom = (i1.inv ≫ f ≫ i2.hom) ≫ (i2.inv ≫ g ≫ i3.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem iso_conj_comp3 {C : Type*} [Category* C] {A B C' D E F G H : C}
    (i1 : A ≅ B) (i2 : C' ≅ D) (i3 : E ≅ F) (i4 : G ≅ H)
    (f : A ⟶ C') (g : C' ⟶ E) (h : E ⟶ G) :
    i1.inv ≫ (f ≫ g ≫ h) ≫ i4.hom =
      (i1.inv ≫ f ≫ i2.hom) ≫ (i2.inv ≫ g ≫ i3.hom) ≫ (i3.inv ≫ h ≫ i4.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem eq_of_iso_conj {C : Type*} [Category* C] {X Y X' Y' : C}
    (eX : X ≅ X') (eY : Y ≅ Y') {f g : X ⟶ Y}
    (h : eX.inv ≫ f ≫ eY.hom = eX.inv ≫ g ≫ eY.hom) : f = g := by
  have h1 := congrArg (fun u ↦ eX.hom ≫ u ≫ eY.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1

private theorem pentagon_conj_middle {C : Type*} [Category* C] [MonoidalCategory C]
    {A B₁ B₂ C₁ C₂ T : C} (f : B₁ ⊗ C₁ ⟶ B₂ ⊗ C₂) :
    (α_ (A ⊗ B₁) C₁ T).hom ≫ (α_ A B₁ (C₁ ⊗ T)).hom ≫
      (A ◁ ((α_ B₁ C₁ T).inv ≫ (f ▷ T) ≫ (α_ B₂ C₂ T).hom)) ≫
      (α_ A B₂ (C₂ ⊗ T)).inv ≫ (α_ (A ⊗ B₂) C₂ T).inv =
      ((α_ A B₁ C₁).hom ≫ (A ◁ f) ≫ (α_ A B₂ C₂).inv) ▷ T := by
  have hL : (α_ (A ⊗ B₁) C₁ T).hom ≫ (α_ A B₁ (C₁ ⊗ T)).hom ≫ (A ◁ (α_ B₁ C₁ T).inv) =
      ((α_ A B₁ C₁).hom ▷ T) ≫ (α_ A (B₁ ⊗ C₁) T).hom := by
    have hp := pentagon A B₁ C₁ T
    have h1 := congrArg (· ≫ (A ◁ (α_ B₁ C₁ T).inv)) hp.symm
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
    exact h1
  have hR : (A ◁ (α_ B₂ C₂ T).hom) ≫ (α_ A B₂ (C₂ ⊗ T)).inv ≫ (α_ (A ⊗ B₂) C₂ T).inv =
      (α_ A (B₂ ⊗ C₂) T).inv ≫ ((α_ A B₂ C₂).inv ▷ T) := by
    have hp := pentagon A B₂ C₂ T
    have h1 := congrArg (fun u ↦ (α_ A (B₂ ⊗ C₂) T).inv ≫ ((α_ A B₂ C₂).inv ▷ T) ≫ u ≫
      (α_ A B₂ (C₂ ⊗ T)).inv ≫ (α_ (A ⊗ B₂) C₂ T).inv) hp
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1
    exact h1
  have hLa : ∀ {Z : C} (g : (A ⊗ (B₁ ⊗ C₁) ⊗ T) ⟶ Z),
      (α_ (A ⊗ B₁) C₁ T).hom ≫ (α_ A B₁ (C₁ ⊗ T)).hom ≫ (A ◁ (α_ B₁ C₁ T).inv) ≫ g =
      ((α_ A B₁ C₁).hom ▷ T) ≫ (α_ A (B₁ ⊗ C₁) T).hom ≫ g := fun g ↦ by
    rw [← Category.assoc _ _ g, ← Category.assoc _ _ g, hL, Category.assoc]
  have hM : (α_ A (B₁ ⊗ C₁) T).hom ≫ (A ◁ (f ▷ T)) ≫ (α_ A (B₂ ⊗ C₂) T).inv =
      (A ◁ f) ▷ T := by
    rw [← Category.assoc, Iso.comp_inv_eq, ← associator_naturality_middle]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hLa, hR, ← Category.assoc _ _ ((α_ A B₂ C₂).inv ▷ T),
    ← Category.assoc (α_ A (B₁ ⊗ C₁) T).hom, hM]
  simp only [MonoidalCategory.comp_whiskerRight]

/-- Reassociation `(S a ⊗ (S b ⊗ (S c ⊗ T))) ≅ (((S a ⊗ S b) ⊗ S c) ⊗ T)`. -/
@[expose]
def isoThreeRaw {n : ℕ} (a b c : ℕ) (T : Spider K q n) :
    Spider.strandObj K q n a .up ⊗ (Spider.strandObj K q n b .up ⊗
        (Spider.strandObj K q n c .up ⊗ T)) ≅
      ((Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
        Spider.strandObj K q n c .up) ⊗ T :=
  (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm

theorem isoThreeRaw_conj_0 {n : ℕ} {a a' b b' c : ℕ} {T : Spider K q n}
    (f : Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up ⟶
      Spider.strandObj K q n a' .up ⊗ Spider.strandObj K q n b' .up) :
    (isoThreeRaw (K := K) (q := q) (n := n) a b c T).inv ≫
      ((α_ _ _ _).inv ≫ (f ▷ (Spider.strandObj K q n c .up ⊗ T)) ≫ (α_ _ _ _).hom) ≫
      (isoThreeRaw (K := K) (q := q) (n := n) a' b' c T).hom =
      (f ▷ Spider.strandObj K q n c .up) ▷ T := by
  dsimp only [isoThreeRaw]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]

theorem isoThreeRaw_conj_1 {n : ℕ} {a b b' c c' : ℕ} {T : Spider K q n}
    (f : Spider.strandObj K q n b .up ⊗ Spider.strandObj K q n c .up ⟶
      Spider.strandObj K q n b' .up ⊗ Spider.strandObj K q n c' .up) :
    (isoThreeRaw (K := K) (q := q) (n := n) a b c T).inv ≫
      (Spider.strandObj K q n a .up ◁ ((α_ _ _ _).inv ≫ (f ▷ T) ≫ (α_ _ _ _).hom)) ≫
      (isoThreeRaw (K := K) (q := q) (n := n) a b' c' T).hom =
      ((α_ _ _ _).hom ≫ (Spider.strandObj K q n a .up ◁ f) ≫ (α_ _ _ _).inv) ▷ T := by
  dsimp only [isoThreeRaw]
  simpa only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc] using
    pentagon_conj_middle (A := Spider.strandObj K q n a .up) (T := T) f

theorem isoThreeRaw_conj_eq {n : ℕ} {a a' b b' c c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (T : Spider K q n) :
    (isoThreeRaw (K := K) (q := q) (n := n) a b c T).inv ≫
      ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom ⊗ₘ
          ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hc)).hom ⊗ₘ 𝟙 T))) ≫
      (isoThreeRaw (K := K) (q := q) (n := n) a' b' c' T).hom =
      (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom) ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hc)).hom) ▷ T := by
  subst ha hb hc; simp

/-! ### 3. Zero-Rung, Divided-Power, Distant-Rung, $E/F$ Commutation, and Square Switch -/

theorem whiskerLeft_sum {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) (A : C) {X Y : C} (f : ι → (X ⟶ Y)) :
    A ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, A ◁ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      MonoidalPreadditive.whiskerLeft_add, ih]

theorem whiskerRight_sum {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) (A : C) :
    (∑ i ∈ s, f i) ▷ A = ∑ i ∈ s, f i ▷ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      MonoidalPreadditive.add_whiskerRight, ih]

/-- `spiderTensorLadderF` at `r = 0` is the canonical `eqToIso`. -/
theorem spiderTensorLadderF_zero_r {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p : Fin (m - 1)),
      spiderTensorLadderF K q n k p 0 =
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightAddR_zero k p).symm)).hom
  | 0, _, _, p => Fin.elim0 p
  | 1, _, _, p => Fin.elim0 p
  | m + 2, k, hk, ⟨0, _⟩ => by
    -- Unfold `spiderTensorLadderF` at index `0` and reduce reflexive `eqToIso` to `eqToHom rfl`
    change (α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 0 ▷ _) ≫ (α_ _ _ _).hom =
      eqToHom (rfl : Spider.strandObj K q n (k 0) .up ⊗
        (Spider.strandObj K q n (k 1) .up ⊗
          spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) = _)
    rw [Spider.ladderF_zero (hk 0) (hk 1), eqToHom_refl]
    simp only [Nat.add_zero, Nat.sub_zero, eqToIso_refl, Iso.refl_hom, tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | m + 2, k, hk, ⟨i + 1, hi⟩ => by
    dsimp only [spiderTensorLadderF]
    rw [spiderTensorLadderF_zero_r (fun j ↦ k j.succ) (fun j ↦ hk j.succ) ⟨i, by omega⟩]
    exact (eqToIso_spiderUpTensor_cons (K := K) (q := q) (n := n) (k 0)
      (natWeightAddR_zero (fun j ↦ k j.succ) ⟨i, by omega⟩).symm).symm

/-- `spiderTensorLadderE` at `r = 0` is the canonical `eqToIso`. -/
theorem spiderTensorLadderE_zero_r {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p : Fin (m - 1)),
      spiderTensorLadderE K q n k p 0 =
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightSubR_zero k p).symm)).hom
  | 0, _, _, p => Fin.elim0 p
  | 1, _, _, p => Fin.elim0 p
  | m + 2, k, hk, ⟨0, _⟩ => by
    -- Unfold `spiderTensorLadderE` at index `0` and reduce reflexive `eqToIso` to `eqToHom rfl`
    change (α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 0 ▷ _) ≫ (α_ _ _ _).hom =
      eqToHom (rfl : Spider.strandObj K q n (k 0) .up ⊗
        (Spider.strandObj K q n (k 1) .up ⊗
          spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) = _)
    rw [Spider.ladderE_zero (hk 0) (hk 1), eqToHom_refl]
    simp only [Nat.add_zero, Nat.sub_zero, eqToIso_refl, Iso.refl_hom, tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | m + 2, k, hk, ⟨i + 1, hi⟩ => by
    dsimp only [spiderTensorLadderE]
    rw [spiderTensorLadderE_zero_r (fun j ↦ k j.succ) (fun j ↦ hk j.succ) ⟨i, by omega⟩]
    exact (eqToIso_spiderUpTensor_cons (K := K) (q := q) (n := n) (k 0)
      (natWeightSubR_zero (fun j ↦ k j.succ) ⟨i, by omega⟩).symm).symm

/-- `spiderTensorLadderF` vanishes when `r > k_{p+1}` or `k_p + r > n`. -/
theorem spiderTensorLadderF_eq_zero_of_out {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      ¬ (k ⟨p.val, by omega⟩ ≤ n ∧ k ⟨p.val + 1, by omega⟩ ≤ n ∧
        r ≤ k ⟨p.val + 1, by omega⟩ ∧ k ⟨p.val, by omega⟩ + r ≤ n) →
      spiderTensorLadderF K q n k p r = 0
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, hout => by
    -- Unfold `spiderTensorLadderF` at `0` and align `spiderUpTensor`/`natWeightAddR` endpoints
    change (α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom = 0
    have hout0 : ¬ (k 0 ≤ n ∧ k 1 ≤ n ∧ r ≤ k 1 ∧ k 0 + r ≤ n) := hout
    rw [Spider.ladderF_eq_zero hout0]; simp
  | m + 2, k, ⟨i + 1, hi⟩, r, hout => by
    -- Unfold `spiderTensorLadderF` at `i+1` and align `spiderUpTensor`/`natWeightAddR` endpoints
    change Spider.strandObj K q n (k 0) .up ◁
      spiderTensorLadderF K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ r = 0
    rw [spiderTensorLadderF_eq_zero_of_out (fun j ↦ k j.succ) ⟨i, by omega⟩ r hout]; simp

/-- `spiderTensorLadderE` vanishes when `r > k_p` or `k_{p+1} + r > n`. -/
theorem spiderTensorLadderE_eq_zero_of_out {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      ¬ (k ⟨p.val, by omega⟩ ≤ n ∧ k ⟨p.val + 1, by omega⟩ ≤ n ∧
        r ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ + r ≤ n) →
      spiderTensorLadderE K q n k p r = 0
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, hout => by
    -- Unfold `spiderTensorLadderE` at `0` and align `spiderUpTensor`/`natWeightSubR` endpoints
    change (α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom = 0
    have hout0 : ¬ (k 0 ≤ n ∧ k 1 ≤ n ∧ r ≤ k 0 ∧ k 1 + r ≤ n) := hout
    rw [Spider.ladderE_eq_zero hout0]; simp
  | m + 2, k, ⟨i + 1, hi⟩, r, hout => by
    -- Unfold `spiderTensorLadderE` at `i+1` and align `spiderUpTensor`/`natWeightSubR` endpoints
    change Spider.strandObj K q n (k 0) .up ◁
      spiderTensorLadderE K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ r = 0
    rw [spiderTensorLadderE_eq_zero_of_out (fun j ↦ k j.succ) ⟨i, by omega⟩ r hout]; simp

theorem natWeightAddR_add {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r s : ℕ) :
    natWeightAddR (natWeightAddR k p r) p s = natWeightAddR k p (r + s) := by
  ext j; simp only [natWeightAddR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [h2, hne, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

theorem natWeightSubR_add {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r s : ℕ) :
    natWeightSubR (natWeightSubR k p r) p s = natWeightSubR k p (r + s) := by
  ext j; simp only [natWeightSubR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [h2, hne, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

theorem spiderTensorLadderF_zero_eq {n m : ℕ} (k : Fin (m + 2) → ℕ) (r : ℕ) :
    spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ r =
      (α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)
        (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (Spider.ladderF K q n (k 0) (k 1) r ▷
        spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (Spider.strandObj K q n (k 0 + r) .up) (Spider.strandObj K q n (k 1 - r) .up)
        (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).hom := rfl

theorem spiderTensorLadderE_zero_eq {n m : ℕ} (k : Fin (m + 2) → ℕ) (r : ℕ) :
    spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ r =
      (α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up)
        (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (Spider.ladderE K q n (k 0) (k 1) r ▷
        spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (Spider.strandObj K q n (k 0 - r) .up) (Spider.strandObj K q n (k 1 + r) .up)
        (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))).hom := rfl

theorem spiderTensorLadderF_one_eq {n m : ℕ} (k : Fin (m + 3) → ℕ) (r : ℕ) :
    spiderTensorLadderF K q n k ⟨1, by omega⟩ r =
      Spider.strandObj K q n (k 0) .up ◁
        ((α_ (Spider.strandObj K q n (k 1) .up) (Spider.strandObj K q n (k 2) .up)
          (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ))).inv ≫
        (Spider.ladderF K q n (k 1) (k 2) r ▷
          spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)) ≫
        (α_ (Spider.strandObj K q n (k 1 + r) .up) (Spider.strandObj K q n (k 2 - r) .up)
          (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ))).hom) := rfl

theorem spiderTensorLadderE_one_eq {n m : ℕ} (k : Fin (m + 3) → ℕ) (r : ℕ) :
    spiderTensorLadderE K q n k ⟨1, by omega⟩ r =
      Spider.strandObj K q n (k 0) .up ◁
        ((α_ (Spider.strandObj K q n (k 1) .up) (Spider.strandObj K q n (k 2) .up)
          (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ))).inv ≫
        (Spider.ladderE K q n (k 1) (k 2) r ▷
          spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)) ≫
        (α_ (Spider.strandObj K q n (k 1 - r) .up) (Spider.strandObj K q n (k 2 + r) .up)
          (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ))).hom) := rfl

/-- Eq. (5.3) for $F$:
$F_p^{(r)} F_p^{(s)} = \begin{bmatrix} r+s \\ r \end{bmatrix}_q F_p^{(r+s)}$. -/
theorem spiderTensorLadderF_comp_F (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ), (∀ j, k j ≤ n) → ∀ (p : Fin (m - 1)) (r s : ℕ),
      r + s ≤ k ⟨p.val + 1, by omega⟩ → k ⟨p.val, by omega⟩ + (r + s) ≤ n →
      spiderTensorLadderF K q n k p r ≫
        spiderTensorLadderF K q n (natWeightAddR k p r) p s ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightAddR_add k p r s))).hom =
        qBinom q ((r + s : ℕ) : ℤ) r • spiderTensorLadderF K q n k p (r + s)
  | 0, _, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, k, hk, ⟨0, _⟩, r, s, hrs, hkrs => by
    have heq2 : (eqToIso (congrArg (spiderUpTensor K q n)
        (natWeightAddR_add k ⟨0, Nat.succ_pos _⟩ r s))).hom =
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (Nat.add_assoc (k 0) r s))).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (Nat.sub_sub (k 1) r s))).hom ⊗ₘ
          𝟙 (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))) :=
      eqToIso_spiderUpTensor_cons2 (Nat.add_assoc (k 0) r s) (Nat.sub_sub (k 1) r s) _
    -- Unfold `spiderTensorLadderF` at index `0` and evaluate `natWeightAddR` at `0` and `1`
    change ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0 + r) (k 1 - r) s ▷ _) ≫ (α_ _ _ _).hom) ≫ _ =
      qBinom q ((r + s : ℕ) : ℤ) r •
        ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) (r + s) ▷ _) ≫ (α_ _ _ _).hom)
    rw [heq2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← associator_naturality, tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight]
    congr 2; congr 1
    have hrs' : s + r ≤ k 1 := by simpa [Nat.add_comm] using hrs
    have hkrs' : k 0 + (s + r) ≤ n := by simpa [Nat.add_comm] using hkrs
    have hsq := Spider.square_removal_F (K := K) (q := q) (n := n) (k 0) (k 1) s r
      (hk 0) (hk 1) hrs' hkrs'
    have hqb : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [Nat.add_comm s r, ← qBinom_symm hq (Nat.le_add_left s r), Nat.add_sub_cancel]
    rw [hqb, ladderF_eq_of_eq (Nat.add_comm s r)] at hsq
    have h2 := congrArg (· ≫ ((eqToIso (by rw [Nat.add_comm s r])).hom ⊗ₘ
      (eqToIso (by rw [Nat.add_comm s r])).hom)) hsq
    simpa only [Category.assoc, Linear.smul_comp, tensorHom_comp_tensorHom,
      eqToIso.hom, eqToHom_trans, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id] using h2
  | m + 2, k, hk, ⟨i + 1, hi⟩, r, s, hrs, hkrs => by
    have ih := spiderTensorLadderF_comp_F hq (fun j ↦ k j.succ) (fun j ↦ hk j.succ)
      ⟨i, by omega⟩ r s hrs hkrs
    have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_eqToIso_cons (k 0) (natWeightAddR_add (fun j ↦ k j.succ) ⟨i, by omega⟩ r s)]
      at hcon
    exact hcon

/-- Eq. (5.3) for $E$:
$E_p^{(r)} E_p^{(s)} = \begin{bmatrix} r+s \\ r \end{bmatrix}_q E_p^{(r+s)}$. -/
theorem spiderTensorLadderE_comp_E (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ), (∀ j, k j ≤ n) → ∀ (p : Fin (m - 1)) (r s : ℕ),
      r + s ≤ k ⟨p.val, by omega⟩ → k ⟨p.val + 1, by omega⟩ + (r + s) ≤ n →
      spiderTensorLadderE K q n k p r ≫
        spiderTensorLadderE K q n (natWeightSubR k p r) p s ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightSubR_add k p r s))).hom =
        qBinom q ((r + s : ℕ) : ℤ) r • spiderTensorLadderE K q n k p (r + s)
  | 0, _, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, k, hk, ⟨0, _⟩, r, s, hrs, hlrs => by
    have heq2 : (eqToIso (congrArg (spiderUpTensor K q n)
        (natWeightSubR_add k ⟨0, Nat.succ_pos _⟩ r s))).hom =
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (Nat.sub_sub (k 0) r s))).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (Nat.add_assoc (k 1) r s))).hom ⊗ₘ
          𝟙 (spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ))) :=
      eqToIso_spiderUpTensor_cons2 (Nat.sub_sub (k 0) r s) (Nat.add_assoc (k 1) r s) _
    -- Unfold `spiderTensorLadderE` at index `0` and evaluate `natWeightSubR` at `0` and `1`
    change ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0 - r) (k 1 + r) s ▷ _) ≫ (α_ _ _ _).hom) ≫ _ =
      qBinom q ((r + s : ℕ) : ℤ) r •
        ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) (r + s) ▷ _) ≫ (α_ _ _ _).hom)
    rw [heq2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← associator_naturality, tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight]
    congr 2; congr 1
    have hrs' : s + r ≤ k 0 := by simpa [Nat.add_comm] using hrs
    have hlrs' : k 1 + (s + r) ≤ n := by simpa [Nat.add_comm] using hlrs
    have hsq := Spider.square_removal_E (K := K) (q := q) (n := n) (k 0) (k 1) s r
      (hk 0) (hk 1) hrs' hlrs'
    have hqb : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [Nat.add_comm s r, ← qBinom_symm hq (Nat.le_add_left s r), Nat.add_sub_cancel]
    rw [hqb, ladderE_eq_of_eq (Nat.add_comm s r)] at hsq
    have h2 := congrArg (· ≫ ((eqToIso (by rw [Nat.add_comm s r])).hom ⊗ₘ
      (eqToIso (by rw [Nat.add_comm s r])).hom)) hsq
    simpa only [Category.assoc, Linear.smul_comp, tensorHom_comp_tensorHom,
      eqToIso.hom, eqToHom_trans, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id] using h2
  | m + 2, k, hk, ⟨i + 1, hi⟩, r, s, hrs, hlrs => by
    have ih := spiderTensorLadderE_comp_E hq (fun j ↦ k j.succ) (fun j ↦ hk j.succ)
      ⟨i, by omega⟩ r s hrs hlrs
    have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_eqToIso_cons (k 0) (natWeightSubR_add (fun j ↦ k j.succ) ⟨i, by omega⟩ r s)]
      at hcon
    exact hcon

theorem natWeightAddR_comm_far {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ) :
    natWeightAddR (natWeightAddR k p r) p' s = natWeightAddR (natWeightAddR k p' s) p r := by
  ext j; simp only [natWeightAddR_apply]
  have : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p'.val, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p'.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p'.val, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p'.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  split_ifs <;> simp_all

theorem natWeightSubR_comm_far {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ) :
    natWeightSubR (natWeightSubR k p r) p' s = natWeightSubR (natWeightSubR k p' s) p r := by
  ext j; simp only [natWeightSubR_apply]
  have : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p'.val, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p'.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p'.val, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p'.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  split_ifs <;> simp_all

/-- Distant-rung commutativity for $F_p^{(r)}$ and $F_{p'}^{(s)}$ (`|p - p'| ≥ 2`). -/
theorem spiderTensorLadderF_comm_far {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1)) (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val)
      (r s : ℕ),
      spiderTensorLadderF K q n k p' s ≫
        spiderTensorLadderF K q n (natWeightAddR k p' s) p r =
      spiderTensorLadderF K q n k p r ≫
        spiderTensorLadderF K q n (natWeightAddR k p r) p' s ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightAddR_comm_far k p p' hfar r s))).hom
  | 0, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, ⟨0, _⟩, hfar, _, _ => by omega
  | m + 2, k, ⟨0, _⟩, ⟨1, _⟩, hfar, _, _ => by dsimp only at hfar; omega
  | m + 2, k, ⟨1, _⟩, ⟨0, _⟩, hfar, _, _ => by dsimp only at hfar; omega
  | m + 2, k, ⟨0, _⟩, ⟨i + 2, hi⟩, hfar, r, s => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    -- Unfold `spiderTensorLadderF` at `0`/`i + 2`, evaluate `natWeightAddR`, reduce `eqToIso`
    change (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
        spiderTensorLadderF K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ s)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) =
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + r) .up ◁ (Spider.strandObj K q n (k 1 - r) .up ◁
        spiderTensorLadderF K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ s)) ≫
      eqToHom (rfl : (Spider.strandObj K q n (k 0 + r) .up ⊗
        (Spider.strandObj K q n (k 1 - r) .up ⊗
          spiderUpTensor K q n (natWeightAddR (fun j : Fin (m' + 2) ↦ k j.succ.succ)
            ⟨i, by omega⟩ s))) = _)
    rw [eqToHom_refl, Category.comp_id]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
      ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗ Spider.strandObj K q n (k 1) .up) ◁ _),
      MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
  | m + 2, k, ⟨i + 2, hi⟩, ⟨0, _⟩, hfar, r, s => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    -- Unfold `spiderTensorLadderF` at `i + 2`/`0`, evaluate `natWeightAddR`, reduce `eqToIso`
    change ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + s) .up ◁ (Spider.strandObj K q n (k 1 - s) .up ◁
        spiderTensorLadderF K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ r)) =
      (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
        spiderTensorLadderF K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ r)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      eqToHom (rfl : (Spider.strandObj K q n (k 0 + s) .up ⊗
        (Spider.strandObj K q n (k 1 - s) .up ⊗
          spiderUpTensor K q n (natWeightAddR (fun j : Fin (m' + 2) ↦ k j.succ.succ)
            ⟨i, by omega⟩ r))) = _)
    rw [eqToHom_refl, Category.comp_id]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
      ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗ Spider.strandObj K q n (k 1) .up) ◁ _),
      MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
  | m + 2, k, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hfar, r, s => by
    have hfar' : i + 1 < j ∨ j + 1 < i := by dsimp at hfar; omega
    have ih := spiderTensorLadderF_comm_far (n := n)
      (fun t ↦ k t.succ) ⟨i, by omega⟩ ⟨j, by omega⟩ hfar' r s
    have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToIso_cons (k 0)
        (natWeightAddR_comm_far (fun t ↦ k t.succ) ⟨i, by omega⟩ ⟨j, by omega⟩ hfar' r s)]
      at hcon
    exact hcon

/-- Distant-rung commutativity for $E_p^{(r)}$ and $E_{p'}^{(s)}$ (`|p - p'| ≥ 2`). -/
theorem spiderTensorLadderE_comm_far {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1)) (hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val)
      (r s : ℕ),
      spiderTensorLadderE K q n k p' s ≫
        spiderTensorLadderE K q n (natWeightSubR k p' s) p r =
      spiderTensorLadderE K q n k p r ≫
        spiderTensorLadderE K q n (natWeightSubR k p r) p' s ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (natWeightSubR_comm_far k p p' hfar r s))).hom
  | 0, _, p, _, _, _, _ => Fin.elim0 p
  | 1, _, p, _, _, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, ⟨0, _⟩, hfar, _, _ => by omega
  | m + 2, k, ⟨0, _⟩, ⟨1, _⟩, hfar, _, _ => by dsimp only at hfar; omega
  | m + 2, k, ⟨1, _⟩, ⟨0, _⟩, hfar, _, _ => by dsimp only at hfar; omega
  | m + 2, k, ⟨0, _⟩, ⟨i + 2, hi⟩, hfar, r, s => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    -- Unfold `spiderTensorLadderE` at `0`/`i + 2`, evaluate `natWeightSubR`, reduce `eqToIso`
    change (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
        spiderTensorLadderE K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ s)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) =
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - r) .up ◁ (Spider.strandObj K q n (k 1 + r) .up ◁
        spiderTensorLadderE K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ s)) ≫
      eqToHom (rfl : (Spider.strandObj K q n (k 0 - r) .up ⊗
        (Spider.strandObj K q n (k 1 + r) .up ⊗
          spiderUpTensor K q n (natWeightSubR (fun j : Fin (m' + 2) ↦ k j.succ.succ)
            ⟨i, by omega⟩ s))) = _)
    rw [eqToHom_refl, Category.comp_id]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
      ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗ Spider.strandObj K q n (k 1) .up) ◁ _),
      MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
  | m + 2, k, ⟨i + 2, hi⟩, ⟨0, _⟩, hfar, r, s => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    -- Unfold `spiderTensorLadderE` at `i + 2`/`0`, evaluate `natWeightSubR`, reduce `eqToIso`
    change ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - s) .up ◁ (Spider.strandObj K q n (k 1 + s) .up ◁
        spiderTensorLadderE K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ r)) =
      (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
        spiderTensorLadderE K q n (fun j : Fin (m' + 2) ↦ k j.succ.succ) ⟨i, by omega⟩ r)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      eqToHom (rfl : (Spider.strandObj K q n (k 0 - s) .up ⊗
        (Spider.strandObj K q n (k 1 + s) .up ⊗
          spiderUpTensor K q n (natWeightSubR (fun j : Fin (m' + 2) ↦ k j.succ.succ)
            ⟨i, by omega⟩ r))) = _)
    rw [eqToHom_refl, Category.comp_id]
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
      ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗ Spider.strandObj K q n (k 1) .up) ◁ _),
      MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
  | m + 2, k, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hfar, r, s => by
    have hfar' : i + 1 < j ∨ j + 1 < i := by dsimp at hfar; omega
    have ih := spiderTensorLadderE_comm_far (n := n)
      (fun t ↦ k t.succ) ⟨i, by omega⟩ ⟨j, by omega⟩ hfar' r s
    have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToIso_cons (k 0)
        (natWeightSubR_comm_far (fun t ↦ k t.succ) ⟨i, by omega⟩ ⟨j, by omega⟩ hfar' r s)]
      at hcon
    exact hcon

theorem natWeight_switch_lhs_eq {m : ℕ} {k l : Fin m → ℕ} {p : Fin (m - 1)} {r s : ℕ}
    (hl : ∀ j, l j =
      if j = ⟨p.val + 1, by omega⟩ then ((k j : ℤ) + s - r).toNat
      else if j = ⟨p.val, by omega⟩ then ((k j : ℤ) - s + r).toNat
      else k j)
    (hmid : s ≤ k ⟨p.val, by omega⟩) (hls0 : (0 : ℤ) ≤ (k ⟨p.val + 1, by omega⟩ : ℤ) + s - r) :
    natWeightAddR (natWeightSubR k p s) p r = l := by
  ext j; rw [hl j]; simp only [natWeightAddR_apply, natWeightSubR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · subst h1; simp only [↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · subst h2; simp only [h1, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

theorem natWeight_switch_rhs_eq {m : ℕ} {k l : Fin m → ℕ} {p : Fin (m - 1)} {r s t : ℕ}
    (hl : ∀ j, l j =
      if j = ⟨p.val + 1, by omega⟩ then ((k j : ℤ) + s - r).toNat
      else if j = ⟨p.val, by omega⟩ then ((k j : ℤ) - s + r).toNat
      else k j)
    (ht : t ≤ min r s ∧ r - t ≤ k ⟨p.val + 1, by omega⟩)
    (hkr0 : (0 : ℤ) ≤ (k ⟨p.val, by omega⟩ : ℤ) - s + r)
    (hls0 : (0 : ℤ) ≤ (k ⟨p.val + 1, by omega⟩ : ℤ) + s - r) :
    natWeightSubR (natWeightAddR k p (r - t)) p (s - t) = l := by
  ext j; rw [hl j]; simp only [natWeightSubR_apply, natWeightAddR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · subst h1; simp only [↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · subst h2; simp only [h1, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

/-- Eq. (5.4) square switch on `spiderUpTensor`, covering both in-bounds (`Spider.square_switch_FE`)
and out-of-bounds (`Spider.square_switch_FE_of_out`) intermediate weights. -/
theorem spiderTensorLadder_switch (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ {m : ℕ} (k l : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p : Fin (m - 1)) (r s : ℕ)
      (hl : ∀ j, l j =
        if j = ⟨p.val + 1, by omega⟩ then ((k j : ℤ) + s - r).toNat
        else if j = ⟨p.val, by omega⟩ then ((k j : ℤ) - s + r).toNat
        else k j)
      (hkr0 : (0 : ℤ) ≤ (k ⟨p.val, by omega⟩ : ℤ) - s + r)
      (_hkrn : (k ⟨p.val, by omega⟩ : ℤ) - s + r ≤ n)
      (hls0 : (0 : ℤ) ≤ (k ⟨p.val + 1, by omega⟩ : ℤ) + s - r)
      (_hlsn : (k ⟨p.val + 1, by omega⟩ : ℤ) + s - r ≤ n),
      (if hmid : s ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ + s ≤ n then
        spiderTensorLadderE K q n k p s ≫
          spiderTensorLadderF K q n (natWeightSubR k p s) p r ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_switch_lhs_eq hl hmid.left hls0))).hom
      else 0) =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ k ⟨p.val + 1, by omega⟩ ∧
            k ⟨p.val, by omega⟩ + (r - t) ≤ n then
          qBinom q ((k ⟨p.val, by omega⟩ : ℤ) - k ⟨p.val + 1, by omega⟩ + r - s) t •
            (spiderTensorLadderF K q n k p (r - t) ≫
              spiderTensorLadderE K q n (natWeightAddR k p (r - t)) p (s - t) ≫
              (eqToIso (congrArg (spiderUpTensor K q n)
                (natWeight_switch_rhs_eq hl ⟨ht.left, ht.right.left⟩ hkr0 hls0))).hom)
        else 0
  | 0, _, _, _, p, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, _, _, _, p, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, k, l, hk, ⟨0, _⟩, r, s, hl, hkr0, hkrn, hls0, hlsn => by
    have hl_eq : l = finCons ((k 0 : ℤ) - s + r).toNat
        (finCons ((k 1 : ℤ) + s - r).toNat (fun j : Fin m ↦ k j.succ.succ)) := by
      ext j; rw [hl j]
      refine Fin.cases (by simp) (fun j' ↦ Fin.cases (by simp) (fun j'' ↦ by
        simp [Fin.ext_iff]) j') j
    subst hl_eq
    set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ)
    set a := ((k 0 : ℤ) - s + r).toNat
    set b := ((k 1 : ℤ) + s - r).toNat
    -- Unfold `spiderTensorLadderE`/`F` at `0`, evaluate `natWeightSubR`/`AddR`, and fold `T, a, b`
    change (if hmid : s ≤ k 0 ∧ k 1 + s ≤ n then
        ((α_ _ _ T).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ T) ≫ (α_ _ _ T).hom) ≫
        ((α_ _ _ T).inv ≫ (Spider.ladderF K q n (k 0 - s) (k 1 + s) r ▷ T) ≫ (α_ _ _ T).hom) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 - s + r) .up ⊗
            (Spider.strandObj K q n (k 1 + s - r) .up ⊗ T) =
          Spider.strandObj K q n a .up ⊗ (Spider.strandObj K q n b .up ⊗ T) by
            have ha : k 0 - s + r = a := by omega
            have hb : k 1 + s - r = b := by omega
            rw [ha, hb])).hom
      else 0) =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ k 1 ∧ k 0 + (r - t) ≤ n then
          qBinom q ((k 0 : ℤ) - k 1 + r - s) t •
            (((α_ _ _ T).inv ≫ (Spider.ladderF K q n (k 0) (k 1) (r - t) ▷ T) ≫ (α_ _ _ T).hom) ≫
            ((α_ _ _ T).inv ≫
              (Spider.ladderE K q n (k 0 + (r - t)) (k 1 - (r - t)) (s - t) ▷ T) ≫
              (α_ _ _ T).hom) ≫
            (eqToIso (show Spider.strandObj K q n (k 0 + (r - t) - (s - t)) .up ⊗
                (Spider.strandObj K q n (k 1 - (r - t) + (s - t)) .up ⊗ T) =
              Spider.strandObj K q n a .up ⊗ (Spider.strandObj K q n b .up ⊗ T) by
                have ha : k 0 + (r - t) - (s - t) = a := by omega
                have hb : k 1 - (r - t) + (s - t) = b := by omega
                rw [ha, hb])).hom)
        else 0
    apply eq_of_iso_conj
      (α_ (Spider.strandObj K q n (k 0) .up) (Spider.strandObj K q n (k 1) .up) T).symm
      (α_ (Spider.strandObj K q n a .up) (Spider.strandObj K q n b .up) T).symm
    simp only [Iso.symm_inv, Iso.symm_hom, Preadditive.comp_sum, Preadditive.sum_comp]
    have hRHS : ∀ t ∈ Finset.range (min r s + 1),
        (α_ _ _ T).hom ≫
          (if ht : t ≤ min r s ∧ r - t ≤ k 1 ∧ k 0 + (r - t) ≤ n then
            qBinom q ((k 0 : ℤ) - k 1 + r - s) t •
              (((α_ _ _ T).inv ≫ (Spider.ladderF K q n (k 0) (k 1) (r - t) ▷ T) ≫
                (α_ _ _ T).hom) ≫
              ((α_ _ _ T).inv ≫
                (Spider.ladderE K q n (k 0 + (r - t)) (k 1 - (r - t)) (s - t) ▷ T) ≫
                (α_ _ _ T).hom) ≫
              (eqToIso (show Spider.strandObj K q n (k 0 + (r - t) - (s - t)) .up ⊗
                  (Spider.strandObj K q n (k 1 - (r - t) + (s - t)) .up ⊗ T) =
                Spider.strandObj K q n a .up ⊗ (Spider.strandObj K q n b .up ⊗ T) by
                  have ha : k 0 + (r - t) - (s - t) = a := by omega
                  have hb : k 1 - (r - t) + (s - t) = b := by omega
                  rw [ha, hb])).hom)
          else 0) ≫ (α_ _ _ T).inv =
        (if ht : t ≤ min r s ∧ r - t ≤ k 1 ∧ k 0 + (r - t) ≤ n then
          qBinom q ((k 0 : ℤ) - k 1 + r - s) t •
            (Spider.ladderF K q n (k 0) (k 1) (r - t) ≫
              Spider.ladderE K q n (k 0 + (r - t)) (k 1 - (r - t)) (s - t) ≫
              ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                (by omega : k 0 + (r - t) - (s - t) = a))).hom ⊗ₘ
                (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
                  (by omega : k 1 - (r - t) + (s - t) = b))).hom))
        else 0) ▷ T := by
      intro t _
      by_cases ht : t ≤ min r s ∧ r - t ≤ k 1 ∧ k 0 + (r - t) ≤ n
      · rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
        simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight]
        congr 1
        rw [eqToIso_tensor2 (by omega : k 0 + (r - t) - (s - t) = a)
          (by omega : k 1 - (r - t) + (s - t) = b) T]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
        simp only [MonoidalCategory.comp_whiskerRight, tensorHom_id]
      · rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht)]
        simp
    rw [Finset.sum_congr rfl hRHS, ← whiskerRight_sum]
    by_cases hmid : s ≤ k 0 ∧ k 1 + s ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true hmid)]
      rw [eqToIso_tensor2 (by omega : k 0 - s + r = a) (by omega : k 1 + s - r = b) T]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← associator_naturality_assoc, Iso.hom_inv_id, Category.comp_id, tensorHom_id,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
      congr 1
      have hkrn0 : (k 0 : ℤ) - s + r ≤ n := hkrn
      have hls00 : (0 : ℤ) ≤ (k 1 : ℤ) + s - r := hls0
      have hsw := Spider.square_switch_FE (K := K) (q := q) (n := n) (k 0) (k 1) r s
        (hk 0) (hk 1) hmid.left hmid.right (by omega) (by omega)
      rw [← Category.assoc, hsw, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with ht
      · rw [Linear.smul_comp]; congr 1
        simp only [Category.assoc, tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans]
      · simp
    · rw [dite_eq_right_of_eq_false (eq_false hmid), Limits.zero_comp, Limits.comp_zero,
        Spider.square_switch_FE_of_out hq (k 0) (k 1) r s (hk 0) (hk 1) hkr0 hkrn hls0 hlsn hmid,
        MonoidalPreadditive.zero_whiskerRight]
  | m + 2, k, l, hk, ⟨i + 1, hi⟩, r, s, hl, hkr0, hkrn, hls0, hlsn => by
    have hl0 : l 0 = k 0 := by rw [hl 0]; simp [Fin.ext_iff]
    set l' : Fin (m + 1) → ℕ := fun j ↦ l j.succ
    have hl_eq : l = finCons (k 0) l' := by
      ext j; refine Fin.cases hl0 (fun _ ↦ rfl) j
    have hl' : ∀ j : Fin (m + 1), l' j =
        if j = ⟨i + 1, by omega⟩ then ((k j.succ : ℤ) + s - r).toNat
        else if j = ⟨i, by omega⟩ then ((k j.succ : ℤ) - s + r).toNat
        else k j.succ := fun j ↦ by
      dsimp only [l']
      rw [hl j.succ]
      have h1 : (j.succ = ⟨i + 1 + 1, by omega⟩) ↔ (j = ⟨i + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      have h2 : (j.succ = ⟨i + 1, by omega⟩) ↔ (j = ⟨i, by omega⟩) := by
        simp [Fin.ext_iff]
      simp only [h1, h2]
    clear_value l'
    subst hl_eq
    have ih := spiderTensorLadder_switch hq (fun j ↦ k j.succ) l'
      (fun j ↦ hk j.succ) ⟨i, by omega⟩ r s hl' hkr0 hkrn hls0 hlsn
    have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
    rw [whiskerLeft_sum] at hcon
    refine Eq.trans ?_ (hcon.trans ?_)
    · by_cases hmid : s ≤ k ⟨i + 1, by omega⟩ ∧ k ⟨i + 1 + 1, by omega⟩ + s ≤ n
      · have hmid' : s ≤ k (⟨i, by omega⟩ : Fin (m + 1)).succ ∧
            k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ + s ≤ n := hmid
        rw [dite_eq_left_of_eq_true (eq_true hmid)]
        have hstep : Spider.strandObj K q n (k 0) .up ◁
            (if h : s ≤ k (⟨i, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ + s ≤ n then
              spiderTensorLadderE K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ s ≫
                spiderTensorLadderF K q n
                  (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ s) ⟨i, by omega⟩ r ≫
                (eqToIso (congrArg (spiderUpTensor K q n)
                  (natWeight_switch_lhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                    hl' h.left hls0))).hom
            else 0) =
            (Spider.strandObj K q n (k 0) .up ◁
              spiderTensorLadderE K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ s) ≫
            (Spider.strandObj K q n (k 0) .up ◁
              spiderTensorLadderF K q n
                (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ s) ⟨i, by omega⟩ r) ≫
            (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                spiderUpTensor K q n
                  (natWeightAddR (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ s)
                    ⟨i, by omega⟩ r) =
              Spider.strandObj K q n (k 0) .up ⊗ spiderUpTensor K q n l' by
                rw [natWeight_switch_lhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                  hl' hmid'.left hls0])).hom := by
          rw [dite_eq_left_of_eq_true (eq_true hmid'), MonoidalCategory.whiskerLeft_comp,
            MonoidalCategory.whiskerLeft_comp,
            whiskerLeft_eqToIso_cons (k 0)
              (natWeight_switch_lhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                hl' hmid'.left hls0)]
        exact hstep.symm
      · rw [dite_eq_right_of_eq_false (eq_false hmid)]
        have hmid' : ¬ (s ≤ k (⟨i, by omega⟩ : Fin (m + 1)).succ ∧
            k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ + s ≤ n) := hmid
        rw [dite_eq_right_of_eq_false (eq_false hmid'), MonoidalPreadditive.whiskerLeft_zero]
        rfl
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t ≤ min r s ∧ r - t ≤ k ⟨i + 1 + 1, by omega⟩ ∧
          k ⟨i + 1, by omega⟩ + (r - t) ≤ n
      · have ht' : t ≤ min r s ∧ r - t ≤ k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ ∧
            k (⟨i, by omega⟩ : Fin (m + 1)).succ + (r - t) ≤ n := ht
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        have hstep : Spider.strandObj K q n (k 0) .up ◁
            (if h : t ≤ min r s ∧
                r - t ≤ k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨i, by omega⟩ : Fin (m + 1)).succ + (r - t) ≤ n then
              qBinom q ((k (⟨i, by omega⟩ : Fin (m + 1)).succ : ℤ) -
                  k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ + r - s) t •
                (spiderTensorLadderF K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ (r - t) ≫
                  spiderTensorLadderE K q n
                    (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ (r - t))
                    ⟨i, by omega⟩ (s - t) ≫
                  (eqToIso (congrArg (spiderUpTensor K q n)
                    (natWeight_switch_rhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                      hl' ⟨h.left, h.right.left⟩ hkr0 hls0))).hom)
            else 0) =
            qBinom q ((k (⟨i, by omega⟩ : Fin (m + 1)).succ : ℤ) -
                k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ + r - s) t •
              ((Spider.strandObj K q n (k 0) .up ◁
                spiderTensorLadderF K q n (fun j ↦ k j.succ) ⟨i, by omega⟩ (r - t)) ≫
              (Spider.strandObj K q n (k 0) .up ◁
                spiderTensorLadderE K q n
                  (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ (r - t))
                  ⟨i, by omega⟩ (s - t)) ≫
              (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                  spiderUpTensor K q n
                    (natWeightSubR (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ (r - t))
                      ⟨i, by omega⟩ (s - t)) =
                Spider.strandObj K q n (k 0) .up ⊗ spiderUpTensor K q n l' by
                  rw [natWeight_switch_rhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                    hl' ⟨ht'.left, ht'.right.left⟩ hkr0 hls0])).hom) := by
          rw [dite_eq_left_of_eq_true (eq_true ht'), MonoidalLinear.whiskerLeft_smul,
            MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
            whiskerLeft_eqToIso_cons (k 0)
              (natWeight_switch_rhs_eq (k := fun j ↦ k j.succ) (l := l') (p := ⟨i, by omega⟩)
                hl' ⟨ht'.left, ht'.right.left⟩ hkr0 hls0)]
        exact hstep
      · have ht' : ¬ (t ≤ min r s ∧ r - t ≤ k (⟨i + 1, by omega⟩ : Fin (m + 1)).succ ∧
            k (⟨i, by omega⟩ : Fin (m + 1)).succ + (r - t) ≤ n) := ht
        rw [dite_eq_right_of_eq_false (eq_false ht'), dite_eq_right_of_eq_false (eq_false ht),
          MonoidalPreadditive.whiskerLeft_zero]
        rfl

end SpiderTensorLadders

end Papers.arxiv_1210_6437

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Cardona, Arnau Mir, Francesc
   Rossello, "The expected value under the Yule model of the squared path-difference distance",
   arXiv:1203.2503 (v1), https://arxiv.org/abs/1203.2503v1. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Number Identities for the Yule Path-Difference Expectation

This module formalizes the six harmonic number summation identities of Lemma `lem:sumharm`
from Cardona, Mir, and Rosselló (`arXiv:1203.2503v1`, Appendix), over both `ℚ` and `ℝ`,
using Mathlib's `harmonic : ℕ → ℚ`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1203_2503

/-- The `n`-th second-order harmonic number `H_n^{(2)} = ∑_{i=1}^n 1 / i^2`. -/
@[expose] def harmonicSq (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, ((i + 1 : ℚ) ^ 2)⁻¹

theorem harmonicSq_def :
    harmonicSq = fun n ↦ ∑ i ∈ Finset.range n, ((i + 1 : ℚ) ^ 2)⁻¹ :=
  rfl

@[simp]
theorem harmonicSq_zero : harmonicSq 0 = 0 :=
  rfl

@[simp]
theorem harmonicSq_succ (n : ℕ) :
    harmonicSq (n + 1) = harmonicSq n + ((n + 1 : ℚ) ^ 2)⁻¹ :=
  Finset.sum_range_succ ..

/-- The `n`-th harmonic number cast to `ℝ`. -/
@[expose] def harmonicReal (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

theorem harmonicReal_def : harmonicReal = fun n ↦ (harmonic n : ℝ) :=
  rfl

@[simp]
theorem harmonicReal_apply (n : ℕ) : harmonicReal n = (harmonic n : ℝ) :=
  rfl

theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + ((n + 1 : ℝ))⁻¹ := by
  simp

/-- The `n`-th second-order harmonic number `H_n^{(2)}` cast to `ℝ`. -/
@[expose] def harmonicSqReal (n : ℕ) : ℝ :=
  (harmonicSq n : ℝ)

theorem harmonicSqReal_def : harmonicSqReal = fun n ↦ (harmonicSq n : ℝ) :=
  rfl

@[simp]
theorem harmonicSqReal_apply (n : ℕ) : harmonicSqReal n = (harmonicSq n : ℝ) :=
  rfl

theorem harmonicSqReal_zero : harmonicSqReal 0 = 0 := by
  simp

theorem harmonicSqReal_succ (n : ℕ) :
    harmonicSqReal (n + 1) = harmonicSqReal n + ((n + 1 : ℝ) ^ 2)⁻¹ := by
  simp [harmonicSqReal_apply, harmonicSq_succ]

/-! ### Private Combinatorial and Telescoping Helpers -/

private lemma sum_Icc_one_succ (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = (∑ k ∈ Finset.Icc 1 m, f k) + f (m + 1) := by
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert hnot, add_comm]

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ j ∈ Finset.Icc 1 n, ((j : ℚ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, ih, sum_Icc_one_succ]

private lemma harmonic_sq_diff_succ (k : ℕ) :
    (harmonic (k + 1) ^ 2 - harmonicSq (k + 1)) - (harmonic k ^ 2 - harmonicSq k) =
      2 * harmonic k / ((k : ℚ) + 1) := by
  simp only [harmonic_succ, harmonicSq_succ]
  push_cast
  field_simp
  ring

private lemma abel_sum_Icc_one {n : ℕ} (hn : 2 ≤ n) (a b : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (a (k + 1) - a k) * b k =
      a n * b n - a 1 * b 1 - ∑ k ∈ Finset.Icc 1 (n - 1), a (k + 1) * (b (k + 1) - b k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ n hn ih =>
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hsub2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub1, ← hsub2, sum_Icc_one_succ, sum_Icc_one_succ, hsub2, ih]
    ring

private lemma sum_Icc_reflect_inv (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 (s - 1), ((s - j : ℕ) : ℚ)⁻¹ =
      ∑ j ∈ Finset.Icc 1 (s - 1), ((j : ℚ))⁻¹ := by
  refine Finset.sum_nbij' (fun j ↦ s - j) (fun j ↦ s - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro _ _
    rfl

/-! ### Lemma `lem:sumharm` over `ℚ` -/

/-- Identity (1) of Lemma `lem:sumharm`: `∑_{k=1}^{n-1} H_k = n (H_n - 1)` for `n ≥ 2`. -/
theorem sum_harmonic_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), harmonic k = (n : ℚ) * (harmonic n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, harmonic_succ, harmonic_zero]
    norm_num
  | succ n hn ih =>
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hsub2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub1, ← hsub2, sum_Icc_one_succ, hsub2, ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- Identity (2) of Lemma `lem:sumharm`: `∑_{k=1}^{n-1} k H_k = (1/4) n (n - 1) (2 H_n - 1)`. -/
theorem sum_mul_harmonic_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k =
      (1 / 4 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * (2 * harmonic n - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, harmonic_succ, harmonic_zero]
    norm_num
  | succ n hn ih =>
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hsub2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub1, ← hsub2, sum_Icc_one_succ, hsub2, ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- Identity (3) of Lemma `lem:sumharm`:
`∑_{k=1}^{n-1} H_k / (k + 1) = (1/2) (H_n^2 - H_n^{(2)})` for `n ≥ 2`. -/
theorem sum_harmonic_div_succ_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), harmonic k / ((k : ℚ) + 1) =
      (1 / 2 : ℚ) * (harmonic n ^ 2 - harmonicSq n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, harmonic_succ, harmonic_zero,
      harmonicSq_succ, harmonicSq_zero]
    norm_num
  | succ n hn ih =>
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hsub2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub1, ← hsub2, sum_Icc_one_succ, hsub2, ih]
    have hdiff := harmonic_sq_diff_succ n
    have hdiv2 : 2 * harmonic n / ((n : ℚ) + 1) = 2 * (harmonic n / ((n : ℚ) + 1)) := by ring
    linarith

private lemma sum_harmonic_div_sub_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, harmonic k / ((n + 1 - k : ℕ) : ℚ) =
      harmonic (n + 1) ^ 2 - harmonicSq (n + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hLHS :
        ∑ k ∈ Finset.Icc 1 n, harmonic k / ((n + 1 - k : ℕ) : ℚ) =
          ∑ p ∈ (Finset.Icc 1 n).sigma (fun k ↦ Finset.Icc 1 k),
            (((p.2 : ℚ)) * ((n + 1 - p.1 : ℕ) : ℚ))⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [harmonic_eq_sum_Icc, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    have hRHS :
        ∑ s ∈ Finset.Icc 2 (n + 1), 2 * harmonic (s - 1) / (s : ℚ) =
          ∑ q ∈ (Finset.Icc 2 (n + 1)).sigma (fun s ↦ Finset.Icc 1 (s - 1)),
            (((q.2 : ℚ)) * ((q.1 - q.2 : ℕ) : ℚ))⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Finset.mem_Icc] at hs
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsplit :
          ∑ j ∈ Finset.Icc 1 (s - 1), (((j : ℚ)) * ((s - j : ℕ) : ℚ))⁻¹ =
            (s : ℚ)⁻¹ *
              ((∑ j ∈ Finset.Icc 1 (s - 1), ((j : ℚ))⁻¹) +
                ∑ j ∈ Finset.Icc 1 (s - 1), ((s - j : ℕ) : ℚ)⁻¹) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsj0 : ((s - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hs_eq : ((s - j : ℕ) : ℚ) + (j : ℚ) = (s : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ s)
        field_simp
        linarith
      rw [hsplit, sum_Icc_reflect_inv, ← harmonic_eq_sum_Icc]
      field_simp
      ring
    have hbij :
        ∑ p ∈ (Finset.Icc 1 n).sigma (fun k ↦ Finset.Icc 1 k),
          (((p.2 : ℚ)) * ((n + 1 - p.1 : ℕ) : ℚ))⁻¹ =
        ∑ q ∈ (Finset.Icc 2 (n + 1)).sigma (fun s ↦ Finset.Icc 1 (s - 1)),
          (((q.2 : ℚ)) * ((q.1 - q.2 : ℕ) : ℚ))⁻¹ := by
      refine Finset.sum_nbij'
        (fun p ↦ ⟨p.2 + (n + 1 - p.1), p.2⟩)
        (fun q ↦ ⟨q.2 + (n + 1 - q.1), q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
        omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hsub : p.2 + (n + 1 - p.1) - p.2 = n + 1 - p.1 := by omega
        simp [hsub]
    have hshift :
        ∑ s ∈ Finset.Icc 2 (n + 1), 2 * harmonic (s - 1) / (s : ℚ) =
          2 * ∑ k ∈ Finset.Icc 1 n, harmonic k / ((k : ℚ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun s ↦ s - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_Icc] at hs ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        omega
      · intro k _
        simp
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        have hs_eq : ((s - 1 : ℕ) : ℚ) + 1 = (s : ℚ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s)
        rw [hs_eq]
        ring
    rw [hLHS, hbij, ← hRHS, hshift]
    have h3 := sum_harmonic_div_succ_Icc (n := n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h3
    linarith

/-- Identity (4) of Lemma `lem:sumharm`:
`∑_{k=1}^{n-1} k H_k H_{n-k} = C(n+1, 2) (H_{n+1}^2 - H_{n+1}^{(2)} - 2 H_{n+1} + 2)`. -/
theorem sum_mul_harmonic_mul_harmonic_sub {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k * harmonic (n - k) =
      ((Nat.choose (n + 1) 2 : ℚ)) *
        (harmonic (n + 1) ^ 2 - harmonicSq (n + 1) - 2 * harmonic (n + 1) + 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hc3 : (Nat.choose 3 2 : ℚ) = 3 := by norm_num
    rw [hc3]
    simp only [harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
    norm_num
  | succ n hn ih =>
    have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hsub2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub1, ← hsub2, sum_Icc_one_succ, hsub2]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k * harmonic (n + 1 - k) =
          (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k * harmonic (n - k)) +
            ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k / ((n + 1 - k : ℕ) : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hnk : n + 1 - k = (n - k) + 1 := by omega
      rw [hnk, harmonic_succ]
      push_cast
      ring
    have htail :
        (∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k / ((n + 1 - k : ℕ) : ℚ)) +
          (n : ℚ) * harmonic n * harmonic (n + 1 - n) =
            ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * harmonic k / ((n + 1 - k : ℕ) : ℚ) := by
      rw [← hsub2, sum_Icc_one_succ, hsub2]
      have hnn : n + 1 - n = 1 := by omega
      rw [hnn]
      simp only [harmonic_succ, harmonic_zero]
      push_cast
      ring
    have hnum :
        ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * harmonic k / ((n + 1 - k : ℕ) : ℚ) =
          ((n : ℚ) + 1) * (∑ k ∈ Finset.Icc 1 n, harmonic k / ((n + 1 - k : ℕ) : ℚ)) -
            ∑ k ∈ Finset.Icc 1 n, harmonic k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hden0 : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden_eq : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        have hle : k ≤ n + 1 := by omega
        have hcast := Nat.cast_sub (R := ℚ) hle
        push_cast at hcast
        exact hcast
      rw [hden_eq] at hden0 ⊢
      field_simp
      ring
    have h1 := sum_harmonic_Icc (n := n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have hdiv := sum_harmonic_div_sub_Icc n
    have hc1 : (Nat.choose (n + 1) 2 : ℚ) = ((n : ℚ) + 1) * (n : ℚ) / 2 := by
      have hnat : Nat.choose (n + 1) 2 * 2 = (n + 1) * n := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
      have hq : (Nat.choose (n + 1) 2 : ℚ) * 2 = ((n : ℚ) + 1) * (n : ℚ) := by
        exact_mod_cast hnat
      linarith
    have hc2 : (Nat.choose (n + 1 + 1) 2 : ℚ) = ((n : ℚ) + 2) * ((n : ℚ) + 1) / 2 := by
      have hnat : Nat.choose (n + 1 + 1) 2 * 2 = (n + 1 + 1) * (n + 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1 + 1)).two_dvd
      have hq : (Nat.choose (n + 1 + 1) 2 : ℚ) * 2 = ((n : ℚ) + 2) * ((n : ℚ) + 1) := by
        exact_mod_cast hnat
      linarith
    rw [hsplit, add_assoc, htail, hnum, hdiv, h1, ih, hc1, hc2]
    have hstep_h : harmonic (n + 1 + 1) = harmonic (n + 1) + ((n : ℚ) + 2)⁻¹ := by
      rw [harmonic_succ]
      push_cast
      ring
    have hstep_h2 : harmonicSq (n + 1 + 1) = harmonicSq (n + 1) + (((n : ℚ) + 2) ^ 2)⁻¹ := by
      rw [harmonicSq_succ]
      push_cast
      ring
    rw [hstep_h, hstep_h2]
    have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Identity (5) of Lemma `lem:sumharm`:
`∑_{k=1}^{n-1} (H_k^2 - H_k^{(2)}) = n (H_n^2 - H_n^{(2)}) - 2 n (H_n - 1)` for `n ≥ 2`. -/
theorem sum_harmonic_sq_sub_harmonicSq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (harmonic k ^ 2 - harmonicSq k) =
      (n : ℚ) * (harmonic n ^ 2 - harmonicSq n) - 2 * (n : ℚ) * (harmonic n - 1) := by
  have habel := abel_sum_Icc_one hn
    (fun k ↦ (k : ℚ))
    (fun k ↦ harmonic k ^ 2 - harmonicSq k)
  have hleft :
      ∑ k ∈ Finset.Icc 1 (n - 1), ((k + 1 : ℕ) - (k : ℚ)) * (harmonic k ^ 2 - harmonicSq k) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (harmonic k ^ 2 - harmonicSq k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hright :
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((k + 1 : ℕ) : ℚ) *
          ((harmonic (k + 1) ^ 2 - harmonicSq (k + 1)) - (harmonic k ^ 2 - harmonicSq k)) =
        2 * ∑ k ∈ Finset.Icc 1 (n - 1), harmonic k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonic_sq_diff_succ]
    push_cast
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hb1 : harmonic 1 ^ 2 - harmonicSq 1 = 0 := by
    simp only [harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
    norm_num
  rw [hleft, hright, hb1, sum_harmonic_Icc hn] at habel
  linarith

/-- Identity (6) of Lemma `lem:sumharm`:
`∑_{k=1}^{n-1} k (H_k^2 - H_k^{(2)}) = C(n, 2) (H_n^2 - H_n^{(2)}) - (1/4) n (n - 1) (2 H_n - 1)`.
-/
theorem sum_mul_harmonic_sq_sub_harmonicSq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * (harmonic k ^ 2 - harmonicSq k) =
      ((Nat.choose n 2 : ℚ)) * (harmonic n ^ 2 - harmonicSq n) -
        (1 / 4 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) * (2 * harmonic n - 1) := by
  have habel := abel_sum_Icc_one hn
    (fun k ↦ (Nat.choose k 2 : ℚ))
    (fun k ↦ harmonic k ^ 2 - harmonicSq k)
  have hleft :
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ((Nat.choose (k + 1) 2 : ℚ) - (Nat.choose k 2 : ℚ)) *
          (harmonic k ^ 2 - harmonicSq k) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * (harmonic k ^ 2 - harmonicSq k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : (Nat.choose (k + 1) 2 : ℚ) - (Nat.choose k 2 : ℚ) = (k : ℚ) := by
      have hnat : Nat.choose (k + 1) 2 = k + Nat.choose k 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      have hq : (Nat.choose (k + 1) 2 : ℚ) = (k : ℚ) + (Nat.choose k 2 : ℚ) := by
        exact_mod_cast hnat
      linarith
    rw [hch]
  have hright :
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (Nat.choose (k + 1) 2 : ℚ) *
          ((harmonic (k + 1) ^ 2 - harmonicSq (k + 1)) - (harmonic k ^ 2 - harmonicSq k)) =
        ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℚ) * harmonic k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonic_sq_diff_succ]
    have hc : (Nat.choose (k + 1) 2 : ℚ) = ((k : ℚ) + 1) * (k : ℚ) / 2 := by
      have hnat : Nat.choose (k + 1) 2 * 2 = (k + 1) * k := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 1)).two_dvd
      have hq : (Nat.choose (k + 1) 2 : ℚ) * 2 = ((k : ℚ) + 1) * (k : ℚ) := by
        exact_mod_cast hnat
      linarith
    rw [hc]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hc1 : (Nat.choose 1 2 : ℚ) = 0 := by norm_num
  rw [hleft, hright, hc1, sum_mul_harmonic_Icc hn] at habel
  linarith

/-! ### `ℝ`-Cast Corollaries of Lemma `lem:sumharm` -/

private lemma ratCast_sum_Icc (f : ℕ → ℚ) (a b : ℕ) :
    ((∑ k ∈ Finset.Icc a b, f k : ℚ) : ℝ) = ∑ k ∈ Finset.Icc a b, (f k : ℝ) :=
  map_sum (Rat.castHom ℝ) f (Finset.Icc a b)

/-- `ℝ`-cast version of Identity (1) of Lemma `lem:sumharm`. -/
theorem sum_harmonicReal_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), harmonicReal k = (n : ℝ) * (harmonicReal n - 1) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_harmonic_Icc hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal] using h

/-- `ℝ`-cast version of Identity (2) of Lemma `lem:sumharm`. -/
theorem sum_mul_harmonicReal_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) * harmonicReal k =
      (1 / 4 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (2 * harmonicReal n - 1) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_mul_harmonic_Icc hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal] using h

/-- `ℝ`-cast version of Identity (3) of Lemma `lem:sumharm`. -/
theorem sum_harmonicReal_div_succ_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), harmonicReal k / ((k : ℝ) + 1) =
      (1 / 2 : ℝ) * (harmonicReal n ^ 2 - harmonicSqReal n) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_harmonic_div_succ_Icc hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal, harmonicSqReal] using h

/-- `ℝ`-cast version of Identity (4) of Lemma `lem:sumharm`. -/
theorem sum_mul_harmonicReal_mul_harmonicReal_sub {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) * harmonicReal k * harmonicReal (n - k) =
      ((Nat.choose (n + 1) 2 : ℝ)) *
        (harmonicReal (n + 1) ^ 2 - harmonicSqReal (n + 1) - 2 * harmonicReal (n + 1) + 2) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_mul_harmonic_mul_harmonic_sub hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal, harmonicSqReal] using h

/-- `ℝ`-cast version of Identity (5) of Lemma `lem:sumharm`. -/
theorem sum_harmonicReal_sq_sub_harmonicSqReal {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (harmonicReal k ^ 2 - harmonicSqReal k) =
      (n : ℝ) * (harmonicReal n ^ 2 - harmonicSqReal n) - 2 * (n : ℝ) * (harmonicReal n - 1) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_harmonic_sq_sub_harmonicSq hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal, harmonicSqReal] using h

/-- `ℝ`-cast version of Identity (6) of Lemma `lem:sumharm`. -/
theorem sum_mul_harmonicReal_sq_sub_harmonicSqReal {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ) * (harmonicReal k ^ 2 - harmonicSqReal k) =
      ((Nat.choose n 2 : ℝ)) * (harmonicReal n ^ 2 - harmonicSqReal n) -
        (1 / 4 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (2 * harmonicReal n - 1) := by
  have h := congrArg (Rat.cast (K := ℝ)) (sum_mul_harmonic_sq_sub_harmonicSq hn)
  rw [ratCast_sum_Icc] at h
  simpa [harmonicReal, harmonicSqReal] using h

end Papers.arxiv_1203_2503

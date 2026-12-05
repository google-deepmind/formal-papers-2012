/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Jong Jin Seo,
   "Explicit Formulas involving q-Euler Numbers and Polynomials", arXiv:1203.6399 (v1),
   https://arxiv.org/abs/1203.6399, DOI: https://doi.org/10.1155/2012/298531. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1203_6399.GeneratingFunction
public import Papers.arxiv_1203_6399.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parity-Split Identities, Theorem 2, and Theorem 3 for Kim's $q$-Euler Polynomials

This module formalizes the second half of Section 2 (`ON KIM'S q-EULER NUMBERS AND POLYNOMIALS`)
of Serkan Aracı, Mehmet Acikgoz, and Jong Jin Seo, *Explicit Formulas involving $q$-Euler
Numbers and Polynomials* (`arXiv:1203.6399v1`):
- the symmetric specialization $m = k$ of Eq. (2.8) and its even/odd parity
  decomposition (Eq. (2.12)):
  $$[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j} \widetilde{E}_{2k-2j,q}(X) +
    (q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1} \widetilde{E}_{2k-2j-1,q}(X) =
    [2]_q X^k (X - 1)^k;$$
- Theorem 2 (Eq. (2.13)) obtained by integrating Eq. (2.12) over $[0, 1]$;
- the odd-shift decomposition (Eq. (2.14)) and the repaired Theorem 3
  (Eq. (2.15)), together with a counterexample demonstrating why the printed version of
  Theorem 3 requires both the upper limit $\lfloor (k + 1) / 2 \rfloor$ in its second sum and the
  index $2k - 2j - 1$ in its third sum.

## Main declarations

- `sum_choose_mul_qEulerPoly_self`, `qInt_two_mul_sum_even_add_odd_qEulerPoly`: symmetric
  $m = k$ identity and even/odd split (Eq. (2.12)).
- `theorem2_sum_even_odd_div`: Theorem 2 (Eq. (2.13)).
- `qEulerPoly_odd_parity_decomp`, `theorem3_qEulerPoly_parity_identity`,
  `theorem3_qEulerPoly_parity_identity_eval`: repaired Theorem 3 (Eq. (2.15)).
- `theorem3_printed_counterexample`: counterexample showing that the literal printed statement of
  Theorem 3 does not hold at $k = 1, q = 2, x = 0$.

## Source correspondence

- `main.tex` (Section 2, lines 427–513):
  - Unnumbered $m = k$ identity (lines 428–432): `sum_choose_mul_qEulerPoly_self`.
  - Eq. (2.12) (lines 436–440): `qInt_two_mul_sum_even_add_odd_qEulerPoly`.
  - Theorem 2 (Eq. (2.13), lines 456–466): `theorem2_sum_even_odd_div`.
  - Eq. (2.14) (lines 470–490): `qEulerPoly_odd_parity_decomp`.
  - Theorem 3 (Eq. (2.15), lines 495–512): `theorem3_qEulerPoly_parity_identity`,
    `theorem3_qEulerPoly_parity_identity_eval`, and `theorem3_printed_counterexample`.

## Formalization notes

- In `main.tex`, Eq. (2.14) and Theorem 3 (Eq. (2.15), lines 484
  and 505) print the upper summation limit of
  $\sum_{j=1}^{\dots} \binom{k}{2j-1} \widetilde{E}_{2k+1-2j,q}(x)$ as $\lfloor k/2 \rfloor$ rather
  than $\lfloor (k+1)/2 \rfloor$ (omitting the $j = (k+1)/2$ term $\widetilde{E}_{k,q}(x)$ for odd
  $k$), and lines 481, 488, and 509 print $\widetilde{E}_{2k-2j+1}(x)$ instead of
  $\widetilde{E}_{2k-2j-1,q}(x)$. `theorem3_printed_counterexample` verifies that the literal
  printed formula does not hold at $k = 1, q = 2, x = 0$, and `theorem3_qEulerPoly_parity_identity`
  proves the repaired identity. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1203_6399

open Finset
open PaperLib
open scoped Polynomial

/-! ### 1. Symmetric $m = k$ identity and parity split (Eq. (2.12)) -/

section ParitySplit

variable {K : Type*} [Field K]

private lemma sum_range_succ_choose_split {M : Type*} [AddCommMonoid M] [Module K M]
    (k : ℕ) (fEven fOdd : ℕ → M) :
    (∑ r ∈ Finset.range (k + 1),
        (k.choose r : K) • (if Even r then fEven r else fOdd r)) =
      (∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : K) • fEven (2 * j)) +
        ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j + 1) : K) • fOdd (2 * j + 1) := by
  let S₁ : Finset ℕ := (Finset.range (k / 2 + 1)).image (fun j ↦ 2 * j)
  let S₂ : Finset ℕ :=
    ((Finset.range (k / 2 + 1)).filter (fun j ↦ 2 * j + 1 ≤ k)).image (fun j ↦ 2 * j + 1)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    omega
  have hunion : S₁ ∪ S₂ = Finset.range (k + 1) := by
    ext r
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨_, hle⟩, rfl⟩) <;> omega
    · intro hr
      rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; exact ⟨j, by omega, by ring⟩
      · right; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [even_two_mul, ↓reduceIte]
  · rw [Finset.sum_image (fun a _ b _ h ↦ by omega),
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (k / 2 + 1)) (fun j ↦ 2 * j + 1 ≤ k)]
    have hzero :
        (∑ j ∈ (Finset.range (k / 2 + 1)).filter (fun j ↦ ¬ 2 * j + 1 ≤ k),
            (k.choose (2 * j + 1) : K) • fOdd (2 * j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hgt : k < 2 * j + 1 := not_le.mp (Finset.mem_filter.mp hj).2
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]

/-- Symmetric $m = k$ specialization of Eq. (2.8) (`main.tex:428-432`):
$$\sum_{j=0}^k \left[ q \binom{k}{j} + (-1)^j \binom{k}{j} \right] \widetilde{E}_{2k-j,q}(X) =
[2]_q X^k (X - 1)^k.$$ -/
theorem sum_choose_mul_qEulerPoly_self {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * (k.choose j : K)) •
        qEulerPoly q (2 * k - j) =
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k * (Polynomial.X - 1) ^ k := by
  have h := sum_max_choose_mul_qEulerPoly hq0 hq1 k k
  have hmax : max k k = k := max_self k
  have h2k : k + k = 2 * k := (two_mul k).symm
  simpa only [hmax, h2k] using h

/-- Parity-split identity (Eq. (2.12), lines 436–440):
$$[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j} \widetilde{E}_{2k-2j,q}(X) +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1} \widetilde{E}_{2k-2j-1,q}(X) =
[2]_q X^k (X - 1)^k.$$ -/
theorem qInt_two_mul_sum_even_add_odd_qEulerPoly {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (k : ℕ) :
    Polynomial.C (QAnalogue.qInt q 2) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) • qEulerPoly q (2 * k - 2 * j) +
      Polynomial.C (q - 1) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j - 1) =
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k * (Polynomial.X - 1) ^ k := by
  have hself := sum_choose_mul_qEulerPoly_self hq0 hq1 k
  have hrewr :
      (∑ r ∈ Finset.range (k + 1),
          (q * (k.choose r : K) + (-1 : K) ^ r * (k.choose r : K)) •
            qEulerPoly q (2 * k - r)) =
        ∑ r ∈ Finset.range (k + 1),
          (k.choose r : K) •
            (if Even r then Polynomial.C (QAnalogue.qInt q 2) * qEulerPoly q (2 * k - r)
             else Polynomial.C (q - 1) * qEulerPoly q (2 * k - r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, ← Polynomial.smul_eq_C_mul,
      ← Polynomial.smul_eq_C_mul]
    split_ifs with heven
    · rw [heven.neg_one_pow, smul_smul]
      congr 1
      ring
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp heven
      rw [Odd.neg_one_pow ⟨j, rfl⟩, smul_smul]
      congr 1
      ring
  rw [hrewr, sum_range_succ_choose_split] at hself
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, Finset.smul_sum, Finset.smul_sum]
  refine Eq.trans ?_ hself
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [← Polynomial.smul_eq_C_mul, smul_comm]
  · rw [← Polynomial.smul_eq_C_mul, smul_comm, Nat.sub_sub]

end ParitySplit

/-! ### 2. Theorem 2 (Eq. (2.13)) -/

section Theorem2

variable {K : Type*} [Field K] [CharZero K]

/-- **Theorem 2** (Eq. (2.13), `main.tex:456-466`): for all $k \in \mathbb{N}$ and
$q \neq 0$ with $1 + q \neq 0$ in a field $K$ of characteristic zero,
$$[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j}
\frac{\widetilde{E}_{2k-2j+1,q}}{2k - 2j + 1} +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1}
\frac{\widetilde{E}_{2k-2j,q}}{2k - 2j} =
\frac{q (-1)^{k+1}}{(2k + 1) \binom{2k}{k}}.$$ -/
theorem theorem2_sum_even_odd_div {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k : ℕ) :
    QAnalogue.qInt q 2 *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) *
            (qEulerNumber q (2 * k - 2 * j + 1) / ((2 * k - 2 * j + 1 : ℕ) : K)) +
      (q - 1) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            (qEulerNumber q (2 * k - 2 * j) / ((2 * k - 2 * j : ℕ) : K)) =
      q * ((-1 : K) ^ (k + 1) / (((2 * k + 1) * (2 * k).choose k : ℕ) : K)) := by
  have h103 := qInt_two_mul_sum_even_add_odd_qEulerPoly hq0 hq1 k
  have hrhs_poly : (Polynomial.X - 1 : K[X]) ^ k = (-1 : K) ^ k • (1 - Polynomial.X) ^ k := by
    have hneg : (Polynomial.X - 1 : K[X]) = (-1 : K) • (1 - Polynomial.X) := by
      rw [neg_one_smul, neg_sub]
    rw [hneg, smul_pow]
  rw [hrhs_poly] at h103
  conv_lhs at h103 => rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul]
  conv_rhs at h103 => rw [Polynomial.smul_eq_C_mul]
  have hantideriv := congr_arg Polynomial.antiderivLinearMap h103
  rw [map_add, map_smul, map_smul, map_sum, map_sum] at hantideriv
  simp only [Polynomial.antiderivLinearMap_apply] at hantideriv
  have he1 := congr_arg (Polynomial.eval 1) hantideriv
  have he0 := congr_arg (Polynomial.eval 0) hantideriv
  have hdiff := congr_arg₂ (· - ·) he1 he0
  simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_finsetSum,
    Polynomial.antideriv_smul, smul_eq_mul] at hdiff
  have hrhs_rearr :
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k *
          (Polynomial.C ((-1 : K) ^ k) * (1 - Polynomial.X) ^ k) =
        (QAnalogue.qInt q 2 * (-1 : K) ^ k) •
          ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ k) := by
    rw [Polynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hrhs_rearr, Polynomial.antideriv_smul, Polynomial.eval_smul, Polynomial.eval_smul,
    smul_eq_mul, smul_eq_mul, ← mul_sub, antideriv_X_pow_mul_one_sub_pow_eval_sub k k] at hdiff
  have hlhs_even :
      (∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) *
            (Polynomial.antideriv (qEulerPoly q (2 * k - 2 * j))).eval 1) -
        (∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) *
            (Polynomial.antideriv (qEulerPoly q (2 * k - 2 * j))).eval 0) =
      -QAnalogue.qInt q⁻¹ 2 *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) *
            (qEulerNumber q (2 * k - 2 * j + 1) / ((2 * k - 2 * j + 1 : ℕ) : K)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, antideriv_qEulerPoly_eval_sub hq0 hq1]
    ring
  have hlhs_odd :
      (∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            (Polynomial.antideriv (qEulerPoly q (2 * k - 2 * j - 1))).eval 1) -
        (∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            (Polynomial.antideriv (qEulerPoly q (2 * k - 2 * j - 1))).eval 0) =
      -QAnalogue.qInt q⁻¹ 2 *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            (qEulerNumber q (2 * k - 2 * j) / ((2 * k - 2 * j : ℕ) : K)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hjk : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : 2 * k - 2 * j - 1 + 1 = 2 * k - 2 * j := by omega
      rw [← mul_sub, antideriv_qEulerPoly_eval_sub hq0 hq1, hsub1]
      ring
  have hrel :
      -QAnalogue.qInt q⁻¹ 2 *
          (QAnalogue.qInt q 2 *
              ∑ j ∈ Finset.range (k / 2 + 1),
                (k.choose (2 * j) : K) *
                  (qEulerNumber q (2 * k - 2 * j + 1) / ((2 * k - 2 * j + 1 : ℕ) : K)) +
            (q - 1) *
              ∑ j ∈ Finset.range (k / 2 + 1),
                (k.choose (2 * j + 1) : K) *
                  (qEulerNumber q (2 * k - 2 * j) / ((2 * k - 2 * j : ℕ) : K))) =
        QAnalogue.qInt q 2 * (-1 : K) ^ k *
          (((k + k + 1) * (k + k).choose k : ℕ) : K)⁻¹ := by
    linear_combination hdiff - QAnalogue.qInt q 2 * hlhs_even - (q - 1) * hlhs_odd
  have hq2_inv : -QAnalogue.qInt q⁻¹ 2 = -(QAnalogue.qInt q 2 / q) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right, pow_one]
    field_simp [hq0]
    ring
  have hq2_ne : QAnalogue.qInt q 2 ≠ 0 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    intro h
    apply hq1
    linear_combination h
  have h2k : k + k = 2 * k := (two_mul k).symm
  have hden : (((2 * k + 1) * (2 * k).choose k : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.choose_pos (by omega)).ne')
  rw [hq2_inv, h2k] at hrel
  rw [pow_succ (-1 : K)]
  field_simp [hq0, hq2_ne, hden] at hrel ⊢
  linear_combination -hrel

end Theorem2

/-! ### 3. Odd-shift decomposition (Eq. (2.14)) and repaired Theorem 3 -/

section Theorem3

variable {K : Type*} [Field K]

/-- Parity decomposition of the $(k, k + 1)$ specialization of Eq. (2.8)
(Eq. (2.14), first two equalities, `main.tex:471-478`):
$$\sum_{j=0}^{k+1} \left[ q \binom{k}{j} + (-1)^j \binom{k+1}{j} \right]
\widetilde{E}_{2k+1-j,q}(X) =
[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j} \widetilde{E}_{2k+1-2j,q}(X) +
\sum_{j=1}^{\lfloor (k+1)/2 \rfloor} \binom{k}{2j-1} \widetilde{E}_{2k+1-2j,q}(X) +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1} \widetilde{E}_{2k-2j,q}(X) -
\sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j} \widetilde{E}_{2k-2j,q}(X).$$ -/
theorem qEulerPoly_odd_parity_decomp (q : K) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 2),
        (q * (k.choose j : K) + (-1 : K) ^ j * ((k + 1).choose j : K)) •
          qEulerPoly q (2 * k + 1 - j)) =
      Polynomial.C (QAnalogue.qInt q 2) *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j) +
        ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
          (k.choose (2 * j - 1) : K) • qEulerPoly q (2 * k + 1 - 2 * j) +
        Polynomial.C (q - 1) *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j) -
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) • qEulerPoly q (2 * k - 2 * j) := by
  let S₁ : Finset ℕ := (Finset.range ((k + 1) / 2 + 1)).image (fun j ↦ 2 * j)
  let S₂ : Finset ℕ :=
    ((Finset.range (k / 2 + 1)).filter (fun j ↦ 2 * j + 1 ≤ k + 1)).image (fun j ↦ 2 * j + 1)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
    omega
  have hunion : S₁ ∪ S₂ = Finset.range (k + 2) := by
    ext r
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, ⟨_, hle⟩, rfl⟩) <;> omega
    · intro hr
      rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; exact ⟨j, by omega, by ring⟩
      · right; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ by omega),
    Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_range_succ' _ ((k + 1) / 2)]
  have h0 :
      (q * (k.choose 0 : K) + (-1 : K) ^ (2 * 0) * ((k + 1).choose 0 : K)) •
          qEulerPoly q (2 * k + 1 - 0) =
        Polynomial.C (QAnalogue.qInt q 2) * ((k.choose 0 : K) • qEulerPoly q (2 * k + 1)) := by
    rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, ← Polynomial.smul_eq_C_mul,
      smul_smul]
    congr 1
    ring
  have heven_tail :
      (∑ j ∈ Finset.range ((k + 1) / 2),
          (q * (k.choose (2 * (j + 1)) : K) +
              (-1 : K) ^ (2 * (j + 1)) * ((k + 1).choose (2 * (j + 1)) : K)) •
            qEulerPoly q (2 * k + 1 - 2 * (j + 1))) =
        (Polynomial.C (QAnalogue.qInt q 2) *
            ∑ j ∈ Finset.Icc 1 (k / 2),
              (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j)) +
          ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
            (k.choose (2 * j - 1) : K) • qEulerPoly q (2 * k + 1 - 2 * j) := by
    have hreindex :
        (∑ j ∈ Finset.range ((k + 1) / 2),
            (q * (k.choose (2 * (j + 1)) : K) +
                (-1 : K) ^ (2 * (j + 1)) * ((k + 1).choose (2 * (j + 1)) : K)) •
              qEulerPoly q (2 * k + 1 - 2 * (j + 1))) =
          ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
            (q * (k.choose (2 * j) : K) +
                (-1 : K) ^ (2 * j) * ((k + 1).choose (2 * j) : K)) •
              qEulerPoly q (2 * k + 1 - 2 * j) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro a _ b _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [hreindex]
    have hsplit :
        (∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
            (q * (k.choose (2 * j) : K) +
                (-1 : K) ^ (2 * j) * ((k + 1).choose (2 * j) : K)) •
              qEulerPoly q (2 * k + 1 - 2 * j)) =
          (Polynomial.C (QAnalogue.qInt q 2) *
              ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
                (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j)) +
            ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
              (k.choose (2 * j - 1) : K) • qEulerPoly q (2 * k + 1 - 2 * j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      have hpascal : (k + 1).choose (2 * j) = k.choose (2 * j - 1) + k.choose (2 * j) := by
        conv_lhs => rw [h2j]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * j)]
      rw [hpascal, Nat.cast_add, (even_two_mul j).neg_one_pow, one_mul,
        QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, ← Polynomial.smul_eq_C_mul,
        smul_smul, ← add_smul]
      congr 1
      ring
    rw [hsplit]
    congr 2
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot ↦ ?_).symm
    have hgt : k < 2 * j := by
      simp only [Finset.mem_Icc] at hj hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_smul]
  have hodd :
      (∑ j ∈ (Finset.range (k / 2 + 1)).filter (fun j ↦ 2 * j + 1 ≤ k + 1),
          (q * (k.choose (2 * j + 1) : K) +
              (-1 : K) ^ (2 * j + 1) * ((k + 1).choose (2 * j + 1) : K)) •
            qEulerPoly q (2 * k + 1 - (2 * j + 1))) =
        Polynomial.C (q - 1) *
            ∑ j ∈ Finset.range (k / 2 + 1),
              (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j) -
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j) : K) • qEulerPoly q (2 * k - 2 * j) := by
    have hfilter_eq : (Finset.range (k / 2 + 1)).filter (fun j ↦ 2 * j + 1 ≤ k + 1) =
        Finset.range (k / 2 + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      omega
    rw [hfilter_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : 2 * k + 1 - (2 * j + 1) = 2 * k - 2 * j := by omega
    rw [hidx, Nat.choose_succ_succ k (2 * j), Nat.cast_add,
      Odd.neg_one_pow ⟨j, rfl⟩, ← Polynomial.smul_eq_C_mul, smul_smul, ← sub_smul]
    congr 1
    ring
  rw [h0, heven_tail, hodd,
    Finset.sum_range_succ' (fun j ↦ (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j))
      (k / 2),
    mul_add]
  have hIcc :
      (∑ j ∈ Finset.range (k / 2),
          (k.choose (2 * (j + 1)) : K) • qEulerPoly q (2 * k + 1 - 2 * (j + 1))) =
        ∑ j ∈ Finset.Icc 1 (k / 2),
          (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [← hIcc, Nat.sub_zero]
  abel

/-- **Theorem 3** (repaired, Eq. (2.15), `main.tex:495-512`): for all $k \in \mathbb{N}$
and $q \neq 0$ with $1 + q \neq 0$,
$$[2]_q \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j} \widetilde{E}_{2k+1-2j,q}(X) +
\sum_{j=1}^{\lfloor (k+1)/2 \rfloor} \binom{k}{2j-1} \widetilde{E}_{2k+1-2j,q}(X) +
(q - 1) \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k}{2j+1}
\left[ \widetilde{E}_{2k-2j,q}(X) + \frac{1}{1 + q} \widetilde{E}_{2k-2j-1,q}(X) \right] =
X^k (X - 1)^k ([2]_q X - q).$$ -/
theorem theorem3_qEulerPoly_parity_identity {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k : ℕ) :
    Polynomial.C (QAnalogue.qInt q 2) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) • qEulerPoly q (2 * k + 1 - 2 * j) +
      ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
        (k.choose (2 * j - 1) : K) • qEulerPoly q (2 * k + 1 - 2 * j) +
      Polynomial.C (q - 1) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) •
            (qEulerPoly q (2 * k - 2 * j) +
              Polynomial.C ((1 + q)⁻¹) * qEulerPoly q (2 * k - 2 * j - 1)) =
      Polynomial.X ^ k * (Polynomial.X - 1) ^ k *
        (Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X - Polynomial.C q) := by
  have h6 := sum_max_choose_mul_qEulerPoly hq0 hq1 k (k + 1)
  have hmax : max k (k + 1) = k + 1 := max_eq_right (Nat.le_succ k)
  have hidx : k + (k + 1) = 2 * k + 1 := by omega
  rw [hmax, hidx, qEulerPoly_odd_parity_decomp] at h6
  have h103 := qInt_two_mul_sum_even_add_odd_qEulerPoly hq0 hq1 k
  have hq2_eq : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hC103 := congr_arg (Polynomial.C ((1 + q)⁻¹) * ·) h103
  rw [mul_add, ← mul_assoc, ← map_mul, hq2_eq, inv_mul_cancel₀ hq1, map_one, one_mul,
    ← mul_assoc (Polynomial.C ((1 + q)⁻¹)), ← map_mul,
    ← mul_assoc (Polynomial.C ((1 + q)⁻¹)), ← mul_assoc (Polynomial.C ((1 + q)⁻¹)),
    ← map_mul, inv_mul_cancel₀ hq1, map_one, one_mul] at hC103
  have heven_elim :
      (∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) • qEulerPoly q (2 * k - 2 * j)) =
        Polynomial.X ^ k * (Polynomial.X - 1) ^ k -
          Polynomial.C ((1 + q)⁻¹ * (q - 1)) *
            ∑ j ∈ Finset.range (k / 2 + 1),
              (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j - 1) := by
    linear_combination hC103
  rw [heven_elim] at h6
  have hthird :
      Polynomial.C (q - 1) *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (k.choose (2 * j + 1) : K) •
              (qEulerPoly q (2 * k - 2 * j) +
                Polynomial.C ((1 + q)⁻¹) * qEulerPoly q (2 * k - 2 * j - 1)) =
        Polynomial.C (q - 1) *
            ∑ j ∈ Finset.range (k / 2 + 1),
              (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j) +
          Polynomial.C ((1 + q)⁻¹ * (q - 1)) *
            ∑ j ∈ Finset.range (k / 2 + 1),
              (k.choose (2 * j + 1) : K) • qEulerPoly q (2 * k - 2 * j - 1) := by
    simp only [smul_add, Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul,
      smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hthird]
  have hrhs_alg :
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k * (Polynomial.X - 1) ^ (k + 1) +
          Polynomial.X ^ k * (Polynomial.X - 1) ^ k =
        Polynomial.X ^ k * (Polynomial.X - 1) ^ k *
          (Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X - Polynomial.C q) := by
    rw [pow_succ (Polynomial.X - 1 : K[X]), hq2_eq, map_add, map_one]
    ring
  linear_combination h6 + hrhs_alg

/-- Pointwise evaluation of Theorem 3 at any $x \in K$. -/
theorem theorem3_qEulerPoly_parity_identity_eval {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : K) (k : ℕ) :
    QAnalogue.qInt q 2 *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : K) * (qEulerPoly q (2 * k + 1 - 2 * j)).eval x +
      ∑ j ∈ Finset.Icc 1 ((k + 1) / 2),
        (k.choose (2 * j - 1) : K) * (qEulerPoly q (2 * k + 1 - 2 * j)).eval x +
      (q - 1) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : K) *
            ((qEulerPoly q (2 * k - 2 * j)).eval x +
              (1 + q)⁻¹ * (qEulerPoly q (2 * k - 2 * j - 1)).eval x) =
      x ^ k * (x - 1) ^ k * (QAnalogue.qInt q 2 * x - q) := by
  have h := congr_arg (Polynomial.eval x) (theorem3_qEulerPoly_parity_identity hq0 hq1 k)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] at h
  exact h

end Theorem3

/-! ### 4. Counterexample for the literal printed statement of Theorem 3 -/

section Theorem3Erratum

/-- Concrete rational counterexample ($k = 1, q = 2, x = 0$) showing that the literal printed
statement of Theorem 3 (Eq. (2.15), with upper limit $\lfloor k/2 \rfloor$ in the
second sum and $\widetilde{E}_{2k-2j+1}(x)$ in the third sum) does not hold: the printed LHS
evaluates to $26 / 27$ whereas the RHS evaluates to $0$. -/
theorem theorem3_printed_counterexample :
    let q : ℚ := 2
    let x : ℚ := 0
    let k : ℕ := 1
    QAnalogue.qInt q 2 *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j) : ℚ) * (qEulerPoly q (2 * k + 1 - 2 * j)).eval x +
      ∑ j ∈ Finset.Icc 1 (k / 2),
        (k.choose (2 * j - 1) : ℚ) * (qEulerPoly q (2 * k + 1 - 2 * j)).eval x +
      (q - 1) *
        ∑ j ∈ Finset.range (k / 2 + 1),
          (k.choose (2 * j + 1) : ℚ) *
            ((qEulerPoly q (2 * k - 2 * j)).eval x +
              (1 + q)⁻¹ * (qEulerPoly q (2 * k - 2 * j + 1)).eval x) ≠
      x ^ k * (x - 1) ^ k * (QAnalogue.qInt q 2 * x - q) := by
  dsimp only
  simp only [Nat.reduceDiv, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.sub_zero,
    Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, add_zero,
    Nat.choose_one_right, qEulerPoly_eval_zero, pow_one, zero_sub, mul_neg, mul_one,
    QAnalogue.qInt_succ]
  have h1 : qEulerNumber (2 : ℚ) 1 = -2 / 3 := by
    rw [qEulerNumber_one (by norm_num) (by norm_num)]
    norm_num
  have h2 : qEulerNumber (2 : ℚ) 2 = 2 / 9 := by
    rw [qEulerNumber_def, PaperLib.frobeniusEuler_two_right (by norm_num)]
    norm_num
  have h3 : qEulerNumber (2 : ℚ) 3 = 2 / 9 := by
    rw [qEulerNumber_def, PaperLib.frobeniusEuler_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, PaperLib.frobeniusEuler_zero, mul_one,
      Nat.choose_one_right, PaperLib.frobeniusEuler_one_right]
    have hfe2 : PaperLib.frobeniusEuler (-(2 : ℚ)⁻¹) 2 = 2 / 9 := by
      rw [PaperLib.frobeniusEuler_two_right (by norm_num)]
      norm_num
    rw [hfe2]
    norm_num
  rw [h2, h3]
  norm_num

end Theorem3Erratum

end Papers.arxiv_1203_6399

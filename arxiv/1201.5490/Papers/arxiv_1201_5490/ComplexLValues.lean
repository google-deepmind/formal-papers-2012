/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.ComplexLFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Special Values of Complex $q$-Euler $L$-Functions at $s = -n$ and $s = 0$ (`arxiv-1201.5490`, §3)

This module proves the negative-integer and zero-point evaluations of the analytic continuation
`modifiedDirichletLFunctionC` for `w` on the closed unit disc (including $w \in T_p$) from Section 3
of Araci, Acikgoz, and Jolany (`arXiv:1201.5490v1`, Eq. (3.11) and Theorem 9).

## Main declarations

* `Papers.arxiv_1201_5490.modifiedPartialZetaC_neg_natCast_eq_eulerPolyC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_neg_natCast_eq`
* `Papers.arxiv_1201_5490.modifiedPartialZetaC_zero`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_zero_eq`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_zero_eq_range`

## Source correspondence

* Section 3, Theorem 8 / Eq. (3.7) (lines 1095–1114):
  `modifiedPartialZetaC_neg_natCast_eq_eulerPolyC`.
* Section 3, Eq. (3.11) (lines 1172–1175): `modifiedDirichletLFunctionC_neg_natCast_eq`.
* Section 3, Theorem 9 (lines 1181–1189): `modifiedPartialZetaC_zero`,
  `modifiedDirichletLFunctionC_zero_eq`, `modifiedDirichletLFunctionC_zero_eq_range`.
-/

public section

namespace Papers.arxiv_1201_5490

section SpecialValues

private lemma qInt_eq_div' {q : ℂ} (hq : 1 - q ≠ 0) (n : ℕ) :
    QAnalogue.qInt q n = (1 - q ^ n) / (1 - q) :=
  eq_div_of_mul_eq hq (by rw [mul_comm, QAnalogue.one_sub_mul_qInt])

private lemma sum_choose_binomial_shift' (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * u ^ l * (1 - u) ^ (n - l) *
      ∑ k ∈ Finset.range (l + 1), (l.choose k : ℂ) * a k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * u ^ k * a k := by
  have hext : ∀ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * u ^ l * (1 - u) ^ (n - l) *
      ∑ k ∈ Finset.range (l + 1), (l.choose k : ℂ) * a k = ∑ k ∈ Finset.range (n + 1),
        (n.choose l : ℂ) * u ^ l * (1 - u) ^ (n - l) * ((l.choose k : ℂ) * a k) := fun l hl ↦ by
    have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl_le)) fun k hk hkl ↦ by
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦
        hkl (Finset.mem_range.mpr (by omega))), Nat.cast_zero, zero_mul], Finset.mul_sum]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero fun l hl ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hl), Nat.cast_zero, zero_mul, mul_zero],
    zero_add]
  have hinner : ∑ j ∈ Finset.range (n - k + 1), (n.choose (k + j) : ℂ) * u ^ (k + j) *
      (1 - u) ^ (n - (k + j)) * (((k + j).choose k : ℂ) * a k) =
      ((n.choose k : ℂ) * u ^ k * a k) * ∑ j ∈ Finset.range (n - k + 1),
        u ^ j * (1 - u) ^ (n - k - j) * ((n - k).choose j : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n - k + 1 := Finset.mem_range.mp hj
    have hch : (n.choose (k + j) : ℂ) * ((k + j).choose k : ℂ) =
        (n.choose k : ℂ) * ((n - k).choose j : ℂ) := by
      exact_mod_cast (by
        have hcm := Nat.choose_mul (n := n) (Nat.le_add_right k j)
        simpa only [Nat.add_sub_cancel_left] using hcm)
    rw [show n - (k + j) = n - k - j by omega, pow_add u k j]
    linear_combination (u ^ k * a k * (u ^ j * (1 - u) ^ (n - k - j))) * hch
  rw [hinner, ← add_pow u (1 - u) (n - k), show u + (1 - u) = 1 by ring, one_pow, mul_one]

/-- Negative-integer evaluation of `modifiedPartialZetaC` for $0 < q_\alpha < 1$, $1 \le a$,
$0 < F$, and arbitrary $w \in \mathbb{C}$ (including $w \in T_p$):
$$\widetilde{\boldsymbol{H}}_q^{(\alpha)}(-n, a, w \mid F) =
  \frac{[2]_q}{[2]_{q^F}} (-1)^a w^a [F]_{q^\alpha}^n
  \boldsymbol{E}_{n, q^F}^{(\alpha, w^F)}\!\left(\frac{a}{F}\right).$$ -/
theorem modifiedPartialZetaC_neg_natCast_eq_eulerPolyC {F a : ℕ} (hF : 0 < F) (ha1 : 1 ≤ a)
    (q w : ℂ) {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1) (n : ℕ) :
    modifiedPartialZetaC F q (q_α : ℂ) w (-(n : ℂ)) a =
      (QAnalogue.qInt q 2 / QAnalogue.qInt (q ^ F) 2) * (-1 : ℂ) ^ a * w ^ a *
        (QAnalogue.qInt (q_α : ℂ) F) ^ n *
        modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) n ((a : ℂ) / F) := by
  have hq1 : 1 - (q_α : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hq_lt.ne.symm)
  have hqF_ne1 : ((q_α : ℂ) ^ F) ≠ 1 := by
    rw [← Complex.ofReal_pow]
    exact_mod_cast (pow_lt_one₀ hq_pos.le hq_lt hF.ne').ne
  have hqa_ne0 : QAnalogue.qInt (q_α : ℂ) a ≠ 0 := by
    intro h0
    have hmul := QAnalogue.one_sub_mul_qInt (q_α : ℂ) a
    rw [h0, mul_zero, eq_comm, sub_eq_zero, ← Complex.ofReal_pow] at hmul
    exact (pow_lt_one₀ hq_pos.le hq_lt (by omega : a ≠ 0)).ne
      (Complex.ofReal_injective hmul).symm
  have hpow_a : ((q_α : ℂ) ^ F) ^ ((a : ℂ) / F) = (q_α : ℂ) ^ a := by
    rw [show ((q_α : ℂ) ^ F) = (((q_α ^ F : ℝ) : ℂ)) by push_cast; rfl,
      show (a : ℂ) / F = (((a : ℝ) / F : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (pow_pos hq_pos F).le ((a : ℝ) / F),
      ← Real.rpow_natCast q_α F, ← Real.rpow_mul hq_pos.le,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hF.ne'), Real.rpow_natCast, Complex.ofReal_pow]
  have hbr_mul : QAnalogue.qInt (q_α : ℂ) F *
      complexQBracket ((q_α : ℂ) ^ F) ((a : ℂ) / F) = QAnalogue.qInt (q_α : ℂ) a := by
    refine mul_left_cancel₀ hq1 ?_
    rw [← mul_assoc, QAnalogue.one_sub_mul_qInt, one_sub_mul_complexQBracket, hpow_a,
      QAnalogue.one_sub_mul_qInt]
  have hq2 : ∀ u : ℂ, QAnalogue.qInt u 2 = 1 + u := fun u ↦ by
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
  have hsum : QAnalogue.qInt (q_α : ℂ) a ^ n *
        (∑ l ∈ Finset.range (n + 1), Ring.choose (n : ℂ) l * (q_α : ℂ) ^ (a * l) *
          (QAnalogue.qInt (q_α : ℂ) F / QAnalogue.qInt (q_α : ℂ) a) ^ l *
          modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0) =
      QAnalogue.qInt (q_α : ℂ) F ^ n *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * (((q_α : ℂ) ^ F) ^ ((a : ℂ) / F)) ^ l *
          modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0 *
          complexQBracket ((q_α : ℂ) ^ F) ((a : ℂ) / F) ^ (n - l) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsplit_a : QAnalogue.qInt (q_α : ℂ) a ^ n *
        (QAnalogue.qInt (q_α : ℂ) F / QAnalogue.qInt (q_α : ℂ) a) ^ l =
        QAnalogue.qInt (q_α : ℂ) F ^ n *
          complexQBracket ((q_α : ℂ) ^ F) ((a : ℂ) / F) ^ (n - l) := by
      rw [div_pow, show QAnalogue.qInt (q_α : ℂ) a ^ n =
          QAnalogue.qInt (q_α : ℂ) a ^ l * QAnalogue.qInt (q_α : ℂ) a ^ (n - l) by
          rw [← pow_add, Nat.add_sub_of_le hl_le],
        show (QAnalogue.qInt (q_α : ℂ) a ^ l * QAnalogue.qInt (q_α : ℂ) a ^ (n - l)) *
            (QAnalogue.qInt (q_α : ℂ) F ^ l / QAnalogue.qInt (q_α : ℂ) a ^ l) =
          (QAnalogue.qInt (q_α : ℂ) a ^ l / QAnalogue.qInt (q_α : ℂ) a ^ l) *
            (QAnalogue.qInt (q_α : ℂ) F ^ l * QAnalogue.qInt (q_α : ℂ) a ^ (n - l)) by ring,
        div_self (pow_ne_zero l hqa_ne0), one_mul, ← hbr_mul, mul_pow, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le hl_le]
    rw [Ring.choose_natCast, hpow_a, pow_mul (q_α : ℂ) a l]
    calc QAnalogue.qInt (q_α : ℂ) a ^ n * ((n.choose l : ℂ) * ((q_α : ℂ) ^ a) ^ l *
          (QAnalogue.qInt (q_α : ℂ) F / QAnalogue.qInt (q_α : ℂ) a) ^ l *
          modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0)
        = (n.choose l : ℂ) * ((q_α : ℂ) ^ a) ^ l *
            (QAnalogue.qInt (q_α : ℂ) a ^ n *
              (QAnalogue.qInt (q_α : ℂ) F / QAnalogue.qInt (q_α : ℂ) a) ^ l) *
            modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0 := by ring
      _ = QAnalogue.qInt (q_α : ℂ) F ^ n * ((n.choose l : ℂ) * ((q_α : ℂ) ^ a) ^ l *
            modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0 *
            complexQBracket ((q_α : ℂ) ^ F) ((a : ℂ) / F) ^ (n - l)) := by
          rw [hsplit_a]; ring
  rw [modifiedPartialZetaC_def, hq2 q, hq2 (q ^ F), neg_neg, Complex.cpow_natCast,
    complexQBracket_natCast,
    tsum_eq_sum (s := Finset.range (n + 1)) fun l hl ↦ by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hl; omega)]
      simp only [Nat.cast_zero, zero_mul],
    modifiedEulerPolyC_binomial_expansion (q ^ F) hqF_ne1 (w ^ F) n ((a : ℂ) / F),
    mul_assoc (((1 + q) / (1 + q ^ F)) * (-1 : ℂ) ^ a * w ^ a), hsum, ← mul_assoc]

/-- Negative-integer special value of `modifiedDirichletLFunctionC` ($F$ odd, $d \mid F$,
$\lVert q_\alpha \rVert < 1$, $\lVert w \rVert \le 1$, $w^F \ne -1$, $\chi(0) = 0$ or $n > 0$). -/
theorem modifiedDirichletLFunctionC_neg_natCast_eq {d F : ℕ} (hF : Odd F) (hdF : d ∣ F)
    (χ : DirichletCharacter ℂ d) {q q_α w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hq : ‖q_α‖ < 1)
    (hw : ‖w‖ ≤ 1) (hwF : w ^ F ≠ -1) {n : ℕ} (hn : χ 0 = 0 ∨ 0 < n) :
    modifiedDirichletLFunctionC χ F q q_α w (-(n : ℂ)) =
      modifiedDirichletEulerPolyC χ q q_α w n 0 := by
  have ⟨M, hFM⟩ := hdF
  have hd : Odd d := hF.of_dvd_nat hdF
  have hM : Odd M := hF.of_dvd_nat ⟨d, by linarith⟩
  have hq1 : 1 - q_α ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have hdenF : ∀ k : ℕ, q_α ^ (k * F) * w ^ F + 1 ≠ 0 := fun k h0 ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, pow_zero, one_mul] at h0; exact hwF (eq_neg_of_add_eq_zero_left h0)
    · have hnorm : ‖q_α ^ (k * F) * w ^ F‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hw)).trans_lt
          (pow_lt_one₀ (norm_nonneg _) hq (Nat.mul_ne_zero hk.ne' hF.pos.ne'))
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hden_d : ∀ k : ℕ, q_α ^ (k * d) * w ^ d + 1 ≠ 0 := fun k h0 ↦ by
    have hz : (q_α ^ (k * d) * w ^ d) ^ M = -1 := by
      rw [eq_neg_of_add_eq_zero_left h0, hM.neg_one_pow]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc k d M, ← hFM] at hz
    exact hdenF k (by rw [hz]; ring)
  have hpiece : ∀ a ∈ Finset.Icc 1 F, modifiedPartialZetaC F q q_α w (-(n : ℂ)) a =
      ((1 + q) / (1 - q_α) ^ n) * (-1 : ℂ) ^ a * w ^ a * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ a) ^ k) / (q_α ^ (k * F) * w ^ F + 1) :=
    fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hqa1 : 1 - q_α ^ a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have hn1 : ‖q_α ^ a‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
        rw [← h, norm_one] at hn1; exact lt_irrefl 1 hn1
      rw [modifiedPartialZetaC_def, neg_neg, Complex.cpow_natCast, complexQBracket_natCast,
        tsum_eq_sum (s := Finset.range (n + 1)) fun l hl ↦ by
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hl; omega)]
          simp only [Nat.cast_zero, zero_mul]]
      have hinner : ∑ l ∈ Finset.range (n + 1), Ring.choose (n : ℂ) l * q_α ^ (a * l) *
          (QAnalogue.qInt q_α F / QAnalogue.qInt q_α a) ^ l *
          modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0 =
          (1 + q ^ F) / (1 - q_α ^ a) ^ n * ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * (q_α ^ a) ^ l * (1 - q_α ^ a) ^ (n - l) *
            ∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℂ) * ((-1 : ℂ) ^ k / (q_α ^ (k * F) * w ^ F + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_le : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hterm := modifiedPartialZetaC_term_eq ha1 hF.pos hq q w (-(n : ℂ)) l
        rw [neg_neg, Ring.choose_natCast, complexQBracket_natCast] at hterm
        rw [Ring.choose_natCast, hterm, show (1 - q_α ^ a) ^ n =
          (1 - q_α ^ a) ^ l * (1 - q_α ^ a) ^ (n - l) by rw [← pow_add, Nat.add_sub_of_le hl_le],
          div_pow]
        simp_rw [← mul_div_assoc]; field_simp [pow_ne_zero l hqa1, pow_ne_zero (n - l) hqa1]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm k F]; ring
      rw [hinner, sum_choose_binomial_shift' (q_α ^ a)
        (fun k ↦ (-1 : ℂ) ^ k / (q_α ^ (k * F) * w ^ F + 1)) n, qInt_eq_div' hq1, div_pow]
      simp_rw [← mul_div_assoc]; field_simp [hqF, pow_ne_zero n hq1, pow_ne_zero n hqa1]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  let G : ℕ → ℂ := fun a ↦ χ a * (-1 : ℂ) ^ a * w ^ a * ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ a) ^ k) / (q_α ^ (k * F) * w ^ F + 1)
  have hG_F : G F = G 0 := by
    have hχF : χ F = χ (0 : ℕ) := by
      congr 1; rw [Nat.cast_zero]; exact (ZMod.natCast_eq_zero_iff F d).mpr hdF
    rcases hn with hχ0 | hn0
    · dsimp only [G]; rw [hχF, Nat.cast_zero, hχ0]; simp
    · dsimp only [G]; rw [hχF, hF.neg_one_pow, pow_zero, pow_zero, mul_one, mul_one, Nat.cast_zero]
      have hF_sum : (∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ F) ^ k) /
            (q_α ^ (k * F) * w ^ F + 1)) * ((-1 : ℂ) * w ^ F) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (-(1 : ℂ) + 1 / (q_α ^ (k * F) * w ^ F + 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← pow_mul, mul_comm F k]; field_simp [hdenF k]; ring
      have hbin0 := add_pow (-1 : ℂ) (1 : ℂ) n; rw [neg_add_cancel, zero_pow hn0.ne'] at hbin0
      have h0_sum : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * (-1 : ℂ) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ by
          rw [show (n.choose k : ℂ) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ k * 1 ^ (n - k) * (n.choose k : ℂ)
            by rw [one_pow]; ring], ← hbin0, zero_mul]
      rw [show χ 0 * (-1) * w ^ F * ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ F) ^ k) / (q_α ^ (k * F) * w ^ F + 1) =
          χ 0 * ((∑ k ∈ Finset.range (n + 1), ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (q_α ^ F) ^ k) /
            (q_α ^ (k * F) * w ^ F + 1)) * ((-1 : ℂ) * w ^ F)) by ring, hF_sum]
      simp_rw [mul_add, Finset.sum_add_distrib, h0_sum, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [pow_zero, one_pow, mul_one, div_eq_mul_inv]; ring
  have hIcc_range : ∑ a ∈ Finset.Icc 1 F, G a = ∑ a ∈ Finset.range F, G a := by
    have hF0 := hF.pos
    rw [show Finset.Icc 1 F = insert F (Finset.Ico 1 F) by ext; simp; omega,
      show Finset.range F = insert 0 (Finset.Ico 1 F) by ext; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), hG_F]
  have hsplitF : ∑ a ∈ Finset.range F, G a =
      ∑ l ∈ Finset.range d, ∑ j ∈ Finset.range M, G (l + d * j) := by
    rw [hFM]; clear hFM hM hG_F hIcc_range
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_range_succ, add_comm (d * m) l]
  have hcoset : ∀ l ∈ Finset.range d, ∑ j ∈ Finset.range M, G (l + d * j) =
      (-1 : ℂ) ^ l * w ^ l * χ l * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (-1 : ℂ) ^ k * (1 : ℂ) ^ k * q_α ^ (k * l)) /
          (q_α ^ (k * d) * w ^ d + 1) := fun l _ ↦ by
    have hG_ld : ∀ j ∈ Finset.range M, G (l + d * j) = (-1 : ℂ) ^ l * w ^ l * χ l *
        ∑ k ∈ Finset.range (n + 1), (((n.choose k : ℂ) * (-1 : ℂ) ^ k * q_α ^ (k * l)) /
          (q_α ^ (k * F) * w ^ F + 1)) * (-(q_α ^ (k * d) * w ^ d)) ^ j := fun j _ ↦ by
      have hχ : χ ((l + d * j : ℕ)) = χ l := by congr 1; simp [Nat.cast_add, Nat.cast_mul]
      dsimp only [G]; rw [hχ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add, pow_mul (-1 : ℂ) d j, hd.neg_one_pow, pow_add, pow_mul w d j,
        ← pow_mul q_α (l + d * j) k, mul_comm (l + d * j) k, mul_add, pow_add, ← mul_assoc k d j,
        pow_mul q_α (k * d) j, neg_eq_neg_one_mul (q_α ^ (k * d) * w ^ d), mul_pow]; ring
    rw [Finset.sum_congr rfl hG_ld, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.mul_sum]
    let z : ℂ := -(q_α ^ (k * d) * w ^ d)
    have hgeom : (z - 1) * ∑ j ∈ Finset.range M, z ^ j = z ^ M - 1 := mul_geom_sum z M
    have hzM : z ^ M = -(q_α ^ (k * F) * w ^ F) := by
      dsimp only [z]; rw [neg_eq_neg_one_mul, mul_pow, hM.neg_one_pow, mul_pow, ← pow_mul,
        ← pow_mul, mul_assoc k d M, ← hFM]; ring
    have hsum_z : ∑ j ∈ Finset.range M, z ^ j =
        (q_α ^ (k * F) * w ^ F + 1) / (q_α ^ (k * d) * w ^ d + 1) :=
      eq_div_of_mul_eq (hden_d k) (by
        calc (∑ j ∈ Finset.range M, z ^ j) * (q_α ^ (k * d) * w ^ d + 1)
            = -((z - 1) * ∑ j ∈ Finset.range M, z ^ j) := by dsimp only [z]; ring
          _ = q_α ^ (k * F) * w ^ F + 1 := by rw [hgeom, hzM]; ring)
    rw [show ∑ j ∈ Finset.range M, (-(q_α ^ (k * d) * w ^ d)) ^ j = ∑ j ∈ Finset.range M, z ^ j
        from rfl, hsum_z, one_pow, mul_one]; field_simp [hdenF k, hden_d k]
  rw [modifiedDirichletLFunctionC_def, modifiedDirichletEulerPolyC_def, Complex.cpow_zero]
  calc _ = ((1 + q) / (1 - q_α) ^ n) * ∑ a ∈ Finset.Icc 1 F, G a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hpiece a ha]; dsimp only [G]; ring
    _ = _ := by
        rw [hIcc_range, hsplitF, Finset.sum_congr rfl hcoset]

/-- Exact evaluation of `modifiedPartialZetaC` at $s = 0$. -/
theorem modifiedPartialZetaC_zero {F : ℕ} (q q_α w : ℂ) (hqF : 1 + q ^ F ≠ 0)
    (hwF : w ^ F ≠ -1) (a : ℕ) :
    modifiedPartialZetaC F q q_α w 0 a = ((1 + q) / (1 + w ^ F)) * ((-1 : ℂ) ^ a * w ^ a) := by
  have hw1 : w ^ F + 1 ≠ 0 := fun h ↦ hwF (eq_neg_of_add_eq_zero_left h)
  rw [modifiedPartialZetaC_def, neg_zero, Complex.cpow_zero, mul_one,
    tsum_eq_single 0 (fun l hl ↦ by rw [Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hl)]; simp),
    Ring.choose_zero_right, mul_zero, pow_zero, one_mul, modifiedEulerPolyC_zero,
    add_comm 1 (w ^ F)]
  field_simp [hqF, hw1]

/-- Exact evaluation of `modifiedDirichletLFunctionC` at $s = 0$ over $1 \le a \le F$. -/
theorem modifiedDirichletLFunctionC_zero_eq {d F : ℕ} (χ : DirichletCharacter ℂ d)
    (q q_α w : ℂ) (hqF : 1 + q ^ F ≠ 0) (hwF : w ^ F ≠ -1) :
    modifiedDirichletLFunctionC χ F q q_α w 0 =
      ((1 + q) / (1 + w ^ F)) * ∑ a ∈ Finset.Icc 1 F, (-1 : ℂ) ^ a * χ a * w ^ a := by
  rw [modifiedDirichletLFunctionC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [modifiedPartialZetaC_zero q q_α w hqF hwF a]; ring

/-- Specialization of `modifiedDirichletLFunctionC_zero_eq` to $0 \le a < F$ when $0 < F$,
$d \mid F$, $\chi(0) = 0$. -/
theorem modifiedDirichletLFunctionC_zero_eq_range {d F : ℕ} (hF : 0 < F) (hdF : d ∣ F)
    (χ : DirichletCharacter ℂ d) (hχ0 : χ 0 = 0) (q q_α w : ℂ)
    (hqF : 1 + q ^ F ≠ 0) (hwF : w ^ F ≠ -1) :
    modifiedDirichletLFunctionC χ F q q_α w 0 =
      ((1 + q) / (1 + w ^ F)) * ∑ a ∈ Finset.range F, (-1 : ℂ) ^ a * χ a * w ^ a := by
  have hχF : χ F = 0 := by rw [(ZMod.natCast_eq_zero_iff F d).mpr hdF]; exact hχ0
  rw [modifiedDirichletLFunctionC_zero_eq χ q q_α w hqF hwF,
    show Finset.Icc 1 F = insert F (Finset.Ico 1 F) by ext; simp; omega,
    show Finset.range F = insert 0 (Finset.Ico 1 F) by ext; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [hχ0, hχF]

end SpecialValues

end Papers.arxiv_1201_5490

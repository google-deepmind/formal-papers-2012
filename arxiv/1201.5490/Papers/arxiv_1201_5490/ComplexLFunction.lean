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

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1201_5490.ComplexLSeries

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic Continuation of Complex $q$-Euler $L$-Functions (`arxiv-1201.5490`, §3)

This module constructs the binomial Euler-polynomial analytic continuation of the modified
partial zeta and 1-variable Dirichlet $q$-Euler $L$-functions (`modifiedPartialZetaC`,
`modifiedDirichletLFunctionC`) to $w \in T_p$, proves entire differentiability in $s$, and proves
agreement with the convergent Dirichlet series on $\lVert w \rVert < 1$ (`arXiv:1201.5490v1`,
Section 3, Eqs. (3.9)–(3.10)).

## Main declarations

* `Papers.arxiv_1201_5490.modifiedPartialZetaC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_eq_sum_range`
* `Papers.arxiv_1201_5490.modifiedPartialZetaC_term_eq`
* `Papers.arxiv_1201_5490.summable_modifiedPartialZetaC_of_norm_lt_third`
* `Papers.arxiv_1201_5490.differentiable_modifiedPartialZetaC_of_norm_lt_third`
* `Papers.arxiv_1201_5490.summable_modifiedPartialZetaC_ofReal_lt_half`
* `Papers.arxiv_1201_5490.differentiable_modifiedPartialZetaC_ofReal_lt_half`
* `Papers.arxiv_1201_5490.differentiable_modifiedDirichletLFunctionC_of_norm_lt_third`
* `Papers.arxiv_1201_5490.differentiable_modifiedDirichletLFunctionC_ofReal_lt_half`
* `Papers.arxiv_1201_5490.modifiedPartialZetaC_eq_series_of_norm_lt_third`
* `Papers.arxiv_1201_5490.modifiedPartialZetaC_eq_series_ofReal_lt_half`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_eq_series_of_norm_lt_third`
* `Papers.arxiv_1201_5490.modifiedDirichletLFunctionC_eq_series_ofReal_lt_half`

## Source correspondence

* Section 3, Eqs. (3.9)–(3.10) (lines 1138–1165): `modifiedPartialZetaC`,
  `modifiedDirichletLFunctionC`, entire differentiability on $w \in T_p$, and series agreement on
  $\lVert w \rVert < 1$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1201_5490

section BinomialAnalyticContinuation

/-- Analytic continuation of the modified $q$-partial zeta function for $1 \le a \le F$. -/
noncomputable def modifiedPartialZetaC (F : ℕ) (q q_α w s : ℂ) (a : ℕ) : ℂ :=
  ((1 + q) / (1 + q ^ F)) * (-1 : ℂ) ^ a * w ^ a * complexQBracket q_α (a : ℂ) ^ (-s) *
    ∑' l : ℕ, Ring.choose (-s) l * q_α ^ (a * l) *
      (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
      modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0

/-- Definitional unfolding of `modifiedPartialZetaC`. -/
theorem modifiedPartialZetaC_def (F : ℕ) (q q_α w s : ℂ) (a : ℕ) :
    modifiedPartialZetaC F q q_α w s a = ((1 + q) / (1 + q ^ F)) * (-1 : ℂ) ^ a * w ^ a *
      complexQBracket q_α (a : ℂ) ^ (-s) * ∑' l : ℕ, Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0 := by rfl

/-- Analytic continuation of the 1-variable modified Dirichlet $q$-Euler $L$-function. -/
noncomputable def modifiedDirichletLFunctionC {d : ℕ} (χ : DirichletCharacter ℂ d)
    (F : ℕ) (q q_α w s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 F, χ a * modifiedPartialZetaC F q q_α w s a

/-- Definitional unfolding of `modifiedDirichletLFunctionC`. -/
theorem modifiedDirichletLFunctionC_def {d : ℕ} (χ : DirichletCharacter ℂ d)
    (F : ℕ) (q q_α w s : ℂ) :
    modifiedDirichletLFunctionC χ F q q_α w s =
      ∑ a ∈ Finset.Icc 1 F, χ a * modifiedPartialZetaC F q q_α w s a := by rfl

/-- Equivalence between `Finset.Icc 1 F` and `Finset.range F` when $0 < F$, $d \mid F$,
$\chi(0) = 0$. -/
theorem modifiedDirichletLFunctionC_eq_sum_range {d F : ℕ} (hF : 0 < F) (hdF : d ∣ F)
    (χ : DirichletCharacter ℂ d) (hχ0 : χ 0 = 0) (q q_α w s : ℂ) :
    modifiedDirichletLFunctionC χ F q q_α w s =
      ∑ a ∈ Finset.range F, χ a * modifiedPartialZetaC F q q_α w s a := by
  have hχF : χ F = 0 := by rw [(ZMod.natCast_eq_zero_iff F d).mpr hdF]; exact hχ0
  rw [modifiedDirichletLFunctionC_def,
    show Finset.Icc 1 F = insert F (Finset.Ico 1 F) by ext; simp; omega,
    show Finset.range F = insert 0 (Finset.Ico 1 F) by ext; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [hχ0, hχF]

private lemma qInt_eq_div {q : ℂ} (hq : 1 - q ≠ 0) (n : ℕ) :
    QAnalogue.qInt q n = (1 - q ^ n) / (1 - q) :=
  eq_div_of_mul_eq hq (by rw [mul_comm, QAnalogue.one_sub_mul_qInt])

private lemma qInt_ne_zero_of_norm_lt_one {q_α : ℂ} (hq : ‖q_α‖ < 1) {n : ℕ} (hn : 0 < n) :
    QAnalogue.qInt q_α n ≠ 0 := by
  intro h0
  have hmul := QAnalogue.one_sub_mul_qInt q_α n
  rw [h0, mul_zero, eq_comm, sub_eq_zero] at hmul
  have hn_lt : ‖q_α ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn.ne'
  rw [← hmul, norm_one] at hn_lt
  exact lt_irrefl 1 hn_lt

private lemma ringChoose_eq_inv_fact_mul_prod (z : ℂ) (l : ℕ) :
    Ring.choose z l = (l.factorial : ℂ)⁻¹ * ∏ i ∈ Finset.range l, (z - i) := by
  have hdesc : (descPochhammer ℤ l).smeval z = ∏ i ∈ Finset.range l, (z - i) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, nsmul_eq_mul, pow_zero, mul_one,
        ih, Finset.prod_range_succ]
  have h := Ring.descPochhammer_eq_factorial_smul_choose z l
  rw [hdesc, nsmul_eq_mul] at h
  exact (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))).mpr h.symm

private lemma ringChoose_neg_bounds (R δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (l : ℕ) (s : ℂ), ‖s‖ ≤ R →
      Differentiable ℂ (fun u : ℂ ↦ Ring.choose (-u) l) ∧
        ‖Ring.choose (-s) l‖ ≤ M * (1 + δ) ^ l ∧
        ‖deriv (fun u : ℂ ↦ Ring.choose (-u) l) s‖ ≤ M * (l : ℝ) * (1 + δ) ^ l := by
  let K : ℕ := Nat.ceil R
  let N : ℕ := Nat.ceil ((K : ℝ) / δ)
  let M : ℝ := ((K : ℝ) + 1) ^ N
  let P : ℕ → ℂ → ℂ := fun m u ↦ ∏ i ∈ Finset.range m, (-u - i)
  have hP_diff : ∀ m, Differentiable ℂ (P m) := fun m ↦ by
    induction m with
    | zero =>
      rw [show P 0 = fun _ ↦ 1 from funext fun _ ↦ Finset.prod_range_zero _]
      exact differentiable_const 1
    | succ m ih =>
      rw [show P (m + 1) = P m * fun u : ℂ ↦ -u - m from
        funext fun u ↦ Finset.prod_range_succ _ m]
      exact ih.mul (differentiable_id.neg.sub_const _)
  have hP_bd : ∀ (m : ℕ) {s : ℂ}, ‖s‖ ≤ R →
      ‖P m s‖ ≤ ∏ i ∈ Finset.range m, ((K : ℝ) + 1 + i) ∧
        ‖deriv (P m) s‖ ≤ (m : ℝ) * ∏ i ∈ Finset.range m, ((K : ℝ) + 1 + i) := by
    intro m s hsR; induction m with
    | zero => simp [P]
    | succ m ih =>
      have hPeq : P (m + 1) = P m * fun u : ℂ ↦ -u - m :=
        funext fun u ↦ Finset.prod_range_succ _ m
      have hfac : HasDerivAt (fun u : ℂ ↦ -u - m) (-1) s := (hasDerivAt_neg' s).sub_const _
      have hnm : ‖-s - (m : ℂ)‖ ≤ (K : ℝ) + 1 + m :=
        (norm_sub_le _ _).trans (by simp; linarith [Nat.le_ceil R])
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1m : (1 : ℝ) ≤ (K : ℝ) + 1 + m := by linarith
      have hnn : 0 ≤ ∏ i ∈ Finset.range m, ((K : ℝ) + 1 + i) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      refine ⟨?_, ?_⟩
      · rw [show P (m + 1) s = P m s * (-s - m) from Finset.prod_range_succ _ m, norm_mul,
          Finset.prod_range_succ]
        exact mul_le_mul ih.1 hnm (norm_nonneg _) hnn
      · rw [hPeq, deriv_mul (hP_diff m s) hfac.differentiableAt, hfac.deriv, Finset.prod_range_succ,
          Nat.cast_succ]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_neg, norm_one, mul_one]
        have hA := mul_le_mul ih.2 hnm (norm_nonneg _) (by positivity)
        have hB := mul_le_mul ih.1 h1m zero_le_one hnn
        linarith
  have hprod_step : ∀ m : ℕ, ∏ i ∈ Finset.range m, (((K : ℝ) + 1 + i) / (i + 1 : ℝ)) ≤
      ((K : ℝ) + 1) ^ (min m N) * (1 + δ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ]
      by_cases hm : m < N
      · have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have ha : ((K : ℝ) + 1 + m) / (m + 1 : ℝ) ≤ ((K : ℝ) + 1) * (1 + δ) := by
          refine (div_le_iff₀ (by positivity)).mpr ?_
          calc (K : ℝ) + 1 + m
              ≤ ((K : ℝ) + 1) * (m + 1) := by nlinarith
            _ ≤ ((K : ℝ) + 1) * (1 + δ) * (m + 1) :=
                mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_right (by positivity) (by linarith)) (by positivity)
        rw [show min (m + 1) N = min m N + 1 by omega, pow_succ, pow_succ]
        calc _ ≤ (((K : ℝ) + 1) ^ min m N * (1 + δ) ^ m) * (((K : ℝ) + 1) * (1 + δ)) :=
              mul_le_mul ihm ha (by positivity) (by positivity)
          _ = _ := by ring
      · have ha : ((K : ℝ) + 1 + m) / (m + 1 : ℝ) ≤ 1 + δ := by
          have hNi : (K : ℝ) / δ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hm)
          have hKi : (K : ℝ) ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp hNi
          exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        rw [show min (m + 1) N = min m N by omega, pow_succ]
        calc _ ≤ (((K : ℝ) + 1) ^ min m N * (1 + δ) ^ m) * (1 + δ) :=
              mul_le_mul ihm ha (by positivity) (by positivity)
          _ = _ := by ring
  refine ⟨M, by positivity, fun l s hsR ↦ ?_⟩
  have hfun : (fun u : ℂ ↦ Ring.choose (-u) l) = fun u ↦ (l.factorial : ℂ)⁻¹ * P l u :=
    funext fun u ↦ ringChoose_eq_inv_fact_mul_prod (-u) l
  have hprod_le : (∏ i ∈ Finset.range l, ((K : ℝ) + 1 + i)) / (l.factorial : ℝ) ≤
      M * (1 + δ) ^ l := by
    have hdiv : (∏ i ∈ Finset.range l, ((K : ℝ) + 1 + i)) / (l.factorial : ℝ) =
        ∏ i ∈ Finset.range l, (((K : ℝ) + 1 + i) / (i + 1 : ℝ)) := by
      rw [← Finset.prod_range_add_one_eq_factorial l, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; push_cast; rfl
    rw [hdiv]; exact (hprod_step l).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (Nat.min_le_right l N)) (by positivity))
  refine ⟨by rw [hfun]; exact (hP_diff l).const_mul _, ?_, ?_⟩
  · rw [congrFun hfun s, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (hP_bd l hsR).1 (by positivity)).trans hprod_le
  · rw [hfun, deriv_const_mul _ (hP_diff l s), norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_eq_div]
    calc ‖deriv (P l) s‖ / (l.factorial : ℝ)
        ≤ (l : ℝ) * ((∏ i ∈ Finset.range l, ((K : ℝ) + 1 + i)) / (l.factorial : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (hP_bd l hsR).2 (by positivity)
      _ ≤ M * (l : ℝ) * (1 + δ) ^ l := by
          have := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg l); linarith

/-- Factored rational form of the $l$-th summand inside `modifiedPartialZetaC`. -/
theorem modifiedPartialZetaC_term_eq {F a : ℕ} (ha : 0 < a) (hF : 0 < F) {q_α : ℂ} (hq : ‖q_α‖ < 1)
    (q w s : ℂ) (l : ℕ) :
    Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0 =
      (1 + q ^ F) * Ring.choose (-s) l * (q_α ^ a / (1 - q_α ^ a)) ^ l *
        ∑ k ∈ Finset.range (l + 1),
          ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1) := by
  have hq1 : 1 - q_α ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have hqa1 : 1 - q_α ^ a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖q_α ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
    rw [← h, norm_one] at hn; exact lt_irrefl 1 hn
  have hqF1 : 1 - q_α ^ F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖q_α ^ F‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hF.ne'
    rw [← h, norm_one] at hn; exact lt_irrefl 1 hn
  rw [complexQBracket_natCast, qInt_eq_div hq1, qInt_eq_div hq1, modifiedEulerPolyC_eq_sum]
  simp only [Complex.cpow_zero, one_pow, mul_one, div_div_div_cancel_right₀ hq1, div_pow]
  have hpow : ∀ k : ℕ, (q_α ^ F) ^ k = q_α ^ (k * F) := fun k ↦ by rw [← pow_mul, mul_comm F k]
  simp_rw [hpow, pow_mul q_α a l]
  field_simp [pow_ne_zero l hqa1, pow_ne_zero l hqF1]; ring

private lemma norm_euler_term_bound_of_norm_lt_third {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    {q_α w : ℂ} (hq : ‖q_α‖ < 1 / 3) (hw : ‖w‖ ≤ 1) (q : ℂ) (l : ℕ) :
    ‖(1 + q ^ F) * (q_α ^ a / (1 - q_α ^ a)) ^ l * ∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1)‖ ≤
      (‖1 + q ^ F‖ * max ‖(w ^ F + 1)⁻¹‖ (1 - ‖q_α‖ ^ F)⁻¹) * (l + 1 : ℝ) *
        (2 * ‖q_α‖ / (1 - ‖q_α‖)) ^ l := by
  have hq1 : ‖q_α‖ < 1 := hq.trans (by norm_num)
  have h1qF : 0 < 1 - ‖q_α‖ ^ F := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hq1 hF.ne')
  let M : ℝ := max ‖(w ^ F + 1)⁻¹‖ (1 - ‖q_α‖ ^ F)⁻¹
  have hM : ∀ k : ℕ, ‖(q_α ^ (k * F) * w ^ F + 1)⁻¹‖ ≤ M := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, pow_zero, one_mul]; exact le_max_left _ _
    · have hlt : ‖q_α ^ (k * F) * w ^ F‖ ≤ ‖q_α‖ ^ F := by
        rw [norm_mul, norm_pow, norm_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
          (pow_le_one₀ (norm_nonneg _) hw)).trans
          (pow_le_pow_of_le_one (norm_nonneg _) hq1.le (Nat.le_mul_of_pos_left F hk))
      have htri := norm_sub_norm_le (1 : ℂ) (-(q_α ^ (k * F) * w ^ F))
      rw [norm_one, sub_neg_eq_add, norm_neg, add_comm] at htri
      rw [norm_inv]; exact (inv_anti₀ h1qF (by linarith)).trans (le_max_right _ _)
  have hsum_le : ‖∑ k ∈ Finset.range (l + 1),
      ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1)‖ ≤ M * (2 : ℝ) ^ l := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (l + 1),
          ‖((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1)‖
        ≤ ∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ) * M :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
              Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hM k) (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.range (l + 1), (l.choose k : ℝ)) * M := (Finset.sum_mul _ _ _).symm
      _ = M * (2 : ℝ) ^ l := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hqa_le : ‖q_α ^ a / (1 - q_α ^ a)‖ ≤ ‖q_α‖ / (1 - ‖q_α‖) := by
    have h1a : 0 < 1 - ‖q_α‖ ^ a := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hq1 ha.ne')
    have htri : 1 - ‖q_α‖ ^ a ≤ ‖1 - q_α ^ a‖ := by
      simpa only [norm_one, norm_pow] using norm_sub_norm_le (1 : ℂ) (q_α ^ a)
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) h1a htri).trans (div_le_div₀ (norm_nonneg _)
      (pow_le_of_le_one (norm_nonneg _) hq1.le ha.ne') (sub_pos.mpr hq1)
      (sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hq1.le ha.ne') 1))
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (1 : ℝ) ≤ l + 1 := by linarith
  rw [norm_mul, norm_mul, norm_pow]
  calc _ ≤ ‖1 + q ^ F‖ * (‖q_α‖ / (1 - ‖q_α‖)) ^ l * (M * (2 : ℝ) ^ l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqa_le l)
          (norm_nonneg _)) hsum_le (norm_nonneg _) (by positivity)
    _ = (‖1 + q ^ F‖ * M) * 1 * (2 * ‖q_α‖ / (1 - ‖q_α‖)) ^ l := by
        rw [div_pow, div_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1
        (mul_nonneg (norm_nonneg _) (le_max_of_le_right (inv_nonneg.mpr h1qF.le)))) (by positivity)

private lemma norm_euler_term_bound_ofReal_lt_half {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ 1) (q : ℂ) (l : ℕ) :
    ‖(1 + q ^ F) * ((q_α : ℂ) ^ a / (1 - (q_α : ℂ) ^ a)) ^ l * ∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1)‖ ≤
      (‖1 + q ^ F‖ * (‖(w ^ F + 1)⁻¹‖ + (1 - q_α ^ F)⁻¹)) * (l + 1 : ℝ) *
        (q_α / (1 - q_α)) ^ l := by
  have hq1 : q_α < 1 := hq_lt.trans (by norm_num)
  have hqF_pos : 0 < q_α ^ F := pow_pos hq_pos F
  have hqF_lt : q_α ^ F < 1 := pow_lt_one₀ hq_pos.le hq1 hF.ne'
  have hsum_split : ∑ k ∈ Finset.range (l + 1),
      ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1) =
      (w ^ F + 1)⁻¹ + ∑ k ∈ Finset.Ico 1 (l + 1),
        ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1) := by
    rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by ext; simp; omega,
      Finset.sum_insert (by simp)]; simp
  have htail_eq : ∑ k ∈ Finset.Ico 1 (l + 1),
      ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1) =
      ∑' j : ℕ, (-w ^ F) ^ j * ((1 - (q_α : ℂ) ^ (F * j)) ^ l - 1) := by
    have hgeom : ∀ k ∈ Finset.Ico 1 (l + 1),
        ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1) =
          ∑' j : ℕ, (-w ^ F) ^ j * ((l.choose k : ℂ) * (-((q_α : ℂ) ^ (F * j))) ^ k) :=
      fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hlt : ‖-((q_α : ℂ) ^ (k * F) * w ^ F)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hq_pos.le]
          exact (mul_le_of_le_one_right (pow_nonneg hq_pos.le _)
            (pow_le_one₀ (norm_nonneg _) hw)).trans_lt (pow_lt_one₀ hq_pos.le hq1 (by positivity))
        have hgs := tsum_geometric_of_norm_lt_one hlt
        rw [sub_neg_eq_add, add_comm 1] at hgs
        rw [div_eq_mul_inv, ← hgs, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [neg_eq_neg_one_mul (w ^ F), mul_pow, ← pow_mul,
          neg_eq_neg_one_mul ((q_α : ℂ) ^ (F * j)), mul_pow, ← pow_mul]
        rw [show F * j * k = k * F * j by ring]; ring
    have hsum_j : ∀ k ∈ Finset.Ico 1 (l + 1), Summable fun j : ℕ ↦
        (-w ^ F) ^ j * ((l.choose k : ℂ) * (-((q_α : ℂ) ^ (F * j))) ^ k) := fun k hk ↦ by
      have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hqF_pos.le hqF_lt).mul_left
        (l.choose k : ℝ)) fun j ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_pow, norm_neg, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
      have hpow_le : (q_α ^ (F * j)) ^ k ≤ (q_α ^ F) ^ j := by
        rw [pow_mul]
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (pow_nonneg hq_pos.le F) hqF_lt.le) hk1
      calc (‖w‖ ^ F) ^ j * ((l.choose k : ℝ) * (q_α ^ (F * j)) ^ k)
          ≤ 1 * ((l.choose k : ℝ) * (q_α ^ F) ^ j) := mul_le_mul
            (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hw))
            (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (by positivity) zero_le_one
        _ = (l.choose k : ℝ) * (q_α ^ F) ^ j := one_mul _
    rw [Finset.sum_congr rfl hgeom, ← Summable.tsum_finsetSum hsum_j]
    refine tsum_congr fun j ↦ ?_; rw [← Finset.mul_sum]; congr 1
    have hbin := add_pow (-((q_α : ℂ) ^ (F * j))) (1 : ℂ) l
    rw [show -((q_α : ℂ) ^ (F * j)) + 1 = 1 - (q_α : ℂ) ^ (F * j) by ring,
      show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by ext; simp; omega,
      Finset.sum_insert (by simp)] at hbin
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hbin
    simp_rw [mul_comm (l.choose _ : ℂ) ((-((q_α : ℂ) ^ (F * j))) ^ _)]
    exact eq_sub_of_add_eq' hbin.symm
  have htail_le : ‖∑' j : ℕ, (-w ^ F) ^ j * ((1 - (q_α : ℂ) ^ (F * j)) ^ l - 1)‖ ≤
      (l : ℝ) / (1 - q_α ^ F) := by
    refine tsum_of_norm_bounded (by rw [div_eq_mul_inv]; exact
      (hasSum_geometric_of_lt_one hqF_pos.le hqF_lt).mul_left (l : ℝ)) fun j ↦ ?_
    have h_real : (1 - (q_α : ℂ) ^ (F * j)) ^ l - 1 =
        (((1 - q_α ^ (F * j)) ^ l - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_pow, norm_neg, h_real, Complex.norm_real, Real.norm_eq_abs]
    have hpow_le1 : (1 - q_α ^ (F * j)) ^ l ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr (pow_le_one₀ hq_pos.le hq1.le)) (sub_le_self _ (pow_nonneg hq_pos.le _))
    have hbern : 1 - (1 - q_α ^ (F * j)) ^ l ≤ (l : ℝ) * (q_α ^ F) ^ j := by
      have h1 := one_add_mul_le_pow (a := -(q_α ^ (F * j)))
        (by linarith [pow_le_one₀ hq_pos.le hq1.le (n := F * j)]) l
      rw [← sub_eq_add_neg, pow_mul q_α F j] at h1
      rw [pow_mul q_α F j]
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hpow_le1), neg_sub]
    calc ‖w ^ F‖ ^ j * (1 - (1 - q_α ^ (F * j)) ^ l)
        ≤ 1 * ((l : ℝ) * (q_α ^ F) ^ j) := mul_le_mul (pow_le_one₀ (norm_nonneg _)
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw)) hbern
          (sub_nonneg.mpr hpow_le1) zero_le_one
      _ = _ := one_mul _
  have hsum_le : ‖∑ k ∈ Finset.range (l + 1),
      ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / ((q_α : ℂ) ^ (k * F) * w ^ F + 1)‖ ≤
      (‖(w ^ F + 1)⁻¹‖ + (1 - q_α ^ F)⁻¹) * (l + 1 : ℝ) := by
    rw [hsum_split, htail_eq]
    have hinv : 0 ≤ (1 - q_α ^ F)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hqF_lt).le
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc _ ≤ ‖(w ^ F + 1)⁻¹‖ + (l : ℝ) / (1 - q_α ^ F) := (norm_add_le _ _).trans
          (add_le_add_right htail_le _)
      _ ≤ _ := by rw [div_eq_mul_inv]; nlinarith [norm_nonneg (w ^ F + 1)⁻¹]
  have hqa_le : ‖(q_α : ℂ) ^ a / (1 - (q_α : ℂ) ^ a)‖ ≤ q_α / (1 - q_α) := by
    have h1a : 0 < 1 - q_α ^ a := sub_pos.mpr (pow_lt_one₀ hq_pos.le hq1 ha.ne')
    rw [show (q_α : ℂ) ^ a / (1 - (q_α : ℂ) ^ a) = (((q_α ^ a / (1 - q_α ^ a) : ℝ)) : ℂ) by
      push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hq_pos.le a) h1a.le)]
    exact div_le_div₀ hq_pos.le (pow_le_of_le_one hq_pos.le hq1.le ha.ne')
      (sub_pos.mpr hq1) (sub_le_sub_left (pow_le_of_le_one hq_pos.le hq1.le ha.ne') 1)
  rw [norm_mul, norm_mul, norm_pow]
  calc _ ≤ ‖1 + q ^ F‖ * (q_α / (1 - q_α)) ^ l *
          ((‖(w ^ F + 1)⁻¹‖ + (1 - q_α ^ F)⁻¹) * (l + 1 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqa_le l)
          (norm_nonneg _)) hsum_le (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma summable_and_diff_partialZetaC_of_bound {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    (q : ℂ) {q_α w : ℂ} (hq : ‖q_α‖ < 1) {M r : ℝ} (hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ l : ℕ, ‖(1 + q ^ F) * (q_α ^ a / (1 - q_α ^ a)) ^ l * ∑ k ∈ Finset.range (l + 1),
        ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1)‖ ≤
      M * (l + 1 : ℝ) * r ^ l) :
    (∀ s : ℂ, Summable fun l : ℕ ↦ Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0) ∧
      Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaC F q q_α w s a) := by
  let c : ℕ → ℂ := fun l ↦ (1 + q ^ F) * (q_α ^ a / (1 - q_α ^ a)) ^ l *
    ∑ k ∈ Finset.range (l + 1), ((l.choose k : ℂ) * (-1 : ℂ) ^ k) / (q_α ^ (k * F) * w ^ F + 1)
  have hterm_eq : ∀ s l, Ring.choose (-s) l * q_α ^ (a * l) *
      (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
      modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0 = Ring.choose (-s) l * c l := fun s l ↦ by
    rw [modifiedPartialZetaC_term_eq ha hF hq q w s l]; dsimp only [c]; ring
  let δ : ℝ := (1 - r) / (2 * r + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) (by positivity)
  have hρ_lt : (1 + δ) * r < 1 := by
    have h2 : δ * (2 * r + 1) = 1 - r := div_mul_cancel₀ _ (by positivity); nlinarith
  have hρ_norm : ‖(1 + δ) * r‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hρ_lt
  have hdom : ∀ A : ℝ, 0 ≤ A → Summable fun l : ℕ ↦ A * ((l + 1 : ℝ) ^ 2) * ((1 + δ) * r) ^ l :=
    fun A _ ↦ ((summable_pow_mul_geometric_of_norm_lt_one 2 hρ_norm).add
      (((summable_pow_mul_geometric_of_norm_lt_one 1 hρ_norm).mul_left 2).add
      (summable_geometric_of_lt_one (by positivity) hρ_lt))).mul_left A |>.congr fun l ↦ by ring
  have hsum : ∀ s : ℂ, Summable fun l : ℕ ↦ Ring.choose (-s) l * c l := fun s ↦ by
    rcases ringChoose_neg_bounds ‖s‖ δ hδ with ⟨M₀, hM₀, hch⟩
    refine Summable.of_norm_bounded (hdom (M₀ * M) (by positivity)) fun l ↦ ?_
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hl1 : (l + 1 : ℝ) ≤ (l + 1 : ℝ) ^ 2 := by nlinarith
    rw [norm_mul]
    calc ‖Ring.choose (-s) l‖ * ‖c l‖
        ≤ (M₀ * (1 + δ) ^ l) * (M * (l + 1 : ℝ) * r ^ l) :=
          mul_le_mul (hch l s le_rfl).2.1 (hb l) (norm_nonneg _) (by positivity)
      _ = M₀ * M * (l + 1 : ℝ) * ((1 + δ) * r) ^ l := by rw [mul_pow]; ring
      _ ≤ M₀ * M * ((l + 1 : ℝ) ^ 2) * ((1 + δ) * r) ^ l :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hl1 (mul_nonneg hM₀ hM)) (by positivity)
  refine ⟨fun s ↦ (hsum s).congr fun l ↦ (hterm_eq s l).symm, fun s₀ ↦ ?_⟩
  have hfun : (fun s : ℂ ↦ modifiedPartialZetaC F q q_α w s a) = fun s ↦
      ((1 + q) / (1 + q ^ F)) * (-1 : ℂ) ^ a * w ^ a * complexQBracket q_α (a : ℂ) ^ (-s) *
        ∑' l : ℕ, Ring.choose (-s) l * c l := by
    ext s; rw [modifiedPartialZetaC_def]; congr 1; exact tsum_congr (hterm_eq s)
  have hqbr0 : complexQBracket q_α (a : ℂ) ≠ 0 := by
    rw [complexQBracket_natCast]; exact qInt_ne_zero_of_norm_lt_one hq ha
  rcases ringChoose_neg_bounds (‖s₀‖ + 1) δ hδ with ⟨M₀, hM₀, hch⟩
  have hs_le : ∀ {s : ℂ}, s ∈ Metric.ball s₀ 1 → ‖s‖ ≤ ‖s₀‖ + 1 := fun {s} hs ↦ by
    have h := Metric.mem_ball.mp hs; rw [dist_eq_norm] at h; linarith [norm_sub_norm_le s s₀]
  rw [hfun]
  refine ((((hasDerivAt_neg' s₀).const_cpow (Or.inl hqbr0)).differentiableAt).const_mul _).mul ?_
  refine (hasDerivAt_tsum_of_isPreconnected (hdom (M₀ * M) (by positivity)) Metric.isOpen_ball
    (convex_ball s₀ 1).isPreconnected
    (fun l s hs ↦ ((hch l s (hs_le hs)).1.differentiableAt.hasDerivAt).mul_const (c l))
    (fun l s hs ↦ ?_)
    (Metric.mem_ball_self zero_lt_one) (hsum s₀)
    (Metric.mem_ball_self zero_lt_one)).differentiableAt
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (l : ℝ) * (l + 1 : ℝ) ≤ (l + 1 : ℝ) ^ 2 := by nlinarith
  rw [norm_mul]
  calc ‖deriv (fun u ↦ Ring.choose (-u) l) s‖ * ‖c l‖
      ≤ (M₀ * (l : ℝ) * (1 + δ) ^ l) * (M * (l + 1 : ℝ) * r ^ l) :=
        mul_le_mul (hch l s (hs_le hs)).2.2 (hb l) (norm_nonneg _) (by positivity)
    _ = M₀ * M * ((l : ℝ) * (l + 1 : ℝ)) * ((1 + δ) * r) ^ l := by rw [mul_pow]; ring
    _ ≤ M₀ * M * ((l + 1 : ℝ) ^ 2) * ((1 + δ) * r) ^ l :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl1 (mul_nonneg hM₀ hM)) (by positivity)

private lemma summable_and_diff_partialZetaC_of_norm_lt_third {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    (q : ℂ) {q_α w : ℂ} (hq : ‖q_α‖ < 1 / 3) (hw : ‖w‖ ≤ 1) :
    (∀ s : ℂ, Summable fun l : ℕ ↦ Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0) ∧
      Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaC F q q_α w s a) :=
  summable_and_diff_partialZetaC_of_bound ha hF q (hq.trans (by norm_num))
    (mul_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))
    (div_nonneg (by positivity) (sub_pos.mpr (hq.trans (by norm_num))).le)
    (by rw [div_lt_one (sub_pos.mpr (hq.trans (by norm_num)))]; linarith)
    (norm_euler_term_bound_of_norm_lt_third ha hF hq hw q)

private lemma summable_and_diff_partialZetaC_ofReal_lt_half {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    (q : ℂ) {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (∀ s : ℂ, Summable fun l : ℕ ↦ Ring.choose (-s) l * (q_α : ℂ) ^ (a * l) *
        (QAnalogue.qInt (q_α : ℂ) F / complexQBracket (q_α : ℂ) (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0) ∧
      Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaC F q (q_α : ℂ) w s a) :=
  summable_and_diff_partialZetaC_of_bound ha hF q
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt.trans (by norm_num))
    (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (inv_nonneg.mpr
      (sub_pos.mpr (pow_lt_one₀ hq_pos.le (hq_lt.trans (by norm_num)) hF.ne')).le)))
    (div_nonneg hq_pos.le (sub_pos.mpr (hq_lt.trans (by norm_num))).le)
    (by rw [div_lt_one (sub_pos.mpr (hq_lt.trans (by norm_num)))]; linarith)
    (norm_euler_term_bound_ofReal_lt_half ha hF hq_pos hq_lt hw q)

/-- Absolute summability of the binomial series in `modifiedPartialZetaC` for
$\lVert q_\alpha \rVert < 1/3$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem summable_modifiedPartialZetaC_of_norm_lt_third {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    (q : ℂ) {q_α w : ℂ} (hq : ‖q_α‖ < 1 / 3) (hw : ‖w‖ ≤ 1) (_hwF : w ^ F ≠ -1) (s : ℂ) :
    Summable fun l : ℕ ↦ Ring.choose (-s) l * q_α ^ (a * l) *
      (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
      modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0 :=
  (summable_and_diff_partialZetaC_of_norm_lt_third ha hF q hq hw).1 s

/-- Entire differentiability of `s ↦ modifiedPartialZetaC F q q_α w s a` for
$\lVert q_\alpha \rVert < 1/3$, $1 + q^F \ne 0$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem differentiable_modifiedPartialZetaC_of_norm_lt_third {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    {q q_α w : ℂ} (_hqF : 1 + q ^ F ≠ 0) (hq : ‖q_α‖ < 1 / 3) (hw : ‖w‖ ≤ 1)
    (_hwF : w ^ F ≠ -1) :
    Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaC F q q_α w s a) :=
  (summable_and_diff_partialZetaC_of_norm_lt_third ha hF q hq hw).2

/-- Absolute summability of the binomial series in `modifiedPartialZetaC` for
$0 < q_\alpha < 1/2$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem summable_modifiedPartialZetaC_ofReal_lt_half {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    (q : ℂ) {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (_hwF : w ^ F ≠ -1) (s : ℂ) :
    Summable fun l : ℕ ↦ Ring.choose (-s) l * (q_α : ℂ) ^ (a * l) *
      (QAnalogue.qInt (q_α : ℂ) F / complexQBracket (q_α : ℂ) (a : ℂ)) ^ l *
      modifiedEulerPolyC (q ^ F) ((q_α : ℂ) ^ F) (w ^ F) l 0 :=
  (summable_and_diff_partialZetaC_ofReal_lt_half ha hF q hq_pos hq_lt hw).1 s

/-- Entire differentiability of `s ↦ modifiedPartialZetaC F q q_α w s a` for
$0 < q_\alpha < 1/2$, $1 + q^F \ne 0$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem differentiable_modifiedPartialZetaC_ofReal_lt_half {F a : ℕ} (ha : 0 < a) (hF : 0 < F)
    {q : ℂ} (_hqF : 1 + q ^ F ≠ 0) {q_α : ℝ} (hq_pos : 0 < q_α) (hq_lt : q_α < 1 / 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (_hwF : w ^ F ≠ -1) :
    Differentiable ℂ (fun s : ℂ ↦ modifiedPartialZetaC F q (q_α : ℂ) w s a) :=
  (summable_and_diff_partialZetaC_ofReal_lt_half ha hF q hq_pos hq_lt hw).2

/-- Entire differentiability of `modifiedDirichletLFunctionC` for $\lVert q_\alpha \rVert < 1/3$,
$1 + q^F \ne 0$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem differentiable_modifiedDirichletLFunctionC_of_norm_lt_third {d F : ℕ} (hF : 0 < F)
    (χ : DirichletCharacter ℂ d) {q q_α w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hq : ‖q_α‖ < 1 / 3)
    (hw : ‖w‖ ≤ 1) (hwF : w ^ F ≠ -1) :
    Differentiable ℂ (modifiedDirichletLFunctionC χ F q q_α w) := by
  rw [show modifiedDirichletLFunctionC χ F q q_α w = fun s ↦
      ∑ a ∈ Finset.Icc 1 F, χ a * modifiedPartialZetaC F q q_α w s a from
    funext (modifiedDirichletLFunctionC_def χ F q q_α w)]
  exact Differentiable.fun_sum fun a ha ↦ (differentiable_modifiedPartialZetaC_of_norm_lt_third
    (a := a) (by have := (Finset.mem_Icc.mp ha).1; omega) hF hqF hq hw hwF).const_mul (χ a)

/-- Entire differentiability of `modifiedDirichletLFunctionC` for $0 < q_\alpha < 1/2$,
$1 + q^F \ne 0$, $\lVert w \rVert \le 1$, and $w^F \ne -1$. -/
theorem differentiable_modifiedDirichletLFunctionC_ofReal_lt_half {d F : ℕ} (hF : 0 < F)
    (χ : DirichletCharacter ℂ d) {q : ℂ} (hqF : 1 + q ^ F ≠ 0) {q_α : ℝ} (hq_pos : 0 < q_α)
    (hq_lt : q_α < 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ 1) (hwF : w ^ F ≠ -1) :
    Differentiable ℂ (modifiedDirichletLFunctionC χ F q (q_α : ℂ) w) := by
  rw [show modifiedDirichletLFunctionC χ F q (q_α : ℂ) w = fun s ↦
      ∑ a ∈ Finset.Icc 1 F, χ a * modifiedPartialZetaC F q (q_α : ℂ) w s a from
    funext (modifiedDirichletLFunctionC_def χ F q (q_α : ℂ) w)]
  exact Differentiable.fun_sum fun a ha ↦ (differentiable_modifiedPartialZetaC_ofReal_lt_half
    (a := a) (by have := (Finset.mem_Icc.mp ha).1; omega) hF hqF hq_pos hq_lt hw hwF).const_mul
    (χ a)

private lemma cpow_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have hax := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [abs_lt] at hax hay
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hx0 hy0), Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, Complex.log_mul hx0 hy0 ⟨by linarith, by linarith⟩,
    add_mul, Complex.exp_add]

private lemma mem_range_emb_of_mod_eq' {F a : ℕ} (hF : 0 < F) (haF : a ≤ F)
    {g : ℕ → ℂ} (hg : ∀ m, g m ≠ 0 → 0 < m ∧ m % F = a % F) :
    Function.support g ⊆ Set.range (⟨fun k ↦ a + F * k,
      fun _ _ h ↦ mul_left_cancel₀ hF.ne' (add_left_cancel h)⟩ : ℕ ↪ ℕ) := fun m hm ↦ by
  obtain ⟨hm0, hmod⟩ := hg m (Function.mem_support.mp hm)
  rcases eq_or_lt_of_le haF with rfl | hlt
  · rw [Nat.mod_self] at hmod; have hdvd := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨m / a - 1, ?_⟩; change a + a * (m / a - 1) = m
    rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_div_cancel' hdvd,
      Nat.add_sub_cancel' (Nat.le_of_dvd hm0 hdvd)]
  · refine ⟨m / F, ?_⟩; change a + F * (m / F) = m
    rw [add_comm, ← hmod.trans (Nat.mod_eq_of_lt hlt), Nat.div_add_mod]

private lemma modifiedPartialZetaC_eq_series_of_bounds {F a : ℕ} (hF : Odd F) (ha1 : 1 ≤ a)
    (haF : a ≤ F) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℂ} (hq : ‖q_α‖ < 1)
    (hbr_re : 0 < (complexQBracket q_α (a : ℂ)).re) {r : ℝ} (hr1 : r < 1)
    (hz : ∀ k : ℕ, ‖q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a)‖ ≤ r ∧
      0 < (1 + q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a)).re) (s : ℂ) :
    modifiedPartialZetaC F q q_α w s a = modifiedPartialZetaSeriesC F q q_α w s a := by
  have hwF : ‖w ^ F‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw hF.pos.ne'
  let emb : ℕ ↪ ℕ :=
    ⟨fun k ↦ a + F * k, fun _ _ h ↦ mul_left_cancel₀ hF.pos.ne' (add_left_cancel h)⟩
  let g : ℕ → ℂ := fun m ↦ if 0 < m ∧ m % F = a % F then
    (-1 : ℂ) ^ m * w ^ m * complexQBracket q_α (m : ℂ) ^ (-s) else 0
  have hsupp : Function.support g ⊆ Set.range emb :=
    mem_range_emb_of_mod_eq' hF.pos haF fun _ hm ↦ by
      by_contra h; exact hm (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  rcases eq_or_ne q_α 0 with rfl | hq0
  · have hgs := hasSum_geometric_of_norm_lt_one (by simpa using hwF : ‖-(w ^ F)‖ < 1)
    rw [sub_neg_eq_add, add_comm 1] at hgs
    have hqba : complexQBracket (0 : ℂ) (a : ℂ) = 1 := by
      rw [complexQBracket_natCast, show a = (a - 1) + 1 by omega, QAnalogue.qInt_succ',
        zero_mul, add_zero]
    rw [modifiedPartialZetaC_def, modifiedPartialZetaSeriesC_def,
      ← (Function.Injective.tsum_eq emb.injective hsupp), hqba, Complex.one_cpow, mul_one,
      tsum_eq_single 0 (fun l hl ↦ by
        rw [zero_pow (Nat.mul_ne_zero (by omega : a ≠ 0) hl)]; ring),
      pow_zero, Ring.choose_zero_right, one_mul, mul_zero, pow_zero, mul_one,
      modifiedEulerPolyC_zero]
    have hg0 : ∀ k : ℕ, g (emb k) = (-1 : ℂ) ^ a * w ^ a * (-(w ^ F)) ^ k := fun k ↦ by
      change g (a + F * k) = _; dsimp only [g]
      have hpos : 0 < a + F * k := by omega
      have hq0k : QAnalogue.qInt (0 : ℂ) (a + F * k) = 1 := by
        rw [show a + F * k = (a + F * k - 1) + 1 by omega, QAnalogue.qInt_succ']
        simp
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hpos, by simp [Nat.add_mul_mod_self_left]⟩).elim,
        complexQBracket_natCast, hq0k, Complex.one_cpow, mul_one,
        pow_add, pow_mul (-1 : ℂ) F k, hF.neg_one_pow, pow_add, pow_mul w F k,
        neg_eq_neg_one_mul (w ^ F), mul_pow]; ring
    rw [tsum_congr hg0, tsum_mul_left, hgs.tsum_eq]; field_simp [hqF]
  have hq1 : 1 - q_α ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have hqa1 : 1 - q_α ^ a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖q_α ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [← h, norm_one] at hn; exact lt_irrefl 1 hn
  have hqF1 : 1 - q_α ^ F ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hn : ‖q_α ^ F‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hF.pos.ne'
    rw [← h, norm_one] at hn; exact lt_irrefl 1 hn
  let z : ℕ → ℂ := fun k ↦ q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a)
  have hbr_mul : ∀ k : ℕ, complexQBracket q_α ((a + F * k : ℕ) : ℂ) =
      complexQBracket q_α (a : ℂ) * (1 + z k) := fun k ↦ by
    simp only [complexQBracket_natCast, qInt_eq_div hq1, z]; rw [pow_add]
    field_simp [hq1, hqa1]; ring
  have hbin : ∀ k : ℕ, HasSum (fun l : ℕ ↦ Ring.choose (-s) l * z k ^ l) ((1 + z k) ^ (-s)) :=
    fun k ↦ by
      have hzk : z k ∈ Metric.eball (0 : ℂ) 1 := by
        rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
        exact (hz k).1.trans_lt hr1
      simpa only [zero_add] using
        ((Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hzk).congr_fun
          fun l ↦ by
            rw [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hr0 : 0 ≤ r := (norm_nonneg (z 0)).trans (hz 0).1
  let δ : ℝ := (1 - r) / (2 * r + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) (by positivity)
  have hρ_lt : (1 + δ) * r < 1 := by
    have h2 : δ * (2 * r + 1) = 1 - r := div_mul_cancel₀ _ (by positivity); nlinarith
  rcases ringChoose_neg_bounds ‖s‖ δ hδ with ⟨M₀, hM₀, hch⟩
  let F2 : ℕ × ℕ → ℂ := fun p ↦
    (-1 : ℂ) ^ p.1 * (w ^ F) ^ p.1 * (Ring.choose (-s) p.2 * z p.1 ^ p.2)
  have hF2_sum : Summable F2 := Summable.of_norm (((summable_geometric_of_lt_one (norm_nonneg _)
    hwF).mul_of_nonneg ((summable_geometric_of_lt_one (by positivity) hρ_lt).mul_left M₀)
    (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ by positivity)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ⟨k, l⟩ ↦ by
      dsimp only [F2]
      rw [norm_mul, norm_mul, norm_mul, norm_pow (-1 : ℂ) k, norm_neg, norm_one, one_pow, one_mul,
        norm_pow (w ^ F) k, norm_pow (z k) l]
      calc ‖w ^ F‖ ^ k * (‖Ring.choose (-s) l‖ * ‖z k‖ ^ l)
          ≤ ‖w ^ F‖ ^ k * (M₀ * ((1 + δ) * r) ^ l) := by
            rw [mul_pow, ← mul_assoc M₀]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hch l s le_rfl).2.1 (pow_le_pow_left₀ (norm_nonneg _) (hz k).1 l)
                (by positivity) (by positivity)) (pow_nonneg (norm_nonneg (w ^ F)) k)
        _ = _ := rfl)
  have hk_sum : ∀ k : ℕ, Summable fun l : ℕ ↦ F2 (k, l) := fun _ ↦
    hF2_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have hswap : ∑' k : ℕ, ∑' l : ℕ, F2 (k, l) = ∑' l : ℕ, ∑' k : ℕ, F2 (k, l) :=
    ((hF2_sum.tsum_prod' hk_sum).symm.trans (((Equiv.prodComm ℕ ℕ).tsum_eq F2).symm)).trans
      ((hF2_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod' fun _ ↦
        hF2_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
  have hl_eval : ∀ l : ℕ, ∑' k : ℕ, F2 (k, l) =
      (1 + q ^ F)⁻¹ * (Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        modifiedEulerPolyC (q ^ F) (q_α ^ F) (w ^ F) l 0) := fun l ↦ by
    have hzk_fac : ∀ k : ℕ, z k = q_α ^ a * (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) *
        QAnalogue.qInt (q_α ^ F) k := fun k ↦ by
      simp only [complexQBracket_natCast, qInt_eq_div hq1, qInt_eq_div hqF1, z, ← pow_mul,
        mul_comm F k]; field_simp [hq1, hqa1, hqF1]
    have heq := modifiedEulerSeriesC_eq_polyC (q ^ F) hwF (Ne.symm (sub_ne_zero.mp hqF1))
      (pow_ne_zero F hq0) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le) l 0
    rw [modifiedEulerSeriesC_def, modifiedDirichletEulerSeriesC_def] at heq
    have h1 : ∀ k : ℕ, (1 : DirichletCharacter ℂ 1) k = 1 :=
      fun _ ↦ MulChar.one_apply (isUnit_of_subsingleton _)
    simp_rw [h1, mul_one, zero_add, complexQBracket_natCast] at heq
    have hF2_l : ∀ k : ℕ, F2 (k, l) = Ring.choose (-s) l * q_α ^ (a * l) *
        (QAnalogue.qInt q_α F / complexQBracket q_α (a : ℂ)) ^ l *
        ((-1 : ℂ) ^ k * (w ^ F) ^ k * QAnalogue.qInt (q_α ^ F) k ^ l) := fun k ↦ by
      dsimp only [F2]; rw [hzk_fac k, mul_pow, mul_pow, pow_mul q_α a l]; ring
    rw [tsum_congr hF2_l, tsum_mul_left, ← heq]; field_simp [hqF]
  have hg_eval : ∀ k : ℕ, g (emb k) = (-1 : ℂ) ^ a * w ^ a * complexQBracket q_α (a : ℂ) ^ (-s) *
      ∑' l : ℕ, F2 (k, l) := fun k ↦ by
    change g (a + F * k) = _; dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by simp [Nat.add_mul_mod_self_left]⟩).elim,
      hbr_mul k, cpow_mul_of_re_pos hbr_re (hz k).2 (-s), ← (hbin k).tsum_eq,
      pow_add, pow_mul (-1 : ℂ) F k, hF.neg_one_pow, pow_add, pow_mul w F k,
      show ∑' l : ℕ, F2 (k, l) = (-1 : ℂ) ^ k * (w ^ F) ^ k *
        ∑' l : ℕ, Ring.choose (-s) l * z k ^ l from by
        dsimp only [F2]; exact (hbin k).summable.tsum_mul_left _]
    ring
  rw [modifiedPartialZetaSeriesC_def, modifiedPartialZetaC_def,
    ← (Function.Injective.tsum_eq emb.injective hsupp), tsum_congr hg_eval, tsum_mul_left,
    hswap, tsum_congr hl_eval, tsum_mul_left]
  ring

/-- Agreement of `modifiedPartialZetaC` with `modifiedPartialZetaSeriesC` on $\lVert w \rVert < 1$
when $\lVert q_\alpha \rVert < 1/3$ ($1 \le a \le F$, $F$ odd, $1 + q^F \ne 0$). -/
theorem modifiedPartialZetaC_eq_series_of_norm_lt_third {F a : ℕ} (hF : Odd F) (ha1 : 1 ≤ a)
    (haF : a ≤ F) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℂ} (hq : ‖q_α‖ < 1 / 3)
    (s : ℂ) :
    modifiedPartialZetaC F q q_α w s a = modifiedPartialZetaSeriesC F q q_α w s a := by
  have hq1 : ‖q_α‖ < 1 := hq.trans (by norm_num)
  have h1q_pos : 0 < 1 - ‖q_α‖ := sub_pos.mpr hq1
  have hbr_re : 0 < (complexQBracket q_α (a : ℂ)).re := by
    rw [complexQBracket_natCast, QAnalogue.qInt_def,
      show Finset.range a = insert 0 (Finset.Ico 1 a) by ext; simp; omega,
      Finset.sum_insert (by simp), pow_zero, Complex.add_re, Complex.one_re]
    have hsum_r : 1 + ∑ j ∈ Finset.Ico 1 a, ‖q_α‖ ^ j = ∑ j ∈ Finset.range a, ‖q_α‖ ^ j := by
      rw [show Finset.range a = insert 0 (Finset.Ico 1 a) by ext; simp; omega,
        Finset.sum_insert (by simp), pow_zero]
    have hgeom := geom_sum_eq (x := ‖q_α‖) hq1.ne a
    have hle : ∑ j ∈ Finset.Ico 1 a, ‖q_α‖ ^ j ≤ ‖q_α‖ / (1 - ‖q_α‖) := by
      have hsub : (‖q_α‖ ^ a - 1) / (‖q_α‖ - 1) = (1 - ‖q_α‖ ^ a) / (1 - ‖q_α‖) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have hbd : (1 - ‖q_α‖ ^ a) / (1 - ‖q_α‖) ≤ 1 / (1 - ‖q_α‖) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) h1q_pos.le
      have : ‖q_α‖ / (1 - ‖q_α‖) = 1 / (1 - ‖q_α‖) - 1 := by field_simp [h1q_pos.ne']; ring
      linarith
    have hlt : ‖∑ j ∈ Finset.Ico 1 a, q_α ^ j‖ < 1 / 2 :=
      ((norm_sum_le _ _).trans (by simpa only [norm_pow] using hle)).trans_lt
        (by rw [div_lt_div_iff₀ h1q_pos (by norm_num)]; linarith)
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (∑ j ∈ Finset.Ico 1 a, q_α ^ j))]
  refine modifiedPartialZetaC_eq_series_of_bounds hF ha1 haF hqF hw hq1 hbr_re
    (r := 2 * ‖q_α‖ / (1 - ‖q_α‖)) (by rw [div_lt_one h1q_pos]; linarith) (fun k ↦ ?_) s
  have h1a : 0 < 1 - ‖q_α‖ ^ a := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hq1 (by omega))
  have htri : 1 - ‖q_α‖ ^ a ≤ ‖1 - q_α ^ a‖ := by
    simpa only [norm_one, norm_pow] using norm_sub_norm_le (1 : ℂ) (q_α ^ a)
  have hnum : ‖1 - q_α ^ (F * k)‖ ≤ 2 := (norm_sub_le (1 : ℂ) _).trans
    (by rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q_α) hq1.le (n := F * k)])
  have hle : ‖q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a)‖ ≤ 2 * ‖q_α‖ / (1 - ‖q_α‖) := by
    rw [norm_div, norm_mul, norm_pow]
    calc _ ≤ ‖q_α‖ * 2 / (1 - ‖q_α‖ ^ a) := div_le_div₀ (by positivity)
          (mul_le_mul (pow_le_of_le_one (norm_nonneg _) hq1.le (by omega)) hnum (norm_nonneg _)
            (norm_nonneg _)) h1a htri
      _ ≤ 2 * ‖q_α‖ / (1 - ‖q_α‖) := by
          rw [mul_comm ‖q_α‖ 2]; exact div_le_div₀ (by positivity) le_rfl h1q_pos
            (sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hq1.le (by omega)) 1)
  have hlt1 : 2 * ‖q_α‖ / (1 - ‖q_α‖) < 1 := by rw [div_lt_one h1q_pos]; linarith
  rw [Complex.add_re, Complex.one_re]
  exact ⟨hle, by
    linarith [neg_le_of_abs_le
      (Complex.abs_re_le_norm (q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a))),
      hle.trans_lt hlt1]⟩

/-- Agreement of `modifiedPartialZetaC` with `modifiedPartialZetaSeriesC` on $\lVert w \rVert < 1$
when $0 < q_\alpha < 1/2$ ($1 \le a \le F$, $F$ odd, $1 + q^F \ne 0$). -/
theorem modifiedPartialZetaC_eq_series_ofReal_lt_half {F a : ℕ} (hF : Odd F) (ha1 : 1 ≤ a)
    (haF : a ≤ F) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℝ} (hq_pos : 0 < q_α)
    (hq_lt : q_α < 1 / 2) (s : ℂ) :
    modifiedPartialZetaC F q (q_α : ℂ) w s a = modifiedPartialZetaSeriesC F q (q_α : ℂ) w s a := by
  have hq1 : q_α < 1 := hq_lt.trans (by norm_num)
  refine modifiedPartialZetaC_eq_series_of_bounds hF ha1 haF hqF hw
    (by rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq1)
    (re_complexQBracket_pos hq_pos hq1 (Nat.cast_pos.mpr ha1))
    (r := q_α / (1 - q_α)) (by rw [div_lt_one (sub_pos.mpr hq1)]; linarith) (fun k ↦ ?_) s
  have h1a : 0 < 1 - q_α ^ a := sub_pos.mpr (pow_lt_one₀ hq_pos.le hq1 (by omega))
  have hnn : 0 ≤ q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a) :=
    div_nonneg (mul_nonneg (pow_nonneg hq_pos.le _) (sub_nonneg.mpr (pow_le_one₀ hq_pos.le hq1.le)))
      h1a.le
  rw [show (q_α : ℂ) ^ a * (1 - (q_α : ℂ) ^ (F * k)) / (1 - (q_α : ℂ) ^ a) =
      (((q_α ^ a * (1 - q_α ^ (F * k)) / (1 - q_α ^ a) : ℝ)) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg hnn, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  refine ⟨?_, by linarith⟩
  calc _ ≤ q_α * 1 / (1 - q_α ^ a) := div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_of_le_one hq_pos.le hq1.le (by omega))
          (sub_le_self 1 (pow_nonneg hq_pos.le _)) (sub_nonneg.mpr (pow_le_one₀ hq_pos.le hq1.le))
          hq_pos.le) h1a.le
    _ ≤ q_α / (1 - q_α) := by
        rw [mul_one]; exact div_le_div₀ hq_pos.le le_rfl (sub_pos.mpr hq1)
          (sub_le_sub_left (pow_le_of_le_one hq_pos.le hq1.le (by omega)) 1)

/-- Agreement of `modifiedDirichletLFunctionC` with `modifiedDirichletLFunctionSeriesC` on
$\lVert w \rVert < 1$ for $\lVert q_\alpha \rVert < 1/3$ ($F$ odd, $d \mid F$). -/
theorem modifiedDirichletLFunctionC_eq_series_of_norm_lt_third {d F : ℕ} (hF : Odd F) (hdF : d ∣ F)
    (χ : DirichletCharacter ℂ d) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℂ}
    (hq : ‖q_α‖ < 1 / 3) (s : ℂ) :
    modifiedDirichletLFunctionC χ F q q_α w s = modifiedDirichletLFunctionSeriesC χ q q_α w s := by
  rw [modifiedDirichletLFunctionC_def,
    (modifiedDirichletLFunctionSeriesC_eq_sum_partialZeta hF.pos hdF χ q hw
      (hq.trans (by norm_num)) s).2]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haF⟩
    rw [modifiedPartialZetaC_eq_series_of_norm_lt_third hF ha1 haF hqF hw hq s]

/-- Agreement of `modifiedDirichletLFunctionC` with `modifiedDirichletLFunctionSeriesC` on
$\lVert w \rVert < 1$ for $0 < q_\alpha < 1/2$ ($F$ odd, $d \mid F$). -/
theorem modifiedDirichletLFunctionC_eq_series_ofReal_lt_half {d F : ℕ} (hF : Odd F) (hdF : d ∣ F)
    (χ : DirichletCharacter ℂ d) {q w : ℂ} (hqF : 1 + q ^ F ≠ 0) (hw : ‖w‖ < 1) {q_α : ℝ}
    (hq_pos : 0 < q_α) (hq_lt : q_α < 1 / 2) (s : ℂ) :
    modifiedDirichletLFunctionC χ F q (q_α : ℂ) w s =
      modifiedDirichletLFunctionSeriesC χ q (q_α : ℂ) w s := by
  have hq1 : ‖(q_α : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]; exact hq_lt.trans (by norm_num)
  rw [modifiedDirichletLFunctionC_def,
    (modifiedDirichletLFunctionSeriesC_eq_sum_partialZeta hF.pos hdF χ q hw hq1 s).2]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rcases Finset.mem_Icc.mp ha with ⟨ha1, haF⟩
    rw [modifiedPartialZetaC_eq_series_ofReal_lt_half hF ha1 haF hqF hw hq_pos hq_lt s]

end BinomialAnalyticContinuation

end Papers.arxiv_1201_5490

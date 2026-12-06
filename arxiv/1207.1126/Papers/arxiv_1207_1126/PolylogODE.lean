module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_1207_1126.HypergeometricFoundations

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Combinatorial Stirling Identities and the Polylogarithm Differential Equation

This module formalizes Stirling and $r$-restricted Stirling combinatorics, the Euler operator
expansion, the $(n + 1)$-th order polylogarithm differential equation, the Appendix $p = q + 1$
hypergeometric differential equation, and the particular-integral kernel $G_n(t)$ of the
polylogarithm ODE from Stephen Crowley's preprint *Two New Zeta Constants: Fractal String,
Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function* (`arXiv:1207.1126v1`).

## Main declarations

- **Stirling combinatorics**: `Papers.arxiv_1207_1126.stirlingSecond_eq_alternating_sum`,
  `Papers.arxiv_1207_1126.stirlingSecond_eq_gamma_sum`,
  `Papers.arxiv_1207_1126.stirlingSecond_eq_generalized`,
  `Papers.arxiv_1207_1126.balanceExcess_stirlingSecond`,
  `Papers.arxiv_1207_1126.rStirlingSecond`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_eq_sub`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_int_eq_sub`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_eq_sum`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_eq_sum_factorial`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_four_two`,
  `Papers.arxiv_1207_1126.rStirlingSecond_recurrence_branch_ne`,
  `Papers.arxiv_1207_1126.rStirlingSecond_two_eq354_literal_ne`.
- **Euler operator expansion & `polylogDiffOp`**: `Papers.arxiv_1207_1126.eulerThetaOpReal`,
  `Papers.arxiv_1207_1126.iterEulerThetaOpReal`,
  `Papers.arxiv_1207_1126.iterEulerThetaOp_eq_sum_stirlingSecond`,
  `Papers.arxiv_1207_1126.iterEulerThetaOpReal_eq_sum_stirlingSecond`,
  `Papers.arxiv_1207_1126.differentiableAt_iterEulerThetaOpReal`,
  `Papers.arxiv_1207_1126.evalThetaOp_eq_sum_stirlingSecond`,
  `Papers.arxiv_1207_1126.polylogDiffOp`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal`, `Papers.arxiv_1207_1126.polylogDiffOp_zero_eq`,
  `Papers.arxiv_1207_1126.mul_sq_polylogDiffOp_eq`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal_zero_eq`,
  `Papers.arxiv_1207_1126.mul_sq_polylogDiffOpReal_eq`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal_comp_ofReal`.
- **Appendix $p = q + 1$ & $\mathrm{Li}_n^F$ ODE**: `Papers.arxiv_1207_1126.hgLeftCoeff`,
  `Papers.arxiv_1207_1126.hgRightCoeff`,
  `Papers.arxiv_1207_1126.hypergeometricDiffOp_generalized_eq_zero`,
  `Papers.arxiv_1207_1126.hypergeometricDiffOp_cons_one_eq_expanded`,
  `Papers.arxiv_1207_1126.hypergeometricDiffOp_eq1641_literal_ne`,
  `Papers.arxiv_1207_1126.polylogDiffOp_polylogHG_eq_zero`.
- **Particular-integral kernel $G_n(t)$**: `Papers.arxiv_1207_1126.polylogGenSolG`,
  `Papers.arxiv_1207_1126.polylogGenSolG_two_eq_reflection`,
  `Papers.arxiv_1207_1126.polylogGenSolG_add_two_ofReal`,
  `Papers.arxiv_1207_1126.hasDerivAt_polylogGenSolG_one_ofReal`,
  `Papers.arxiv_1207_1126.hasDerivAt_polylogGenSolG_ofReal`,
  `Papers.arxiv_1207_1126.contDiffAt_polylogGenSolG_ofReal`.

## Source correspondence

- `TwoNewZetaConstants.tex`: Section 1.1.4 (Eqs (18)–(24)) and
  Appendix Section 4.1.1 (Eqs (119)–(120)).

## Formalization notes

- In Section 1.1.4, Eq (19), the $r$-Stirling recurrence, the third branch guard prints $n > r$
  instead of $k > r$; formalized on $k > r$ and witnessed by
  `rStirlingSecond_recurrence_branch_ne`.
- In Section 1.1.4, Eq (20), the explicit $2$-Stirling binomial sums, the printed formulas
  transpose $k$ and
  $n$, witnessed by `rStirlingSecond_two_eq354_literal_ne`.
- In Appendix Section 4.1.1's expanded $p = q + 1$ form in Eq (120), the preprint omits
  $(t - 1)$ on $t^q f^{(q+1)}(t)$ and reuses $a_n, b_n$; repaired in
  `hypergeometricDiffOp_cons_one_eq_expanded`, witnessed in
  `hypergeometricDiffOp_eq1641_literal_ne`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Stirling Numbers of the Second Kind and $r$-Restricted Stirling Numbers -/
section StirlingCombinatorics

private lemma ascPochhammer_eval_one_local {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (1 : R) = (k ! : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_two_local {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (2 : R) = ((k + 1)! : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

private lemma ascPochhammer_eval_one_sub_nat {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (ascPochhammer ℝ j).eval (1 - (n : ℝ)) =
      if j ≤ n - 1 then (-1 : ℝ) ^ j * (j ! : ℝ) * ((n - 1).choose j : ℝ) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih]
    by_cases hj : j + 1 ≤ n - 1
    · have hj0 : j ≤ n - 1 := by omega
      simp only [hj0, hj, ↓reduceIte]
      have hch : (n - 1).choose (j + 1) * (j + 1) = (n - 1).choose j * (n - 1 - j) := by
        linarith [Nat.choose_succ_right_eq (n - 1) j]
      have hchr : ((n - 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          ((n - 1).choose j : ℝ) * ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast hch
      rw [Nat.cast_sub hj0, Nat.cast_sub hn, Nat.cast_one] at hchr
      rw [pow_succ, Nat.factorial_succ]; push_cast
      linear_combination (-1 : ℝ) ^ j * (j ! : ℝ) * hchr
    · by_cases hj' : j ≤ n - 1
      · have hjeq : j = n - 1 := by omega
        subst hjeq
        simp only [le_rfl, hj, ↓reduceIte, Nat.cast_sub hn, Nat.cast_one]; ring
      · simp [hj, hj']

private lemma stirlingSecond_int_sum (k n : ℕ) :
    (Nat.stirlingSecond k n : ℤ) * (n ! : ℤ) =
      ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (j : ℤ) ^ k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.stirlingSecond_zero_succ, Nat.cast_zero, zero_mul]
      have h0 := Commute.add_pow (Commute.all (1 : ℤ) (-1)) (n + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero n)] at h0
      rw [h0]; exact sum_congr rfl fun _ _ ↦ by ring
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h1 := ih (n + 1); have h2 := ih n
      have hsum : ∑ j ∈ range (n + 2), (-1 : ℤ) ^ (n + 1 - j) * ((n + 1).choose j : ℤ) *
            (j : ℤ) ^ (k + 1) = (n + 1 : ℤ) * ∑ i ∈ range (n + 1),
            (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * ((i + 1 : ℤ) ^ k) := by
        rw [sum_range_succ' _ (n + 1)]
        simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hch : ((i : ℤ) + 1) * ((n + 1).choose (i + 1) : ℤ) =
            ((n : ℤ) + 1) * (n.choose i : ℤ) := by
          exact_mod_cast (show (i + 1) * (n + 1).choose (i + 1) = (n + 1) * n.choose i by
            linarith [Nat.add_one_mul_choose_eq n i])
        rw [Nat.succ_sub_succ, pow_succ' ((i + 1 : ℕ) : ℤ) k]; push_cast
        linear_combination (-1 : ℤ) ^ (n - i) * (i + 1 : ℤ) ^ k * hch
      have hpas : ∑ j ∈ range (n + 2), (-1 : ℤ) ^ (n + 1 - j) * ((n + 1).choose j : ℤ) *
            (j : ℤ) ^ k = (-1 : ℤ) ^ (n + 1) * (0 : ℤ) ^ k +
            (∑ i ∈ range (n + 1),
              (-1 : ℤ) ^ (n - i) * (n.choose (i + 1) : ℤ) * ((i + 1 : ℤ) ^ k)) +
            ∑ i ∈ range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * ((i + 1 : ℤ) ^ k) := by
        rw [sum_range_succ' _ (n + 1), add_comm _ ((-1 : ℤ) ^ (n + 1 - 0) * _ * _)]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          add_assoc]
        congr 1; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ]; push_cast; ring
      have ha : (-1 : ℤ) ^ (n + 1) * (0 : ℤ) ^ k +
          ∑ i ∈ range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose (i + 1) : ℤ) * ((i + 1 : ℤ) ^ k) =
          ∑ j ∈ range (n + 2), (-1 : ℤ) ^ (n + 1 - j) * (n.choose j : ℤ) * (j : ℤ) ^ k := by
        rw [sum_range_succ' _ (n + 1), add_comm]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
        congr 1; exact sum_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ]; push_cast; rfl
      have hb : ∑ j ∈ range (n + 2), (-1 : ℤ) ^ (n + 1 - j) * (n.choose j : ℤ) * (j : ℤ) ^ k =
          -∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * (j : ℤ) ^ k := by
        rw [sum_range_succ _ (n + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, mul_zero, zero_mul, add_zero, ← sum_neg_distrib]
        exact sum_congr rfl fun j hj ↦ by
          rw [show n + 1 - j = (n - j) + 1 by have := mem_range.mp hj; omega, pow_succ]; ring
      have h1' : (n + 1 : ℤ) * ((Nat.stirlingSecond k (n + 1) : ℤ) * (n ! : ℤ)) =
          ∑ j ∈ range (n + 2), (-1 : ℤ) ^ (n + 1 - j) * ((n + 1).choose j : ℤ) * (j : ℤ) ^ k := by
        rw [Nat.factorial_succ] at h1; push_cast at h1; linarith
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]; push_cast
      have hrec : ((n : ℤ) + 1) * (Nat.stirlingSecond k (n + 1) : ℤ) * (n ! : ℤ) +
          (Nat.stirlingSecond k n : ℤ) * (n ! : ℤ) =
          ∑ i ∈ range (n + 1), (-1 : ℤ) ^ (n - i) * (n.choose i : ℤ) * ((i + 1 : ℤ) ^ k) := by
        linear_combination h1' + h2 + hpas + ha + hb
      rw [show n + 1 + 1 = n + 2 from rfl, hsum, ← hrec]; ring

/-- Alternating binomial sum formula for the Stirling numbers of the second kind. -/
theorem stirlingSecond_eq_alternating_sum (k n : ℕ) :
    (Nat.stirlingSecond k n : ℝ) = ∑ j ∈ range (n + 1),
      ((j : ℝ) ^ k / ((n ! : ℝ) * (-1 : ℝ) ^ (n - j))) * (n.choose j : ℝ) := by
  have hz := congrArg (Int.cast (R := ℝ)) (stirlingSecond_int_sum k n); push_cast at hz
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac; rw [hz, sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
  have hsq : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (n - j) = 1 := by rw [← mul_pow]; norm_num
  field_simp [hfac, pow_ne_zero (n - j) (by norm_num : (-1 : ℝ) ≠ 0)]
  linear_combination (j : ℝ) ^ k * (n.choose j : ℝ) * hsq

/-- Gamma-function alternating sum for the Stirling numbers of the second kind. -/
theorem stirlingSecond_eq_gamma_sum (k n : ℕ) :
    (Nat.stirlingSecond k n : ℝ) = ∑ j ∈ range (n + 1),
      (j : ℝ) ^ k * (-1 : ℝ) ^ (n - j) /
        (Real.Gamma (j + 1) * Real.Gamma ((n - j : ℕ) + 1)) := by
  have hz := congrArg (Int.cast (R := ℝ)) (stirlingSecond_int_sum k n); push_cast at hz
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfac; rw [hz, sum_mul]; refine sum_congr rfl fun j hj ↦ ?_
  rw [Real.Gamma_nat_eq_factorial j, Real.Gamma_nat_eq_factorial (n - j)]
  have hch : (n.choose j : ℝ) * (j ! : ℝ) * ((n - j)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hj))
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))))]
  linear_combination (-1 : ℝ) ^ (n - j) * (j : ℝ) ^ k * hch

/-- Hypergeometric representation of `{k \atop n}` for `1 ≤ k` and `1 ≤ n`. -/
theorem stirlingSecond_eq_generalized {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Nat.stirlingSecond k n : ℝ) = ((-1 : ℝ) ^ (n + 1) / Real.Gamma (n : ℝ)) *
      Hypergeometric.generalized (Fin.cons (1 - (n : ℝ)) (constVec (2 : ℝ) (k - 1)))
        (constVec (1 : ℝ) (k - 1)) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
  have hgamma : Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hcoeff : ∀ j : ℕ, Hypergeometric.generalizedCoeff
      (Fin.cons (1 - (n : ℝ)) (constVec (2 : ℝ) m)) (constVec (1 : ℝ) m) 1 j =
      if j ≤ n - 1 then (-1 : ℝ) ^ j * ((n - 1).choose j : ℝ) * ((j + 1 : ℝ) ^ m) else 0 := by
    intro j; rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, constVec_apply, ascPochhammer_eval_one_local,
      ascPochhammer_eval_two_local, prod_const, card_univ, Fintype.card_fin, one_pow, mul_one,
      ascPochhammer_eval_one_sub_nat hn j]
    split_ifs with hj
    · rw [show ((j + 1)! : ℝ) = (j + 1 : ℝ) * (j ! : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring, mul_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    · simp
  have htsum : (∑' j : ℕ, Hypergeometric.generalizedCoeff
        (Fin.cons (1 - (n : ℝ)) (constVec (2 : ℝ) m)) (constVec (1 : ℝ) m) 1 j) =
      ∑ j ∈ range n, (-1 : ℝ) ^ j * ((n - 1).choose j : ℝ) * ((j + 1 : ℝ) ^ m) := by
    rw [tsum_eq_sum (s := range n)]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n - 1 := by have := mem_range.mp hj; omega
      simp only [hcoeff j, hj', ↓reduceIte]
    · intro j hj
      have hj' : ¬ j ≤ n - 1 := by rw [Finset.mem_range] at hj; omega
      simp only [hcoeff j, hj', ↓reduceIte]
  rw [Hypergeometric.generalized_def, htsum, hgamma]
  have hz := congrArg (Int.cast (R := ℝ)) (stirlingSecond_int_sum (m + 1) n); push_cast at hz
  have hn1f : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
  have hfac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    cases n with | zero => omega | succ r => exact_mod_cast Nat.factorial_succ r
  apply mul_right_cancel₀ (mul_ne_zero hn0 hn1f); rw [← hfac, hz]
  have hsum_shift :
      ∑ j ∈ range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (j : ℝ) ^ (m + 1) =
        (n : ℝ) * (-1 : ℝ) ^ (n + 1) *
          ∑ j ∈ range n, (-1 : ℝ) ^ j * ((n - 1).choose j : ℝ) * ((j + 1 : ℝ) ^ m) := by
    rw [sum_range_succ' _ n]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := mem_range.mp hj
    have hch_r : (j + 1 : ℝ) * (n.choose (j + 1) : ℝ) = (n : ℝ) * ((n - 1).choose j : ℝ) := by
      exact_mod_cast (show (j + 1) * n.choose (j + 1) = n * (n - 1).choose j by
        cases n with
        | zero => omega
        | succ r => rw [Nat.add_sub_cancel]; linarith [Nat.add_one_mul_choose_eq r j])
    have hpow_sign : (-1 : ℝ) ^ (n - (j + 1)) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ j := by
      have h2 : (-1 : ℝ) ^ (n - (j + 1)) * (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      rw [pow_succ _ j] at h2; rw [pow_succ _ n]
      linear_combination -((-1 : ℝ) ^ j) * h2 - (-1 : ℝ) ^ (n - (j + 1)) * hsq
    rw [hpow_sign, pow_succ' ((j + 1 : ℕ) : ℝ) m]; push_cast
    linear_combination (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ j * (j + 1 : ℝ) ^ m * hch_r
  rw [hsum_shift]; field_simp [hn1f]; rw [hfac]; ring

/-- Balance excess of the `_kF_{k - 1}` representation of `{k \atop n}`. -/
theorem balanceExcess_stirlingSecond {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Hypergeometric.balanceExcess
        (Fin.cons (1 - (n : ℂ)) (constVec (2 : ℂ) (k - 1))) (constVec (1 : ℂ) (k - 1)) =
      (n : ℂ) - (k : ℂ) := by
  rw [Hypergeometric.balanceExcess_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, constVec_apply, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]; ring

/-- The `r`-restricted Stirling numbers of the second kind `{k \atop n}_r` (`k > r` recursion). -/
def rStirlingSecond (r : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if r = 0 ∧ n = 0 then 1 else 0
  | k + 1, n => if k + 1 < r then 0 else if k + 1 = r then if n = r then 1 else 0
      else n * rStirlingSecond r k n + (if n = 0 then 0 else rStirlingSecond r k (n - 1))

/-- Definitional expansion of `rStirlingSecond`. -/
theorem rStirlingSecond_def (r k n : ℕ) :
    rStirlingSecond r k n = match k with
      | 0 => if r = 0 ∧ n = 0 then 1 else 0
      | k + 1 => if k + 1 < r then 0 else if k + 1 = r then if n = r then 1 else 0
          else n * rStirlingSecond r k n +
            (if n = 0 then 0 else rStirlingSecond r k (n - 1)) := by cases k <;> rfl

/-- `rStirlingSecond r k n` vanishes when `k < r`. -/
@[simp, grind =] theorem rStirlingSecond_of_lt {r k n : ℕ} (h : k < r) :
    rStirlingSecond r k n = 0 := by cases k <;> simp [rStirlingSecond_def, h, show r ≠ 0 by omega]

/-- Diagonal boundary value `rStirlingSecond r r n`. -/
@[simp, grind =] theorem rStirlingSecond_self (r n : ℕ) :
    rStirlingSecond r r n = if n = r then 1 else 0 := by cases r <;> simp [rStirlingSecond_def]

/-- Step recursion for `rStirlingSecond r (k + 1) n` when `r ≤ k`. -/
@[simp, grind =] theorem rStirlingSecond_succ_of_le {r k n : ℕ} (h : r ≤ k) :
    rStirlingSecond r (k + 1) n =
      n * rStirlingSecond r k n + (if n = 0 then 0 else rStirlingSecond r k (n - 1)) := by
  rw [rStirlingSecond_def]; simp [show ¬ k + 1 < r by omega, show k + 1 ≠ r by omega]

/-- Positive-column recursion for `rStirlingSecond r (k + 1) (n + 1)` when `r ≤ k`. -/
@[grind =] theorem rStirlingSecond_succ_succ_of_le {r k n : ℕ} (h : r ≤ k) :
    rStirlingSecond r (k + 1) (n + 1) =
      (n + 1) * rStirlingSecond r k (n + 1) + rStirlingSecond r k n := by
  rw [rStirlingSecond_succ_of_le h]; simp

/-- Zero-column vanishing `rStirlingSecond r k 0 = 0` for `1 ≤ r`. -/
@[simp] theorem rStirlingSecond_zero_right {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    rStirlingSecond r k 0 = 0 := by
  induction k with
  | zero => exact rStirlingSecond_of_lt hr
  | succ k _ =>
    by_cases hlt : k + 1 < r
    · exact rStirlingSecond_of_lt hlt
    · by_cases heq : k + 1 = r
      · rw [heq, rStirlingSecond_self]; simp [show 0 ≠ r by omega]
      · simp [rStirlingSecond_succ_of_le (by omega : r ≤ k)]

private lemma stirlingSecond_mono_left {k n : ℕ} (hk : 2 ≤ k) :
    Nat.stirlingSecond (k - 1) n ≤ Nat.stirlingSecond k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [show m + 2 - 1 = m + 1 by omega]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.stirlingSecond_succ_succ]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_right _ _)

/-- Fundamental difference identity: `{k \atop n}_2 = {k \atop n} - {k - 1 \atop n}` for `2 ≤ k`. -/
theorem rStirlingSecond_two_eq_sub {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    rStirlingSecond 2 k n = Nat.stirlingSecond k n - Nat.stirlingSecond (k - 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing n with
  | zero => rcases n with _ | _ | _ | _ <;> simp [Nat.stirlingSecond]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega]
    cases n with
    | zero =>
      rw [rStirlingSecond_zero_right (by omega), Nat.add_sub_cancel,
        Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_succ_zero]
    | succ n =>
      rw [rStirlingSecond_succ_succ_of_le (by omega : 2 ≤ m + 2), ih (n + 1), ih n,
        Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
      have h1 := stirlingSecond_mono_left (k := m + 2) (n := n + 1) (by omega)
      have h2 := stirlingSecond_mono_left (k := m + 2) (n := n) (by omega)
      have h3 := stirlingSecond_mono_left (k := m + 2 + 1) (n := n + 1) (by omega)
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at h1 h2 h3
      zify [h1, h2, h3]
      rw [Nat.stirlingSecond_succ_succ (m + 2) n, Nat.stirlingSecond_succ_succ (m + 1) n]
      push_cast; ring

/-- Integer-valued difference identity for `2`-restricted Stirling numbers (`2 ≤ k`). -/
theorem rStirlingSecond_two_int_eq_sub {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (rStirlingSecond 2 k n : ℤ) =
      (Nat.stirlingSecond k n : ℤ) - (Nat.stirlingSecond (k - 1) n : ℤ) := by
  rw [rStirlingSecond_two_eq_sub hk n]; zify [stirlingSecond_mono_left hk]

/-- Repaired explicit binomial sum for `2`-restricted Stirling numbers (`2 ≤ k`, `2 ≤ n`). -/
theorem rStirlingSecond_two_eq_sum {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (rStirlingSecond 2 k n : ℝ) = (1 / ((n - 2)! : ℝ)) * ∑ j ∈ range (n - 1),
      (-1 : ℝ) ^ (n - 2 - j) * ((n - 2).choose j : ℝ) * ((j + 2 : ℝ) ^ (k - 2)) := by
  have hint := congrArg (Int.cast (R := ℝ)) (rStirlingSecond_two_int_eq_sub hk n); push_cast at hint
  have hS1 := congrArg (Int.cast (R := ℝ)) (stirlingSecond_int_sum k n); push_cast at hS1
  have hS2 := congrArg (Int.cast (R := ℝ)) (stirlingSecond_int_sum (k - 1) n); push_cast at hS2
  have hfac_n2 : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  have hfac_rel : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.add_sub_cancel]; push_cast; ring
  have hsum_diff : (∑ j ∈ range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (j : ℝ) ^ k) -
      (∑ j ∈ range (n + 1), (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * (j : ℝ) ^ (k - 1)) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ∑ j ∈ range (n - 1),
        (-1 : ℝ) ^ (n - 2 - j) * ((n - 2).choose j : ℝ) * ((j + 2 : ℝ) ^ (k - 2)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, show r + 2 - 1 = r + 1 by omega]
    rw [← sum_sub_distrib, sum_range_succ' _ (m + 2), sum_range_succ' _ (m + 1)]
    have h0 : (-1 : ℝ) ^ (m + 2 - 0) * ((m + 2).choose 0 : ℝ) * (0 : ℝ) ^ (r + 2) -
        (-1 : ℝ) ^ (m + 2 - 0) * ((m + 2).choose 0 : ℝ) * (0 : ℝ) ^ (r + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    have h1 : (-1 : ℝ) ^ (m + 2 - 1) * ((m + 2).choose 1 : ℝ) * (1 : ℝ) ^ (r + 2) -
        (-1 : ℝ) ^ (m + 2 - 1) * ((m + 2).choose 1 : ℝ) * (1 : ℝ) ^ (r + 1) = 0 := by simp
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add, zero_add] at h0 h1 ⊢
    rw [h0, add_zero, h1, add_zero, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    have hch1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have hch2 := Nat.add_one_mul_choose_eq m j
    have hch : (j + 2 : ℝ) * (j + 1 : ℝ) * ((m + 2).choose (j + 2) : ℝ) =
        (m + 2 : ℝ) * (m + 1 : ℝ) * (m.choose j : ℝ) := by
      exact_mod_cast (show (j + 2) * (j + 1) * (m + 2).choose (j + 2) =
        (m + 2) * (m + 1) * m.choose j by nlinarith)
    have hp1 : ((j : ℝ) + 1 + 1) ^ (r + 2) - ((j : ℝ) + 1 + 1) ^ (r + 1) =
        (j + 2 : ℝ) * (j + 1 : ℝ) * ((j + 2 : ℝ) ^ r) := by
      rw [show (j : ℝ) + 1 + 1 = (j + 2 : ℝ) by ring, pow_succ, pow_succ]; ring
    rw [show m + 2 - (j + 1 + 1) = m - j by omega, show j + 1 + 1 = j + 2 by omega,
      show (-1 : ℝ) ^ (m - j) * ((m + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 1 + 1) ^ (r + 2) -
        (-1 : ℝ) ^ (m - j) * ((m + 2).choose (j + 2) : ℝ) * ((j : ℝ) + 1 + 1) ^ (r + 1) =
        (-1 : ℝ) ^ (m - j) * ((m + 2).choose (j + 2) : ℝ) *
          (((j : ℝ) + 1 + 1) ^ (r + 2) - ((j : ℝ) + 1 + 1) ^ (r + 1)) by ring, hp1]
    linear_combination (-1 : ℝ) ^ (m - j) * (j + 2 : ℝ) ^ r * hch
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  calc (rStirlingSecond 2 k n : ℝ) * (n ! : ℝ)
      = (Nat.stirlingSecond k n : ℝ) * (n ! : ℝ) -
          (Nat.stirlingSecond (k - 1) n : ℝ) * (n ! : ℝ) := by linear_combination (n ! : ℝ) * hint
    _ = _ := by rw [hS1, hS2, hsum_diff, hfac_rel]; field_simp [hfac_n2]

/-- Repaired factorial alternating sum for `2`-restricted Stirling numbers (`2 ≤ k`, `2 ≤ n`). -/
theorem rStirlingSecond_two_eq_sum_factorial {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (rStirlingSecond 2 k n : ℝ) = (-1 : ℝ) ^ n * ∑ j ∈ range (n - 1),
      ((j + 2 : ℝ) ^ (k - 2) * (-1 : ℝ) ^ j) / ((j ! : ℝ) * ((n - 2 - j)! : ℝ)) := by
  rw [rStirlingSecond_two_eq_sum hk hn, mul_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n - 2 := by have := mem_range.mp hj; omega
  have hch : ((n - 2).choose j : ℝ) * (j ! : ℝ) * ((n - 2 - j)! : ℝ) = ((n - 2)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  have hfac_n2 : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  have hsign : (-1 : ℝ) ^ (n - 2 - j) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j := by
    have hmul : (-1 : ℝ) ^ (n - 2 - j) * (-1 : ℝ) ^ j * (-1 : ℝ) ^ 2 = (-1 : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, show n - 2 - j + j + 2 = n by omega]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    norm_num at hmul; linear_combination (-1 : ℝ) ^ j * hmul - (-1 : ℝ) ^ (n - 2 - j) * hsq
  rw [hsign, one_div, inv_mul_eq_div, mul_div_assoc', div_eq_div_iff hfac_n2
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 - j))))]
  linear_combination (-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (j + 2 : ℝ) ^ (k - 2) * hch

/-- Concrete value `{4 \atop 2}_2 = 4`. -/
theorem rStirlingSecond_two_four_two : rStirlingSecond 2 4 2 = 4 := by decide

/-- Counterexample showing that replacing the recursive branch guard `k > r` by `n > r` in the
`r`-Stirling recurrence fails at `(r, k, n) = (2, 3, 2)`: `{3 \atop 2}_2 = 2`, while the literal
guard `2 > 2` is false and evaluates the fallback branch to `0`. -/
theorem rStirlingSecond_recurrence_branch_ne :
    rStirlingSecond 2 3 2 = 2 ∧ ¬ (2 > 2) ∧
      rStirlingSecond 2 3 2 ≠
        if 3 < 2 then 0 else if 3 = 2 then 1
        else if 2 > 2 then 2 * rStirlingSecond 2 2 2 + rStirlingSecond 2 2 1 else 0 := by
  decide

/-- Counterexample showing that the preprint's transposed explicit `2`-Stirling binomial sum
(swapping `k` and `n`) fails at `k = 4, n = 2`. -/
theorem rStirlingSecond_two_eq354_literal_ne :
    (rStirlingSecond 2 4 2 : ℝ) ≠ (1 / ((4 - 2 : ℕ)! : ℝ)) * ∑ j ∈ range (4 - 1),
      (-1 : ℝ) ^ (4 - 2 - j) * ((4 - 2).choose j : ℝ) * ((j + 2 : ℝ) ^ (2 - 2)) := by
  rw [rStirlingSecond_two_four_two]; norm_num [Finset.sum_range_succ, Nat.factorial]

end StirlingCombinatorics

/-! ### 2. Euler Operator Stirling Expansion and the Polylogarithm Differential Operator -/
section EulerOperatorAndPolylogODE

/-- Real-variable Euler differential operator `(θ_ℝ f)(t) = t * deriv f t` on `f : ℝ → ℂ`. -/
noncomputable def eulerThetaOpReal (f : ℝ → ℂ) (t : ℝ) : ℂ := (t : ℂ) * deriv f t

/-- Definitional expansion of `eulerThetaOpReal`. -/
theorem eulerThetaOpReal_def (f : ℝ → ℂ) :
    eulerThetaOpReal f = fun t : ℝ ↦ (t : ℂ) * deriv f t := rfl

/-- Pointwise evaluation of `eulerThetaOpReal`. -/
@[simp, grind =] theorem eulerThetaOpReal_apply (f : ℝ → ℂ) (t : ℝ) :
    eulerThetaOpReal f t = (t : ℂ) * deriv f t := rfl

/-- The `k`-th iterate `θ_ℝ^k` of the real-variable Euler differential operator. -/
noncomputable def iterEulerThetaOpReal (k : ℕ) (f : ℝ → ℂ) : ℝ → ℂ := eulerThetaOpReal^[k] f

/-- Definitional expansion of `iterEulerThetaOpReal`. -/
theorem iterEulerThetaOpReal_def (k : ℕ) (f : ℝ → ℂ) :
    iterEulerThetaOpReal k f = eulerThetaOpReal^[k] f := rfl

/-- Zeroth iterate of `eulerThetaOpReal`. -/
@[simp, grind =] theorem iterEulerThetaOpReal_zero (f : ℝ → ℂ) :
    iterEulerThetaOpReal 0 f = f := rfl

/-- Successor iterate of `eulerThetaOpReal`. -/
@[simp, grind =] theorem iterEulerThetaOpReal_succ (k : ℕ) (f : ℝ → ℂ) :
    iterEulerThetaOpReal (k + 1) f = eulerThetaOpReal (iterEulerThetaOpReal k f) :=
  Function.iterate_succ_apply' eulerThetaOpReal k f

private noncomputable def thetaK {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (f : 𝕜 → ℂ) (t : 𝕜) : ℂ := algebraMap 𝕜 ℂ t * deriv f t

private lemma contDiffAt_deriv_of_succ {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ} {f : 𝕜 → F} {t : 𝕜}
    (hf : ContDiffAt 𝕜 (n + 1 : ℕ) f t) : ContDiffAt 𝕜 n (deriv f) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact (((ContinuousLinearMap.apply 𝕜 F (1 : 𝕜)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma contDiffAt_iteratedDeriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] : ∀ (m n : ℕ) {f : 𝕜 → F} {t : 𝕜}, m ≤ n →
      ContDiffAt 𝕜 n f t → ContDiffAt 𝕜 (n - m : ℕ) (iteratedDeriv m f) t
  | 0, _, _, _, _, hf => by simpa using hf
  | m + 1, n, f, t, hmn, hf => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    rw [show (r + (m + 1) : ℕ) = (r + m) + 1 by omega] at hf
    rw [iteratedDeriv_succ', show r + (m + 1) - (m + 1) = r + m - m by omega]
    exact contDiffAt_iteratedDeriv m (r + m) (Nat.le_add_left m r) (contDiffAt_deriv_of_succ hf)

private lemma differentiableAt_iteratedDeriv_of_lt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m n : ℕ} {f : 𝕜 → F} {t : 𝕜}
    (hmn : m < n) (hf : ContDiffAt 𝕜 n f t) : DifferentiableAt 𝕜 (iteratedDeriv m f) t :=
  (contDiffAt_iteratedDeriv m n hmn.le hf).differentiableAt
    (by exact_mod_cast (by omega : n - m ≠ 0))

private lemma thetaK_iter_eq_sum_stirlingSecond {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] : ∀ (k : ℕ) {f : 𝕜 → ℂ} {t : 𝕜}, ContDiffAt 𝕜 k f t →
      (thetaK^[k] f) t = ∑ m ∈ range (k + 1),
        (Nat.stirlingSecond k m : ℂ) * (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv m f t
  | 0, _, _, _ => by simp
  | k + 1, f, t, hf => by
    have hfk : ContDiffAt 𝕜 (k : ℕ) f t := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hev : thetaK^[k] f =ᶠ[𝓝 t] fun w ↦ ∑ m ∈ range (k + 1),
        (Nat.stirlingSecond k m : ℂ) * (algebraMap 𝕜 ℂ w) ^ m * iteratedDeriv m f w := by
      filter_upwards [hfk.eventually (by simp)] with w hw
      exact thetaK_iter_eq_sum_stirlingSecond k hw
    have halg : ∀ w : 𝕜, HasDerivAt (fun x : 𝕜 ↦ algebraMap 𝕜 ℂ x) 1 w := fun w ↦ by
      simpa [Algebra.smul_def] using (hasDerivAt_id w).smul_const (1 : ℂ)
    have hterm : ∀ m ∈ range (k + 1),
        HasDerivAt (fun w : 𝕜 ↦ (Nat.stirlingSecond k m : ℂ) * (algebraMap 𝕜 ℂ w) ^ m *
            iteratedDeriv m f w) ((Nat.stirlingSecond k m : ℂ) * ((m : ℂ) * (algebraMap 𝕜 ℂ t) ^
            (m - 1) * iteratedDeriv m f t +
            (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv (m + 1) f t)) t := fun m hm ↦ by
      have hdm : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f t) t := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_iteratedDeriv_of_lt
          (by rw [Finset.mem_range] at hm; omega) hf).hasDerivAt
      refine (((((halg t).pow m).const_mul (Nat.stirlingSecond k m : ℂ)).mul hdm)).congr_deriv ?_
      simp only [Pi.pow_apply, mul_one, mul_assoc]; ring
    rw [Function.iterate_succ_apply', thetaK, hev.deriv_eq, (HasDerivAt.fun_sum hterm).deriv,
      mul_sum]
    have hsplit : (∑ m ∈ range (k + 1), algebraMap 𝕜 ℂ t * ((Nat.stirlingSecond k m : ℂ) *
          ((m : ℂ) * (algebraMap 𝕜 ℂ t) ^ (m - 1) * iteratedDeriv m f t +
            (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv (m + 1) f t))) =
        (∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * (m : ℂ) *
          (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv m f t) +
        (∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) *
          (algebraMap 𝕜 ℂ t) ^ (m + 1) * iteratedDeriv (m + 1) f t) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun m _ ↦ ?_
      cases m with | zero => simp; ring | succ m => rw [Nat.add_sub_cancel, pow_succ' _ m]; ring
    have hs1 : ∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * (m : ℂ) *
          (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv m f t =
        ∑ m ∈ range (k + 2), (Nat.stirlingSecond k m : ℂ) * (m : ℂ) *
          (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv m f t := by
      rw [sum_range_succ _ (k + 1), Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
    have hs2 : ∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * (algebraMap 𝕜 ℂ t) ^ (m + 1) *
          iteratedDeriv (m + 1) f t =
        ∑ m ∈ range (k + 2), (if m = 0 then (0 : ℂ) else (Nat.stirlingSecond k (m - 1) : ℂ)) *
          (algebraMap 𝕜 ℂ t) ^ m * iteratedDeriv m f t := by
      rw [sum_range_succ' _ (k + 1)]; simp only [↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun _ _ ↦ by simp
    rw [hsplit, hs1, hs2, ← sum_add_distrib]; refine sum_congr rfl fun m _ ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.stirlingSecond_succ_succ, Nat.add_sub_cancel]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring

/-- Stirling expansion of the complex Euler operator `(θ^k f)(t)`. -/
theorem iterEulerThetaOp_eq_sum_stirlingSecond (k : ℕ) {f : ℂ → ℂ} {t : ℂ}
    (hf : ContDiffAt ℂ k f t) :
    Hypergeometric.iterEulerThetaOp k f t =
      ∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * t ^ m * iteratedDeriv m f t :=
  thetaK_iter_eq_sum_stirlingSecond (𝕜 := ℂ) k hf

/-- Stirling expansion of the real-variable Euler operator `(θ_ℝ^k f)(t)`. -/
theorem iterEulerThetaOpReal_eq_sum_stirlingSecond (k : ℕ) {f : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ k f t) :
    iterEulerThetaOpReal k f t =
      ∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * (t : ℂ) ^ m * iteratedDeriv m f t :=
  thetaK_iter_eq_sum_stirlingSecond (𝕜 := ℝ) k hf

/-- If `f` is `C^(k + 1)` at `t`, then `iterEulerThetaOpReal k f` is differentiable at `t`. -/
theorem differentiableAt_iterEulerThetaOpReal (k : ℕ) {f : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1) f t) : DifferentiableAt ℝ (iterEulerThetaOpReal k f) t := by
  have hfk : ContDiffAt ℝ (k : ℕ) f t := hf.of_le (by exact_mod_cast Nat.le_succ k)
  have hev : iterEulerThetaOpReal k f =ᶠ[𝓝 t] fun s ↦
      ∑ m ∈ range (k + 1), (Nat.stirlingSecond k m : ℂ) * (s : ℂ) ^ m * iteratedDeriv m f s := by
    filter_upwards [hfk.eventually (by simp)] with s hs
    exact iterEulerThetaOpReal_eq_sum_stirlingSecond k hs
  refine (DifferentiableAt.fun_sum fun m hm ↦ ?_).congr_of_eventuallyEq hev
  exact ((differentiableAt_const _).mul (Complex.ofRealCLM.differentiableAt.pow m)).mul
    (differentiableAt_iteratedDeriv_of_lt (by rw [Finset.mem_range] at hm; omega) hf)

/-- Stirling expansion of a polynomial differential operator `P(θ)`. -/
theorem evalThetaOp_eq_sum_stirlingSecond (P : ℂ[X]) {f : ℂ → ℂ} {t : ℂ}
    (hf : ContDiffAt ℂ P.natDegree f t) :
    Hypergeometric.evalThetaOp P f t = ∑ m ∈ range (P.natDegree + 1),
      (∑ k ∈ P.support, P.coeff k * (Nat.stirlingSecond k m : ℂ)) *
        t ^ m * iteratedDeriv m f t := by
  rw [Hypergeometric.evalThetaOp_def, Polynomial.sum]
  have hterm : ∀ k ∈ P.support, P.coeff k * Hypergeometric.iterEulerThetaOp k f t =
      ∑ m ∈ range (P.natDegree + 1),
        P.coeff k * (Nat.stirlingSecond k m : ℂ) * t ^ m * iteratedDeriv m f t := fun k hk ↦ by
    have hkle := Polynomial.le_natDegree_of_mem_supp k hk
    rw [iterEulerThetaOp_eq_sum_stirlingSecond k (hf.of_le (by exact_mod_cast hkle)), mul_sum,
      sum_subset (range_mono (Nat.succ_le_succ hkle))]
    · exact sum_congr rfl fun _ _ ↦ by ring
    · exact fun m hm hmn ↦ by
        rw [Finset.mem_range] at hm hmn; rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
  rw [sum_congr rfl hterm, sum_comm]; exact sum_congr rfl fun _ _ ↦ by rw [sum_mul, sum_mul]

/-- The `(n + 1)`-th order polylogarithm differential operator (Section 1.1.4, Eq (21)). -/
noncomputable def polylogDiffOp (n : ℕ) (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  match n with
  | 0 => f t + (t ^ 2 - t) * deriv f t
  | m + 1 => deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
      (t ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
        t ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ))

/-- Definitional expansion of `polylogDiffOp`. -/
theorem polylogDiffOp_def (n : ℕ) (f : ℂ → ℂ) (t : ℂ) :
    polylogDiffOp n f t = match n with
      | 0 => f t + (t ^ 2 - t) * deriv f t
      | m + 1 => deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
          (t ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
            t ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) := rfl

/-- Real-variable `(n + 1)`-th order polylogarithm differential operator for `f : ℝ → ℂ`. -/
noncomputable def polylogDiffOpReal (n : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  match n with
  | 0 => f t + ((t : ℂ) ^ 2 - (t : ℂ)) * deriv f t
  | m + 1 => deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
      ((t : ℂ) ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
        (t : ℂ) ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ))

/-- Definitional expansion of `polylogDiffOpReal`. -/
theorem polylogDiffOpReal_def (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    polylogDiffOpReal n f t = match n with
      | 0 => f t + ((t : ℂ) ^ 2 - (t : ℂ)) * deriv f t
      | m + 1 => deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
          ((t : ℂ) ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
            (t : ℂ) ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) := rfl

/-- Evaluation of `polylogDiffOpReal` at `m + 1`. -/
@[simp, grind =] theorem polylogDiffOpReal_succ_apply (m : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    polylogDiffOpReal (m + 1) f t = deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
      ((t : ℂ) ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
        (t : ℂ) ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) := rfl

private noncomputable def polylogDiffOpK {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (n : ℕ) (f : 𝕜 → ℂ) (t : 𝕜) : ℂ :=
  match n with
  | 0 => f t + (algebraMap 𝕜 ℂ t ^ 2 - algebraMap 𝕜 ℂ t) * deriv f t
  | m + 1 => deriv f t + ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
      (algebraMap 𝕜 ℂ t ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
        algebraMap 𝕜 ℂ t ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ))

private lemma mul_sq_polylogDiffOpK_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {n : ℕ} (hn : 1 ≤ n) {f : 𝕜 → ℂ} {t : 𝕜} (hf : ContDiffAt 𝕜 (n + 1) f t) :
    algebraMap 𝕜 ℂ t ^ 2 * polylogDiffOpK n f t =
      (algebraMap 𝕜 ℂ t - 1) * (thetaK^[n + 1] f t) + (thetaK^[n] f t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; set z : ℂ := algebraMap 𝕜 ℂ t
  rw [thetaK_iter_eq_sum_stirlingSecond (m + 2) hf,
    thetaK_iter_eq_sum_stirlingSecond (m + 1) (hf.of_le (by exact_mod_cast Nat.le_succ (m + 1)))]
  have hpad :
      ∑ k ∈ range (m + 2), (Nat.stirlingSecond (m + 1) k : ℂ) * z ^ k * iteratedDeriv k f t =
        ∑ k ∈ range (m + 3), (Nat.stirlingSecond (m + 1) k : ℂ) * z ^ k * iteratedDeriv k f t := by
    rw [sum_range_succ _ (m + 2), Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (m + 1)),
      Nat.cast_zero, zero_mul, zero_mul, add_zero]
  rw [hpad, mul_sum, ← sum_add_distrib, sum_range_succ' _ (m + 2)]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [sum_range_succ' _ (m + 1), zero_add]
  simp only [Nat.stirlingSecond_one_right, Nat.cast_one, one_mul, pow_one, iteratedDeriv_one]
  have hshift :
      ∑ x ∈ range (m + 1), ((z - 1) * ((Nat.stirlingSecond (m + 2) (x + 1 + 1) : ℂ) *
            z ^ (x + 1 + 1) * iteratedDeriv (x + 1 + 1) f t) +
          (Nat.stirlingSecond (m + 1) (x + 1 + 1) : ℂ) * z ^ (x + 1 + 1) *
            iteratedDeriv (x + 1 + 1) f t) =
        ∑ k ∈ Ico 2 (m + 3), z ^ 2 * (iteratedDeriv k f t *
          (z ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
            z ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ))) := by
    rw [Finset.sum_Ico_eq_sum_range, show m + 3 - 2 = m + 1 by omega]
    refine sum_congr rfl fun x _ ↦ ?_
    have hsub := congrArg (Int.cast (R := ℂ))
      (rStirlingSecond_two_int_eq_sub (k := m + 2) (by omega) (2 + x))
    push_cast at hsub
    have h1 : z * z ^ (2 + x) = z ^ 2 * z ^ (2 + x - 1) := by
      rw [← pow_succ', ← pow_add, show 2 + (2 + x - 1) = 2 + x + 1 by omega]
    have h2 : z ^ (2 + x) = z ^ 2 * z ^ (2 + x - 2) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [show x + 1 + 1 = 2 + x by omega, hsub]
    linear_combination (Nat.stirlingSecond (m + 2) (2 + x) : ℂ) * iteratedDeriv (2 + x) f t * h1 -
      ((Nat.stirlingSecond (m + 2) (2 + x) : ℂ) - (Nat.stirlingSecond (m + 1) (2 + x) : ℂ)) *
        iteratedDeriv (2 + x) f t * h2
  rw [hshift, ← mul_sum, show polylogDiffOpK (m + 1) f t = deriv f t +
      ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
        (z ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
          z ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) from rfl]; ring

/-- Zeroth-order Euler factorization: `polylogDiffOp 0 f t = (t - 1) * θ^1 f(t) + θ^0 f(t)`. -/
theorem polylogDiffOp_zero_eq (f : ℂ → ℂ) (t : ℂ) :
    polylogDiffOp 0 f t =
      (t - 1) * Hypergeometric.iterEulerThetaOp 1 f t + Hypergeometric.iterEulerThetaOp 0 f t := by
  simp only [polylogDiffOp_def, Hypergeometric.iterEulerThetaOp_succ,
    Hypergeometric.iterEulerThetaOp_zero, Hypergeometric.eulerThetaOp_apply]; ring

/-- Euler operator factorization of `polylogDiffOp` for `1 ≤ n`:
`t^2 * polylogDiffOp n f t = (t - 1) * θ^(n + 1) f(t) + θ^n f(t)`. -/
theorem mul_sq_polylogDiffOp_eq {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {t : ℂ}
    (hf : ContDiffAt ℂ (n + 1) f t) :
    t ^ 2 * polylogDiffOp n f t =
      (t - 1) * Hypergeometric.iterEulerThetaOp (n + 1) f t +
        Hypergeometric.iterEulerThetaOp n f t := by
  rw [show polylogDiffOp n f t = polylogDiffOpK n f t by cases n <;> rfl]
  exact mul_sq_polylogDiffOpK_eq (𝕜 := ℂ) hn hf

/-- Zeroth-order real-variable Euler factorization of `polylogDiffOpReal`. -/
theorem polylogDiffOpReal_zero_eq (f : ℝ → ℂ) (t : ℝ) :
    polylogDiffOpReal 0 f t =
      ((t : ℂ) - 1) * iterEulerThetaOpReal 1 f t + iterEulerThetaOpReal 0 f t := by
  simp only [polylogDiffOpReal_def, iterEulerThetaOpReal_succ, iterEulerThetaOpReal_zero,
    eulerThetaOpReal_apply]; ring

/-- Real-variable Euler operator factorization of `polylogDiffOpReal` for `1 ≤ n`. -/
theorem mul_sq_polylogDiffOpReal_eq {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f t) :
    (t : ℂ) ^ 2 * polylogDiffOpReal n f t =
      ((t : ℂ) - 1) * iterEulerThetaOpReal (n + 1) f t + iterEulerThetaOpReal n f t := by
  rw [show polylogDiffOpReal n f t = polylogDiffOpK n f t by cases n <;> rfl]
  exact mul_sq_polylogDiffOpK_eq (𝕜 := ℝ) hn hf

private lemma iteratedDeriv_comp_ofReal : ∀ (m : ℕ) {f : ℂ → ℂ} {t : ℝ},
    ContDiffAt ℂ m f (t : ℂ) →
      iteratedDeriv m (fun s : ℝ ↦ f (s : ℂ)) t = iteratedDeriv m f (t : ℂ)
  | 0, _, _, _ => rfl
  | m + 1, f, t, hf => by
    have hfm : ContDiffAt ℂ (m : ℕ) f (t : ℂ) := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hev : iteratedDeriv m (fun s : ℝ ↦ f (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ iteratedDeriv m f (s : ℂ) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hfm.eventually (by simp))]
        with s hs; exact iteratedDeriv_comp_ofReal m hs
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_of_lt (Nat.lt_succ_self m)
      hf).hasDerivAt.comp_ofReal.deriv

/-- Bridge identifying `polylogDiffOpReal n (fun s ↦ f (s : ℂ)) t` with `polylogDiffOp n f (t : ℂ)`.
-/
theorem polylogDiffOpReal_comp_ofReal (n : ℕ) {f : ℂ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℂ (n + 1) f (t : ℂ)) :
    polylogDiffOpReal n (fun s : ℝ ↦ f (s : ℂ)) t = polylogDiffOp n f (t : ℂ) := by
  cases n with
  | zero =>
    rw [polylogDiffOpReal_def, polylogDiffOp_def]; dsimp only
    rw [← iteratedDeriv_one, ← iteratedDeriv_one, iteratedDeriv_comp_ofReal 1 hf]
  | succ m =>
    rw [polylogDiffOpReal_succ_apply, polylogDiffOp_def]; dsimp only
    rw [← iteratedDeriv_one, ← iteratedDeriv_one,
      iteratedDeriv_comp_ofReal 1 (hf.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [iteratedDeriv_comp_ofReal k
        (hf.of_le (by exact_mod_cast (by have := (Finset.mem_Ico.mp hk).2; omega : k ≤ m + 2)))]

end EulerOperatorAndPolylogODE

/-! ### 3. Appendix `p = q + 1` Hypergeometric ODE and Differential Equation for `Li_n^F` -/
section AppendixHypergeometricODE

/-- Stirling-transformed left coefficients `A_m` in the expanded `p = q + 1` ODE
(Appendix Section 4.1.1, Eqs (119)–(120)). -/
noncomputable def hgLeftCoeff {q : ℕ} (a : Fin (q + 1) → ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ range (q + 2),
    (Hypergeometric.hypergeometricPolyLeft a).coeff k * (Nat.stirlingSecond k m : ℂ)

/-- Definitional expansion of `hgLeftCoeff`. -/
theorem hgLeftCoeff_def {q : ℕ} (a : Fin (q + 1) → ℂ) (m : ℕ) :
    hgLeftCoeff a m = ∑ k ∈ range (q + 2),
      (Hypergeometric.hypergeometricPolyLeft a).coeff k * (Nat.stirlingSecond k m : ℂ) := rfl

/-- Stirling-transformed right coefficients `B_m` in the expanded `p = q + 1` ODE
(Appendix Section 4.1.1, Eqs (119)–(120)). -/
noncomputable def hgRightCoeff {q : ℕ} (b : Fin q → ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ range (q + 2),
    (Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) b)).coeff k *
      (Nat.stirlingSecond k m : ℂ)

/-- Definitional expansion of `hgRightCoeff`. -/
theorem hgRightCoeff_def {q : ℕ} (b : Fin q → ℂ) (m : ℕ) :
    hgRightCoeff b m = ∑ k ∈ range (q + 2),
      (Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) b)).coeff k *
        (Nat.stirlingSecond k m : ℂ) := rfl

private lemma eq_zero_ball_of_slitPlane {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hslit : ∀ w ∈ Complex.slitPlane ∩ Metric.ball 0 1, F w = 0) {t : ℂ} (ht : ‖t‖ < 1) :
    F t = 0 := by
  have hhalf : (1 / 2 : ℂ) ∈ Complex.slitPlane ∩ Metric.ball 0 1 :=
    ⟨Or.inl (by norm_num), by norm_num [Metric.mem_ball, dist_zero_right]⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 / 2 : ℂ), F w = (0 : ℂ) :=
    ((eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
      ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds hhalf) hslit)).filter_mono
      le_rfl).frequently
  exact hF.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected hhalf.2 hfreq
    (by simpa [Metric.mem_ball, dist_zero_right] using ht)

/-- **Appendix `p = q + 1` hypergeometric ODE solution theorem**
(Appendix Section 4.1.1, Eqs (119)–(120)). -/
theorem hypergeometricDiffOp_generalized_eq_zero {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    (hb : Hypergeometric.NonResonantLower b) {t : ℂ} (ht : ‖t‖ < 1) :
    Hypergeometric.hypergeometricDiffOp a (Fin.cons 1 b)
      (Hypergeometric.generalized a b) t = 0 := by
  let b1 : Fin (q + 1) → ℂ := Fin.cons 1 b
  have hb' : Hypergeometric.NonResonantLower
      (fun k : Fin q ↦ 1 + b1 ((0 : Fin (q + 1)).succAbove k) - 1) := fun k m hm ↦ by
    simp only [b1, Fin.succAbove_zero, Fin.cons_succ] at hm; exact hb k m (by simpa using hm)
  refine eq_zero_ball_of_slitPlane (fun w hw ↦ ?_) (fun w ⟨hw_slit, hw_ball⟩ ↦ ?_) ht
  · have hg := Hypergeometric.analyticOnNhd_generalized_ball a hb w hw
    exact (Hypergeometric.analyticAt_evalThetaOp _ hg).sub
      (analyticAt_id.mul (Hypergeometric.analyticAt_evalThetaOp _ hg))
  · have hev : Hypergeometric.frobeniusBranch a b1 0 =ᶠ[𝓝 w] Hypergeometric.generalized a b := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw_slit] with u _
      simp only [Hypergeometric.frobeniusBranch_def, b1, Fin.cons_zero, sub_self,
        Complex.cpow_zero, one_mul, Fin.succAbove_zero, Fin.cons_succ]
      congr 1 <;> funext i <;> ring
    rw [Hypergeometric.hypergeometricDiffOp_apply,
      Hypergeometric.evalThetaOp_congr_of_eventuallyEq _ hev.symm,
      Hypergeometric.evalThetaOp_congr_of_eventuallyEq _ hev.symm,
      ← Hypergeometric.hypergeometricDiffOp_apply]
    exact Hypergeometric.hypergeometricDiffOp_frobeniusBranch_eq_zero a b1 0 hb'
      hw_slit (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)

/-- Repaired expanded differential equation for `p = q + 1` in Appendix Section 4.1.1, Eq (120). -/
theorem hypergeometricDiffOp_cons_one_eq_expanded {q : ℕ} (a : Fin (q + 1) → ℂ) (b : Fin q → ℂ)
    {f : ℂ → ℂ} {t : ℂ} (hf : ContDiffAt ℂ (q + 1) f t) :
    Hypergeometric.hypergeometricDiffOp a (Fin.cons 1 b) f t =
      -t * ((∏ i : Fin (q + 1), a i) * f t + t ^ q * (t - 1) * iteratedDeriv (q + 1) f t +
        ∑ m ∈ Ico 1 (q + 1),
          t ^ (m - 1) * (t * hgLeftCoeff a m - hgRightCoeff b m) * iteratedDeriv m f t) := by
  have hexp : ∀ P : ℂ[X], P.Monic → P.natDegree = q + 1 →
      Hypergeometric.evalThetaOp P f t = P.eval 0 * f t + t ^ (q + 1) * iteratedDeriv (q + 1) f t +
        ∑ m ∈ Ico 1 (q + 1),
          (∑ k ∈ range (q + 2), P.coeff k * (Nat.stirlingSecond k m : ℂ)) *
            t ^ m * iteratedDeriv m f t := fun P hmon hdeg ↦ by
    have hev := evalThetaOp_eq_sum_stirlingSecond P (by rwa [hdeg])
    rw [hdeg, show q + 1 + 1 = q + 2 from rfl] at hev; rw [hev]
    have hsub : ∀ m ∈ range (q + 2), (∑ k ∈ P.support, P.coeff k * (Nat.stirlingSecond k m : ℂ)) =
        ∑ k ∈ range (q + 2), P.coeff k * (Nat.stirlingSecond k m : ℂ) := fun m _ ↦
      sum_subset (fun k hk ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hdeg ▸ Polynomial.le_natDegree_of_mem_supp k hk)))
        fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
    have h0 : ∑ k ∈ range (q + 2), P.coeff k * (Nat.stirlingSecond k 0 : ℂ) = P.eval 0 := by
      rw [sum_range_succ', sum_eq_zero (fun _ _ ↦ by simp), zero_add, Nat.stirlingSecond_zero,
        Nat.cast_one, mul_one, Polynomial.coeff_zero_eq_eval_zero]
    have hq1 : ∑ k ∈ range (q + 2), P.coeff k * (Nat.stirlingSecond k (q + 1) : ℂ) = 1 := by
      rw [sum_range_succ, sum_eq_zero (fun k hk ↦ by
        rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp), zero_add,
        Nat.stirlingSecond_self, Nat.cast_one, mul_one, ← hdeg]
      exact hmon.leadingCoeff
    have hico : ∑ k ∈ range q,
          (∑ j ∈ range (q + 2), P.coeff j * (Nat.stirlingSecond j (k + 1) : ℂ)) *
            t ^ (k + 1) * iteratedDeriv (k + 1) f t =
        ∑ m ∈ Ico 1 (q + 1),
          (∑ j ∈ range (q + 2), P.coeff j * (Nat.stirlingSecond j m : ℂ)) *
            t ^ m * iteratedDeriv m f t := by
      rw [Finset.sum_Ico_eq_sum_range, show q + 1 - 1 = q by omega]
      exact sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
    rw [sum_congr rfl fun m hm ↦ by rw [hsub m hm], sum_range_succ _ (q + 1),
      sum_range_succ' _ q, h0, hq1, hico]
    simp only [pow_zero, mul_one, iteratedDeriv_zero, one_mul]; ring
  have hPL := hexp (Hypergeometric.hypergeometricPolyLeft a)
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _) (by
      rw [Hypergeometric.hypergeometricPolyLeft_def,
        natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]; simp)
  have hPR := hexp (Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) b))
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _) (by
      rw [Hypergeometric.hypergeometricPolyRight_def,
        natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
      simp_rw [natDegree_X_add_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  have hevL : (Hypergeometric.hypergeometricPolyLeft a).eval 0 = ∏ i : Fin (q + 1), a i := by simp
  have hevR : (Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) b)).eval 0 = 0 := by
    simp [Fin.prod_univ_succ]
  rw [Hypergeometric.hypergeometricDiffOp_apply, hPR, hPL, hevR, hevL]
  have hico_eq : (∑ m ∈ Ico 1 (q + 1), hgRightCoeff b m * t ^ m * iteratedDeriv m f t) -
      t * (∑ m ∈ Ico 1 (q + 1), hgLeftCoeff a m * t ^ m * iteratedDeriv m f t) =
      -t * ∑ m ∈ Ico 1 (q + 1),
        t ^ (m - 1) * (t * hgLeftCoeff a m - hgRightCoeff b m) * iteratedDeriv m f t := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    rw [show t ^ m = t * t ^ (m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Ico.mp hm).1]]; ring
  change (0 * f t + t ^ (q + 1) * iteratedDeriv (q + 1) f t +
        ∑ m ∈ Ico 1 (q + 1), hgRightCoeff b m * t ^ m * iteratedDeriv m f t) -
      t * ((∏ i, a i) * f t + t ^ (q + 1) * iteratedDeriv (q + 1) f t +
        ∑ m ∈ Ico 1 (q + 1), hgLeftCoeff a m * t ^ m * iteratedDeriv m f t) = _
  linear_combination hico_eq

/-- Counterexample showing that the preprint's literal expanded `p = q + 1` form in
Appendix Section 4.1.1, Eq (120)
(omitting the factor `(t - 1)` on `t^q f^(q+1)(t)`) fails for `q = 1, a = ![1, 1], b = ![2]` on
`(0, 1)`. -/
theorem hypergeometricDiffOp_eq1641_literal_ne :
    ¬ ∃ a₀ a₁ b₁ : ℂ, ∀ t : ℝ, 0 < t → t < 1 →
      let f := Hypergeometric.generalized ![(1 : ℂ), 1] ![(2 : ℂ)]
      a₀ * f (t : ℂ) + (t : ℂ) * iteratedDeriv 2 f (t : ℂ) +
        ((t : ℂ) * a₁ - b₁) * deriv f (t : ℂ) = 0 := by
  rintro ⟨a₀, a₁, b₁, h⟩
  let a : Fin 2 → ℂ := ![(1 : ℂ), 1]; let b : Fin 1 → ℂ := ![(2 : ℂ)]
  let f : ℂ → ℂ := Hypergeometric.generalized a b
  have hb : Hypergeometric.NonResonantLower b := fun j m hm ↦ by
    fin_cases j; have hre := congrArg Complex.re hm; simp [b] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hf_ana : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z := fun z hz ↦
    Hypergeometric.analyticOnNhd_generalized_ball a hb z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have ha : constVec (1 : ℂ) 2 = a := by funext i; fin_cases i <;> rfl
  have hb_eq : constVec (2 : ℂ) 1 = b := by funext i; fin_cases i; rfl
  have hlog_eq : ∀ z : ℂ, ‖z‖ < 1 → z * f z = -Complex.log (1 - z) := fun z hz ↦ by
    rw [show z * f z = polylogHG 1 z by rw [polylogHG_def, ha, hb_eq],
      polylogHG_eq_complexPolylog 1 z, Nat.cast_one, Complex.polylog_one_eq hz]
  have h1st : ∀ z : ℂ, ‖z‖ < 1 → f z + z * deriv f z = (1 - z)⁻¹ := fun z hz ↦ by
    have hd1 := (hasDerivAt_id z).fun_mul ((hf_ana z hz).differentiableAt).hasDerivAt
    have h1z : 1 - z ∈ Complex.slitPlane := Or.inl (by
      have := (Complex.abs_re_le_norm z).trans_lt hz
      simp only [Complex.sub_re, Complex.one_re]; linarith [abs_lt.mp this])
    have hd2 : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w)) (1 - z)⁻¹ z :=
      (((hasDerivAt_id' z).const_sub (1 : ℂ)).clog h1z).neg.congr_deriv (by ring)
    have hev : (fun w : ℂ ↦ w * f w) =ᶠ[𝓝 z] fun w ↦ -Complex.log (1 - w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show z ∈ Metric.ball (0 : ℂ) 1 by
          simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
      exact hlog_eq w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    simpa using (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hd2_prod : ∀ t : ℝ, 0 < t → t < 1 →
      2 * deriv f (t : ℂ) + (t : ℂ) * iteratedDeriv 2 f (t : ℂ) = (1 - (t : ℂ))⁻¹ ^ 2 := by
    intro t ht0 ht1
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht0.le] using ht1
    have hev : (fun z : ℂ ↦ f z + z * deriv f z) =ᶠ[𝓝 (t : ℂ)] fun z ↦ (1 - z)⁻¹ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 by
          simpa [Metric.mem_ball, dist_zero_right] using ht_norm)] with z hz
      exact h1st z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hfd : HasDerivAt (fun z : ℂ ↦ f z + z * deriv f z)
        (deriv f (t : ℂ) + (deriv f (t : ℂ) + (t : ℂ) * iteratedDeriv 2 f (t : ℂ))) (t : ℂ) := by
      have hf1 := (hf_ana (t : ℂ) ht_norm).differentiableAt.hasDerivAt
      have hf2 := (hf_ana (t : ℂ) ht_norm).deriv.differentiableAt.hasDerivAt
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ] at hf2
      simpa [iteratedDeriv_one] using hf1.fun_add ((hasDerivAt_id' (t : ℂ)).fun_mul hf2)
    have h1t0 : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hd_inv : HasDerivAt (fun z : ℂ ↦ (1 - z)⁻¹) ((1 - (t : ℂ))⁻¹ ^ 2) (t : ℂ) :=
      (((hasDerivAt_id' (t : ℂ)).const_sub (1 : ℂ)).inv h1t0).congr_deriv (by rw [inv_pow]; ring)
    linear_combination (hfd.congr_of_eventuallyEq hev.symm).unique hd_inv
  have hlim_zero : Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - (t : ℂ)) ^ 2 * a₀ * f (t : ℂ) + (t : ℂ) +
      (1 - (t : ℂ)) * ((t : ℂ) * a₁ - b₁ - 2) * (1 - (1 - (t : ℂ)) * f (t : ℂ)))
      (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1 := h t ht.1 ht.2
    change a₀ * f (t : ℂ) + (t : ℂ) * iteratedDeriv 2 f (t : ℂ) +
      ((t : ℂ) * a₁ - b₁) * deriv f (t : ℂ) = 0 at h1
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
    have h1t0 : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [ht.2]
    have h2 := congrArg (· * (1 - (t : ℂ))) (h1st (t : ℂ) ht_norm); rw [inv_mul_cancel₀ h1t0] at h2
    have h3 := congrArg (· * (1 - (t : ℂ)) ^ 2) (hd2_prod t ht.1 ht.2)
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h1t0)] at h3
    linear_combination -(t : ℂ) * (1 - (t : ℂ)) ^ 2 * h1 + (t : ℂ) * h3 +
      (1 - (t : ℂ)) * ((t : ℂ) * a₁ - b₁ - 2) * h2
  have h1mf : Tendsto (fun t : ℝ ↦ (1 - (t : ℂ)) * f (t : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    have hm : Tendsto (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      have hc := Real.continuous_mul_log.continuousAt (x := 0); rw [ContinuousAt, zero_mul] at hc
      have hsub0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
        simpa using (ContinuousAt.tendsto
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t) 1)).mono_left nhdsWithin_le_nhds
      exact hc.comp hsub0
    have hi : Tendsto (fun t : ℝ ↦ -t⁻¹) (𝓝[<] 1) (𝓝 (-1)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -t⁻¹) 1 := (continuousAt_inv₀ one_ne_zero).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hreal := hm.mul hi; rw [zero_mul] at hreal
    refine ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hreal).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
    have hlog := hlog_eq (t : ℂ) ht_norm
    rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith [ht.2])] at hlog
    have ht0c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    simp only [Function.comp_apply]; push_cast
    rw [show (1 - (t : ℂ)) * (Real.log (1 - t) : ℂ) * -(t : ℂ)⁻¹ =
      (1 - (t : ℂ)) * (-(Real.log (1 - t) : ℂ)) * (t : ℂ)⁻¹ by ring, ← hlog]; field_simp [ht0c]
  let Φ : ℂ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) * (1 - (p.2 : ℂ)) * a₀ * p.1 + (p.2 : ℂ) +
    (1 - (p.2 : ℂ)) * ((p.2 : ℂ) * a₁ - b₁ - 2) * (1 - p.1)
  have hΦ : Continuous Φ := by fun_prop
  have hlim_one : Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 - (t : ℂ)) ^ 2 * a₀ * f (t : ℂ) + (t : ℂ) +
      (1 - (t : ℂ)) * ((t : ℂ) * a₁ - b₁ - 2) * (1 - (1 - (t : ℂ)) * f (t : ℂ)))
      (𝓝[<] 1) (𝓝 1) := by
    have hp := (hΦ.tendsto (0, 1)).comp (h1mf.prodMk_nhds nhdsWithin_le_nhds)
    rw [show Φ (0, 1) = 1 by simp [Φ]] at hp
    exact hp.congr fun t ↦ by dsimp only [Function.comp_apply, Φ]; ring
  exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_one)

/-- **Polylogarithm differential equation** (Section 1.1.4, Eq (21)):
for every `n : ℕ` and `‖t‖ < 1`, `polylogDiffOp n (polylogHG n) t = 0`. -/
theorem polylogDiffOp_polylogHG_eq_zero (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    polylogDiffOp n (polylogHG n) t = 0 := by
  let a : Fin (n + 1) → ℂ := constVec (1 : ℂ) (n + 1)
  let b : Fin n → ℂ := constVec (2 : ℂ) n
  let g : ℂ → ℂ := Hypergeometric.generalized a b
  have hb : Hypergeometric.NonResonantLower b := fun _ m hm ↦ by
    have hre := congrArg Complex.re hm; simp [b] at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    Hypergeometric.analyticOnNhd_generalized_ball a hb
  have hf_eq : polylogHG n = fun w ↦ w * g w := rfl
  have hf_ana : AnalyticOnNhd ℂ (polylogHG n) (Metric.ball 0 1) := fun w hw ↦
    analyticAt_id.mul (hg_ana w hw)
  have hd_ana : ∀ (k : ℕ) {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      AnalyticAt ℂ (iteratedDeriv k (polylogHG n)) w := fun k {w} hw ↦ by
    induction k generalizing w with
    | zero => simpa using hf_ana w hw
    | succ k ih =>
      simpa [iteratedDeriv_succ] using
        (AnalyticOnNhd.deriv (fun z hz ↦ ih hz) w hw)
  refine eq_zero_ball_of_slitPlane (fun w hw ↦ ?_) (fun w ⟨hw_slit, hw_ball⟩ ↦ ?_) ht
  · cases n with
    | zero =>
      have hfun : polylogDiffOp 0 (polylogHG 0) = fun z ↦
          polylogHG 0 z + (z ^ 2 - z) * iteratedDeriv 1 (polylogHG 0) z := by
        funext z; rw [polylogDiffOp_def, iteratedDeriv_one]
      rw [hfun]
      exact (hf_ana w hw).add (((analyticAt_id.pow 2).sub analyticAt_id).mul (hd_ana 1 hw))
    | succ m =>
      have hfun : polylogDiffOp (m + 1) (polylogHG (m + 1)) = fun z ↦
          iteratedDeriv 1 (polylogHG (m + 1)) z + ∑ k ∈ Ico 2 (m + 3),
            iteratedDeriv k (polylogHG (m + 1)) z *
              (z ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
                z ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) := by
        funext z; rw [polylogDiffOp_def, iteratedDeriv_one]
      rw [hfun]
      exact (hd_ana 1 hw).add (Finset.analyticAt_fun_sum _ fun k _ ↦
        (hd_ana k hw).mul ((((analyticAt_id.pow _).mul analyticAt_const).sub
          ((analyticAt_id.pow _).mul analyticAt_const))))
  · have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hhg := hypergeometricDiffOp_generalized_eq_zero a b hb hw_norm
    have hPR : Hypergeometric.hypergeometricPolyRight (Fin.cons (1 : ℂ) b) = X * (X + 1) ^ n := by
      rw [Hypergeometric.hypergeometricPolyRight_def, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sub_self, C_0, add_zero, b, constVec_apply,
        prod_const, card_univ, Fintype.card_fin]
      rw [show (C ((2 : ℂ) - 1) : ℂ[X]) = 1 by norm_num]
    have hPL : Hypergeometric.hypergeometricPolyLeft a = (X + 1) ^ (n + 1) := by
      rw [Hypergeometric.hypergeometricPolyLeft_def]; simp [a]
    have hid_mul : ∀ P : ℂ[X], Hypergeometric.evalThetaOp P (polylogHG n) w =
        w * Hypergeometric.evalThetaOp (P.comp (X + 1)) g w := fun P ↦ by
      simpa [hf_eq, Complex.cpow_one] using
        Hypergeometric.evalThetaOp_cpow_mul P 1 hw_slit (hg_ana w hw_ball)
    have hshift1 : Hypergeometric.evalThetaOp ((X - 1) * X ^ n) (polylogHG n) w =
        w * Hypergeometric.evalThetaOp
          (Hypergeometric.hypergeometricPolyRight (Fin.cons 1 b)) g w := by
      rw [hid_mul, hPR]; congr 2
      rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
        Polynomial.pow_comp, Polynomial.X_comp]; ring
    have hshift2 : Hypergeometric.evalThetaOp (X ^ (n + 1)) (polylogHG n) w =
        w * Hypergeometric.evalThetaOp (Hypergeometric.hypergeometricPolyLeft a) g w := by
      rw [hid_mul, hPL]; congr 2; rw [Polynomial.pow_comp, Polynomial.X_comp]
    have hcomb : -Hypergeometric.evalThetaOp ((X - 1) * X ^ n) (polylogHG n) w +
        w * Hypergeometric.evalThetaOp (X ^ (n + 1)) (polylogHG n) w = 0 := by
      rw [hshift1, hshift2]
      rw [Hypergeometric.hypergeometricDiffOp_apply] at hhg; linear_combination -w * hhg
    rw [show (X - 1 : ℂ[X]) * X ^ n = X ^ (n + 1) + C (-1 : ℂ) * X ^ n by rw [C_neg, C_1]; ring,
      Hypergeometric.evalThetaOp_add, Hypergeometric.evalThetaOp_C_mul,
      Hypergeometric.evalThetaOp_X_pow, Hypergeometric.evalThetaOp_X_pow] at hcomb
    have hpoly_rel : (w - 1) * Hypergeometric.iterEulerThetaOp (n + 1) (polylogHG n) w +
        Hypergeometric.iterEulerThetaOp n (polylogHG n) w = 0 := by linear_combination hcomb
    cases n with
    | zero => rw [polylogDiffOp_zero_eq]; exact hpoly_rel
    | succ m =>
      have hfac := mul_sq_polylogDiffOp_eq (n := m + 1) (by omega)
        ((hf_ana w hw_ball).contDiffAt.of_le le_top)
      rw [hpoly_rel] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Complex.slitPlane_ne_zero hw_slit))

end AppendixHypergeometricODE

/-! ### 4. The Particular-Integral Kernel `G_n(t)` -/
section PolylogKernelG

/-- Particular integral kernel `G_n(t)` of Section 1.1.4, Eqs (23)–(24). -/
noncomputable def polylogGenSolG (n : ℕ) (t : ℂ) : ℂ :=
  match n with
  | 0 => t / (1 - t)
  | 1 => Complex.log (t - 1)
  | 2 => TauCeti.Polylog.polylog 2 (1 - t) + Complex.log (t - 1) * Complex.log t
  | m + 3 =>
      (Complex.log (t - 1) - Complex.log (1 - t)) * Complex.log t ^ (m + 2) /
          Complex.Gamma ((m + 3 : ℕ) : ℂ) +
        (Real.pi ^ 2 / 6 : ℂ) * (Complex.log t ^ (m + 1) / Complex.Gamma ((m + 2 : ℕ) : ℂ)) -
        Complex.polylog ((m + 3 : ℕ) : ℂ) t

/-- Definitional expansion of `polylogGenSolG`. -/
theorem polylogGenSolG_def (n : ℕ) (t : ℂ) :
    polylogGenSolG n t = match n with
      | 0 => t / (1 - t)
      | 1 => Complex.log (t - 1)
      | 2 => TauCeti.Polylog.polylog 2 (1 - t) + Complex.log (t - 1) * Complex.log t
      | m + 3 => (Complex.log (t - 1) - Complex.log (1 - t)) * Complex.log t ^ (m + 2) /
            Complex.Gamma ((m + 3 : ℕ) : ℂ) +
          (Real.pi ^ 2 / 6 : ℂ) * (Complex.log t ^ (m + 1) / Complex.Gamma ((m + 2 : ℕ) : ℂ)) -
          Complex.polylog ((m + 3 : ℕ) : ℂ) t := rfl

/-- Evaluation of `polylogGenSolG` at `n = 0`. -/
@[simp, grind =] theorem polylogGenSolG_zero (t : ℂ) : polylogGenSolG 0 t = t / (1 - t) := rfl

/-- Evaluation of `polylogGenSolG` at `n = 1`. -/
@[simp, grind =] theorem polylogGenSolG_one (t : ℂ) :
    polylogGenSolG 1 t = Complex.log (t - 1) := rfl

/-- Evaluation of `polylogGenSolG` at `n = 2`. -/
@[simp, grind =] theorem polylogGenSolG_two (t : ℂ) :
    polylogGenSolG 2 t =
      TauCeti.Polylog.polylog 2 (1 - t) + Complex.log (t - 1) * Complex.log t := rfl

private lemma tauCeti_polylog_two_eq_complexPolylog {z : ℂ} (hz : ‖z‖ ≤ 1) :
    TauCeti.Polylog.polylog 2 z = Complex.polylog 2 z := by
  rw [← (TauCeti.Polylog.hasSum_polylog_two hz).tsum_eq, Complex.polylog_def]
  exact tsum_congr fun k ↦ by rw [Complex.cpow_two]

/-- Euler dilogarithm reflection identity for `polylogGenSolG 2` on the doubly slit closed unit
disk `t ∈ Complex.slitPlane`, `1 - t ∈ Complex.slitPlane`, `‖t‖ ≤ 1`. -/
theorem polylogGenSolG_two_eq_reflection {t : ℂ} (ht_slit : t ∈ Complex.slitPlane)
    (h1t_slit : 1 - t ∈ Complex.slitPlane) (ht : ‖t‖ ≤ 1) :
    polylogGenSolG 2 t =
      (Complex.log (t - 1) - Complex.log (1 - t)) * Complex.log t / Complex.Gamma 2 +
        (Real.pi ^ 2 / 6 : ℂ) * (Complex.log t ^ 0 / Complex.Gamma 1) -
        Complex.polylog 2 t := by
  have hrefl := TauCeti.Polylog.polylog_two_add_polylog_two_one_sub ht_slit h1t_slit
  rw [tauCeti_polylog_two_eq_complexPolylog ht] at hrefl
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by simp
  rw [polylogGenSolG_two, hG2, Complex.Gamma_one, pow_zero]; linear_combination hrefl

private lemma log_ofReal_sub_one {t : ℝ} (ht1 : t < 1) :
    Complex.log ((t : ℂ) - 1) = (Real.log (1 - t) : ℂ) + Real.pi * Complex.I := by
  rw [show (t : ℂ) - 1 = ((1 - t : ℝ) : ℂ) * (-1 : ℂ) by push_cast; ring,
    Complex.log_ofReal_mul (by linarith) (by norm_num), Complex.log_neg_one]

private lemma log_one_sub_ofReal {t : ℝ} (ht1 : t < 1) :
    Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
  rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by linarith)]

/-- Closed form of `polylogGenSolG (m + 2)` on the real open interval `(0, 1)`. -/
theorem polylogGenSolG_add_two_ofReal (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    polylogGenSolG (m + 2) (t : ℂ) =
      Real.pi * Complex.I * ((Real.log t : ℂ) ^ (m + 1) / ((m + 1)! : ℂ)) +
        (Real.pi ^ 2 / 6 : ℂ) * ((Real.log t : ℂ) ^ m / (m ! : ℂ)) -
        Complex.polylog ((m + 2 : ℕ) : ℂ) (t : ℂ) := by
  have hdiff : Complex.log ((t : ℂ) - 1) - Complex.log (1 - (t : ℂ)) = Real.pi * Complex.I := by
    rw [log_ofReal_sub_one ht.2, log_one_sub_ofReal ht.2]; ring
  have hlogt : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.1.le).symm
  cases m with
  | zero =>
    have h1ts : 1 - (t : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2])
    have hnorm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le
    rw [polylogGenSolG_two_eq_reflection (Or.inl (by simp [ht.1])) h1ts hnorm, hdiff, hlogt,
      Complex.Gamma_one, show Complex.Gamma (2 : ℂ) = 1 by simp]; simp [Nat.factorial]
  | succ k =>
    rw [polylogGenSolG_def]; dsimp only
    rw [hdiff, hlogt, show ((k + 3 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial (k + 2),
      show ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial (k + 1)]; push_cast; ring

/-- Real-variable derivative of `polylogGenSolG 1` on `(0, 1)`: `(d/dt) G_1(t) = 1 / (t - 1)`. -/
theorem hasDerivAt_polylogGenSolG_one_ofReal {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ polylogGenSolG 1 (s : ℂ)) (1 / ((t : ℂ) - 1)) t := by
  have hev : (fun s : ℝ ↦ polylogGenSolG 1 (s : ℂ)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (Real.log (1 - s) : ℂ) + Real.pi * Complex.I := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [polylogGenSolG_one, log_ofReal_sub_one hs.2]
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t :=
    ((hasDerivAt_id' t).const_sub (1 : ℝ)).log (by linarith [ht.2])
  refine ((hlog.ofReal_comp.add_const (Real.pi * Complex.I)).congr_of_eventuallyEq hev).congr_deriv
    ?_
  have h1t : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [ht.2]
  have ht1 : (t : ℂ) - 1 ≠ 0 := fun h0 ↦ h1t (by linear_combination -h0)
  push_cast; rw [div_eq_div_iff h1t ht1]; ring

/-- Real-variable derivative recursion for `polylogGenSolG n` on `(0, 1)` for `2 ≤ n`
(including `n ≥ 3` in Eq (23)): `(d/dt) G_n(t) = G_{n - 1}(t) / t`. -/
theorem hasDerivAt_polylogGenSolG_ofReal {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ polylogGenSolG n (s : ℂ))
      (polylogGenSolG (n - 1) (t : ℂ) / (t : ℂ)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [show m + 2 - 1 = m + 1 by omega]
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hev : (fun s : ℝ ↦ polylogGenSolG (m + 2) (s : ℂ)) =ᶠ[𝓝 t] fun s : ℝ ↦
      Real.pi * Complex.I * ((Real.log s : ℂ) ^ (m + 1) / ((m + 1)! : ℂ)) +
        (Real.pi ^ 2 / 6 : ℂ) * ((Real.log s : ℂ) ^ m / (m ! : ℂ)) -
        Complex.polylog ((m + 2 : ℕ) : ℂ) (s : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact polylogGenSolG_add_two_ofReal m hs
  have hlog : HasDerivAt (fun s : ℝ ↦ (Real.log s : ℂ)) (t : ℂ)⁻¹ t := by
    simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp
  have hpow_div : ∀ c : ℂ, ∀ k : ℕ,
      HasDerivAt (fun s : ℝ ↦ c * ((Real.log s : ℂ) ^ (k + 1) / ((k + 1)! : ℂ)))
        (c * ((Real.log t : ℂ) ^ k / (k ! : ℂ)) / (t : ℂ)) t := fun c k ↦ by
    refine (((hlog.fun_pow (k + 1)).div_const ((k + 1)! : ℂ)).const_mul c).congr_deriv ?_
    rw [Nat.add_sub_cancel, show ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) by
      rw [Nat.factorial_succ]; push_cast; ring]
    field_simp [ht0, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      (by exact_mod_cast Nat.succ_ne_zero k : (k + 1 : ℂ) ≠ 0)]; push_cast; ring
  have hterm2 : HasDerivAt
      (fun s : ℝ ↦ (Real.pi ^ 2 / 6 : ℂ) * ((Real.log s : ℂ) ^ m / (m ! : ℂ)))
      (if m = 0 then (0 : ℂ)
        else (Real.pi ^ 2 / 6 : ℂ) * ((Real.log t : ℂ) ^ (m - 1) / ((m - 1)! : ℂ)) / (t : ℂ))
      t := by
    cases m with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one, ↓reduceIte]
      exact hasDerivAt_const t _
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hpow_div _ k
  have hpoly : HasDerivAt (fun s : ℝ ↦ Complex.polylog ((m + 2 : ℕ) : ℂ) (s : ℂ))
      (Complex.polylog ((m + 1 : ℕ) : ℂ) (t : ℂ) / (t : ℂ)) t :=
    (Complex.hasDerivAt_polylog ((m + 2 : ℕ) : ℂ) ht_norm ht0).comp_ofReal.congr_deriv
      (by rw [show ((m + 2 : ℕ) : ℂ) - 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring])
  refine ((((hpow_div _ m).fun_add hterm2).fun_sub hpoly).congr_of_eventuallyEq hev).congr_deriv ?_
  cases m with
  | zero =>
    simp only [↓reduceIte, Nat.zero_add, polylogGenSolG_one, log_ofReal_sub_one ht.2,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, add_zero, Complex.polylog_one_eq ht_norm,
      log_one_sub_ofReal ht.2]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show k + 1 + 1 = k + 2 by omega, polylogGenSolG_add_two_ofReal k ht]; ring

private lemma contDiffAt_of_hasDerivAt_nhds {f g : ℝ → ℂ} {t : ℝ} {k : ℕ}
    (hfg : ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s) (hg : ContDiffAt ℝ k g t) :
    ContDiffAt ℝ (k + 1 : ℕ) f t := by
  obtain ⟨u, hu, hfu⟩ := eventually_iff_exists_mem.mp hfg
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun τ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g τ),
      ⟨u, hu, fun τ hτ ↦ (hfu τ hτ).hasFDerivAt⟩,
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp t hg⟩

/-- Smoothness (`C^k`) of `s ↦ polylogGenSolG n (s : ℂ)` on `(0, 1)`. -/
theorem contDiffAt_polylogGenSolG_ofReal :
    ∀ (n k : ℕ) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      ContDiffAt ℝ k (fun s : ℝ ↦ polylogGenSolG n (s : ℂ)) t
  | 0, k, t, ht => by
    have hreal : ContDiffAt ℝ k (fun s : ℝ ↦ s / (1 - s)) t :=
      contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (by linarith [ht.2])
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp t hreal).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with s; simp [polylogGenSolG_zero]
  | 1, k, t, ht => by
    have hev : (fun s : ℝ ↦ polylogGenSolG 1 (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (Real.log (1 - s) : ℂ) + Real.pi * Complex.I := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [polylogGenSolG_one, log_ofReal_sub_one hs.2]
    have hlog : ContDiffAt ℝ k (fun s : ℝ ↦ Real.log (1 - s)) t :=
      (Real.contDiffAt_log.mpr (by linarith [ht.2])).comp t (contDiffAt_const.sub contDiffAt_id)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp t hlog).add
      (contDiffAt_const (𝕜 := ℝ))).congr_of_eventuallyEq hev
  | n + 2, 0, t, ht =>
    contDiffAt_zero.mpr ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds ht, fun s hs ↦
      (hasDerivAt_polylogGenSolG_ofReal (n := n + 2) (by omega) hs).continuousAt.continuousWithinAt⟩
  | n + 2, k + 1, t, ht => by
    have hderiv : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt (fun u : ℝ ↦ polylogGenSolG (n + 2) (u : ℂ))
        (polylogGenSolG (n + 1) (s : ℂ) / (s : ℂ)) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hasDerivAt_polylogGenSolG_ofReal (n := n + 2) (by omega) hs
    have hinv : ContDiffAt ℝ k (fun s : ℝ ↦ (s : ℂ)⁻¹) t := by
      refine (Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (contDiffAt_id.inv ht.1.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Filter.univ_mem] with s; simp
    have hg : ContDiffAt ℝ k (fun s : ℝ ↦ polylogGenSolG (n + 1) (s : ℂ) / (s : ℂ)) t := by
      simpa only [div_eq_mul_inv] using (contDiffAt_polylogGenSolG_ofReal (n + 1) k ht).mul hinv
    exact contDiffAt_of_hasDerivAt_nhds hderiv hg

end PolylogKernelG

end Papers.arxiv_1207_1126

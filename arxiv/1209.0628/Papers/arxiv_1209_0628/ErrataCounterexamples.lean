module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen,
   "Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
   polynomials", arXiv:1209.0628 (v2), https://arxiv.org/abs/1209.0628, DOI:
   https://doi.org/10.1155/2014/760613. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1209_0628.FactorialSums
public import Papers.arxiv_1209_0628.HarmonicSums
public import Papers.arxiv_1209_0628.MatrixFormulation

/-!
# Counterexamples to Printed Formulas in `arXiv:1209.0628v2`

This module provides compiling Lean 4 counterexamples on canonical `Mathlib` and `PaperLib`
carriers (`Polynomial.genocchi`, `genocchiNumber`, `Polynomial.bernoulli`, `Polynomial.euler`,
`harmonic`, and the paper's polynomial families and matrix) for every printed formula in
Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
Polynomials involving Bernoulli and Euler polynomials* (`arXiv:1209.0628v2`) that disagrees with
its mathematical left-hand side under the paper's standing assumptions ($n \ge 1$).

Every counterexample below uses positive indices $n \ge 1$ and avoids division by zero and
out-of-range index artifacts; where a printed corollary contains an undefined negative index
$E_{-1}$ or singular summand $l = k - 1$, the counterexample quantifies universally over all
rational values assigned to $E_{-1}$ or explicitly omits the singular summand.

## Main declarations

- `counterexample_theorem_2_1`, `counterexample_eq_23_a0`, `counterexample_eq_24_a1`:
  discrepancies in Theorem 2.1 and Equations (23)–(24) at $n = 2$
- `counterexample_corollary_2_2`: discrepancy in Corollary 2.2 at $n = 2, x = 0$ for any $E_{-1}$
- `counterexample_theorem_2_3`, `counterexample_corollary_2_4`: discrepancies in Theorem 2.3
  and Corollary 2.4 at $n = 2, x = 0$
- `counterexample_theorem_2_5_literal`, `counterexample_theorem_2_5_reindexed`: discrepancies in
  Theorem 2.5 at $n = 1, x = 0$ (both with literal $G_{l-j+1}$ and reindexed $G_{j-l+1}$)
- `counterexample_theorem_2_6`, `counterexample_eq_30_a0`,
  `counterexample_corollary_2_7_omitting_singular`, `counterexample_corollary_2_8`: discrepancies
  in Theorem 2.6 (Equation (28)), Equation (30), Corollary 2.7, and Corollary 2.8
- `counterexample_eq_34_derivative`, `counterexample_p_nth_derivative`,
  `counterexample_eq_36_harmonic_coeff`, `counterexample_theorem_2_9`,
  `counterexample_corollary_2_10`: discrepancies in Equations (34) and (36), $p^{(n)}(x)$,
  Theorem 2.9, and Corollary 2.10 at $n = 2$
- `counterexample_sec3_genocchi_four`, `counterexample_sec3_cubic_matrix`: sign discrepancy in
  $G_4(x) = 4x^3 - 6x^2 - 1$ and the cubic transition matrix entry $g_{1,4} = -1$ in Section 3
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section HelperEvaluations

private lemma eval_euler_zero_zero : (Polynomial.euler 0).eval 0 = 1 := by
  rw [← genocchiNumber_div_succ_eq_eval_euler_zero]
  norm_num [genocchiNumber_one]

private lemma eval_euler_one_zero : (Polynomial.euler 1).eval 0 = -(1 / 2 : ℚ) := by
  rw [← genocchiNumber_div_succ_eq_eval_euler_zero]
  norm_num [genocchiNumber_two]

private lemma eval_euler_two_zero : (Polynomial.euler 2).eval 0 = 0 := by
  rw [← genocchiNumber_div_succ_eq_eval_euler_zero]
  norm_num [genocchiNumber_three]

private lemma eval_bernoulli_one_zero : (Polynomial.bernoulli 1).eval 0 = -(1 / 2 : ℚ) := by
  rw [Polynomial.bernoulli_eval_zero, _root_.bernoulli_one]
  norm_num

private lemma eval_bernoulli_two_zero : (Polynomial.bernoulli 2).eval 0 = 1 / 6 := by
  rw [Polynomial.bernoulli_eval_zero, bernoulli_two]
  norm_num

private lemma uniformUmbralEval_C_mul (a : ℚ) (p : ℚ[X]) :
    Polynomial.uniformUmbralEval (C a * p) = a * Polynomial.uniformUmbralEval p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma eval_genocchiPowerPoly_two_zero : (genocchiPowerPoly 2).eval 0 = -1 := by
  rw [genocchiPowerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.genocchi_zero, Polynomial.genocchi_one, Polynomial.genocchi_two]

private lemma eval_genocchiFactorialPoly_one_zero : (genocchiFactorialPoly 1).eval 0 = 1 := by
  rw [genocchiFactorialPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.genocchi_zero, Polynomial.genocchi_one]

private lemma eval_genocchiFactorialPoly_two_zero :
    (genocchiFactorialPoly 2).eval 0 = -(1 / 2 : ℚ) := by
  rw [genocchiFactorialPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Polynomial.genocchi_zero, Polynomial.genocchi_one, Polynomial.genocchi_two]

private lemma genocchiRecipPoly_two : genocchiRecipPoly 2 = X := by
  rw [genocchiRecipPoly_def]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp [Polynomial.genocchi_one]

end HelperEvaluations

section MomentsAndPowerSumErrata

/-- Printed right-hand side of Theorem 2.1 (`main.tex` lines 304–310)
evaluated at $n = 2, x = 0$. -/
noncomputable def printedTheorem21RHS_two_zero : ℚ :=
  (∑ k ∈ Finset.Ico 1 2,
    ((∑ j ∈ Finset.Icc 1 (2 - k),
        (-1 : ℚ) ^ j * (((2 - k + 1).choose j : ℚ) /
          (((2 - k + 1 : ℕ) : ℚ) * ((k + j).choose k : ℚ))) * genocchiNumber (k + j)) +
      2 * ((-1 : ℚ) ^ (2 - k + 1) * genocchiNumber 3) / ((3 : ℚ) * (Nat.choose 2 k : ℚ)) -
      2 * genocchiNumber (k + 1) / ((k + 1 : ℕ) : ℚ))) +
  ∑ k ∈ Finset.Icc 1 2,
    (((Nat.choose 4 k : ℚ) / 4) *
      ∑ l ∈ Finset.Ico (k - 1) 2,
        (2 - genocchiNumber (l + 1 - k) - genocchiNumber (2 + 1 - k))) *
      (Polynomial.bernoulli k).eval 0

/-- Counterexample to printed Theorem 2.1 (`arXiv:1209.0628v2`, lines 300–311):
at $n = 2, x = 0$, the left-hand side is $-1$ while the printed right-hand side is $-3/4$. -/
theorem counterexample_theorem_2_1 :
    (genocchiPowerPoly 2).eval 0 ≠ printedTheorem21RHS_two_zero := by
  rw [eval_genocchiPowerPoly_two_zero]
  have h : printedTheorem21RHS_two_zero = -(3 / 4 : ℚ) := by
    unfold printedTheorem21RHS_two_zero
    have h1 : Finset.Ico 1 2 = {1} := by decide
    have h2 : Finset.Icc 1 2 = {1, 2} := by decide
    have h3 : Finset.Icc 1 1 = {1} := by decide
    have h4 : Finset.Ico 0 2 = {0, 1} := by decide
    have hc42 : Nat.choose 4 2 = 6 := by decide
    rw [h1, h2]
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [h3, h4, h1, hc42, genocchiNumber_zero, genocchiNumber_one, genocchiNumber_two,
      genocchiNumber_three, eval_bernoulli_one_zero, eval_bernoulli_two_zero]
  rw [h]
  norm_num

/-- Counterexample to printed Equation (23) (`arXiv:1209.0628v2`, lines 331–334) at $n = 2$:
$\int_0^1 p_2(x)\,\mathrm{d}x = 1/2$, while the printed formula for $a_0$ evaluates to $3/2$. -/
theorem counterexample_eq_23_a0 :
    Polynomial.uniformUmbralEval (genocchiPowerPoly 2) ≠
      ∑ k ∈ Finset.Ico 1 2,
        ((∑ j ∈ Finset.Icc 1 (2 - k),
            (-1 : ℚ) ^ j * (((2 - k + 1).choose j : ℚ) /
              (((2 - k + 1 : ℕ) : ℚ) * ((k + j).choose k : ℚ))) * genocchiNumber (k + j)) +
          2 * ((-1 : ℚ) ^ (2 - k + 1) * genocchiNumber 3) / ((3 : ℚ) * (Nat.choose 2 k : ℚ)) -
          2 * genocchiNumber (k + 1) / ((k + 1 : ℕ) : ℚ)) := by
  have hlhs : Polynomial.uniformUmbralEval (genocchiPowerPoly 2) = 1 / 2 := by
    rw [genocchiPowerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Polynomial.genocchi_zero, zero_mul,
      zero_add, Polynomial.genocchi_one, one_mul, Polynomial.genocchi_two, map_add, map_sub,
      Polynomial.uniformUmbralEval_one]
    have hX1 : Polynomial.uniformUmbralEval (X ^ 1 : ℚ[X]) = 1 / 2 := by
      rw [Polynomial.uniformUmbralEval_X_pow]; norm_num
    have h2X : Polynomial.uniformUmbralEval ((2 : ℚ[X]) * X) = 1 := by
      rw [show (2 : ℚ[X]) = C (2 : ℚ) from (map_ofNat C 2).symm,
        uniformUmbralEval_C_mul, Polynomial.uniformUmbralEval_X]
      norm_num
    rw [hX1, h2X]
    norm_num
  have hrhs :
      (∑ k ∈ Finset.Ico 1 2,
        ((∑ j ∈ Finset.Icc 1 (2 - k),
            (-1 : ℚ) ^ j * (((2 - k + 1).choose j : ℚ) /
              (((2 - k + 1 : ℕ) : ℚ) * ((k + j).choose k : ℚ))) * genocchiNumber (k + j)) +
          2 * ((-1 : ℚ) ^ (2 - k + 1) * genocchiNumber 3) / ((3 : ℚ) * (Nat.choose 2 k : ℚ)) -
          2 * genocchiNumber (k + 1) / ((k + 1 : ℕ) : ℚ))) = 3 / 2 := by
    have h1 : Finset.Ico 1 2 = {1} := by decide
    have h3 : Finset.Icc 1 1 = {1} := by decide
    rw [h1]
    simp only [Finset.sum_singleton]
    norm_num [h3, genocchiNumber_two, genocchiNumber_three]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to printed Equation (24) (`arXiv:1209.0628v2`, lines 342–343) at $n = 2, k = 1$:
$(p_2(1) - p_2(0))/1! = 3$, whereas the printed coefficient evaluates to $5$. -/
theorem counterexample_eq_24_a1 :
    ((genocchiPowerPoly 2).eval 1 - (genocchiPowerPoly 2).eval 0) / (Nat.factorial 1 : ℚ) ≠
      ((Nat.choose 4 1 : ℚ) / 4) *
        ∑ l ∈ Finset.Ico 0 2, (2 - genocchiNumber l - genocchiNumber 2) := by
  have hlhs : ((genocchiPowerPoly 2).eval 1 - (genocchiPowerPoly 2).eval 0) /
      (Nat.factorial 1 : ℚ) = 3 := by
    rw [genocchiPowerPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.genocchi_zero, Polynomial.genocchi_one, Polynomial.genocchi_two]
    norm_num
  have hrhs : ((Nat.choose 4 1 : ℚ) / 4) *
      ∑ l ∈ Finset.Ico 0 2, (2 - genocchiNumber l - genocchiNumber 2) = 5 := by
    have h4 : Finset.Ico 0 2 = {0, 1} := by decide
    rw [h4, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [genocchiNumber_zero, genocchiNumber_one, genocchiNumber_two]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to printed Corollary 2.2 (`arXiv:1209.0628v2`, lines 353–369) at $n = 2, x = 0$:
for *every* rational value `eNeg1` assigned to the out-of-range symbol $E_{-1}$ at $l = k - 1$, the
printed right-hand side evaluates to $-3/4 \ne -1$. -/
theorem counterexample_corollary_2_2 (eNeg1 : ℚ) :
    (genocchiPowerPoly 2).eval 0 ≠
      (∑ k ∈ Finset.Ico 1 2,
        ((∑ j ∈ Finset.Icc 1 (2 - k),
            (-1 : ℚ) ^ j * ((((k + j : ℕ) : ℚ) * ((2 - k + 1).choose j : ℚ)) /
              (((2 - k + 1 : ℕ) : ℚ) * ((k + j).choose j : ℚ))) *
              (Polynomial.euler (k + j - 1)).eval 0) +
          2 * ((-1 : ℚ) ^ (2 - k + 1) * (Polynomial.euler 2).eval 0) / (Nat.choose 2 k : ℚ) -
          2 * (Polynomial.euler k).eval 0)) +
      ∑ k ∈ Finset.Icc 1 2,
        (((Nat.choose 4 k : ℚ) / 4) *
          ∑ l ∈ Finset.Ico (k - 1) 2,
            (2 - (if l = k - 1 then (0 : ℚ) * eNeg1
                  else ((l + 1 - k : ℕ) : ℚ) * (Polynomial.euler (l - k)).eval 0) -
              ((2 + 1 - k : ℕ) : ℚ) * (Polynomial.euler (2 - k)).eval 0)) *
          (Polynomial.bernoulli k).eval 0 := by
  rw [eval_genocchiPowerPoly_two_zero]
  have h1 : Finset.Ico 1 2 = {1} := by decide
  have h2 : Finset.Icc 1 2 = {1, 2} := by decide
  have h3 : Finset.Icc 1 1 = {1} := by decide
  have h4 : Finset.Ico 0 2 = {0, 1} := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [h1, h2]
  simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [h3, h4, h1, hc42, eval_euler_zero_zero, eval_euler_one_zero, eval_euler_two_zero,
    eval_bernoulli_one_zero, eval_bernoulli_two_zero]

/-- Counterexample to printed Theorem 2.3 (`arXiv:1209.0628v2`, lines 371–379):
at $n = 2, x = 0$, the left-hand side is $-1$ while the printed right-hand side is $-9/4$. -/
theorem counterexample_theorem_2_3 :
    (genocchiPowerPoly 2).eval 0 ≠
      ∑ k ∈ Finset.range 3,
        (((3 : ℚ) * (Nat.choose 2 k : ℚ)) -
          ((Nat.choose 3 k : ℚ) / 2) *
            ∑ l ∈ Finset.Ico k 2, (genocchiNumber (l - k) - genocchiNumber (2 - k))) *
          (Polynomial.euler k).eval 0 := by
  rw [eval_genocchiPowerPoly_two_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h02 : Finset.Ico 0 2 = {0, 1} := by decide
  have h12 : Finset.Ico 1 2 = {1} := by decide
  have h22 : Finset.Ico 2 2 = ∅ := by decide
  rw [h02, h12, h22]
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton, Finset.sum_empty]
  norm_num [genocchiNumber_zero, genocchiNumber_one, genocchiNumber_two,
    eval_euler_zero_zero, eval_euler_one_zero, eval_euler_two_zero]

/-- Counterexample to printed Corollary 2.4 (`arXiv:1209.0628v2`, lines 405–418) at $n = 2, x = 0$:
for *every* rational value `eNeg1` assigned to $E_{-1}$ at $l = k$, the printed right-hand side
evaluates to $-9/4 \ne -1$. -/
theorem counterexample_corollary_2_4 (eNeg1 : ℚ) :
    (genocchiPowerPoly 2).eval 0 ≠
      ∑ k ∈ Finset.range 3,
        (((3 : ℚ) * (Nat.choose 2 k : ℚ)) -
          ((Nat.choose 3 k : ℚ) / 2) *
            ∑ l ∈ Finset.Ico k 2,
              ((if l = k then (0 : ℚ) * eNeg1
                else ((l - k : ℕ) : ℚ) * (Polynomial.euler (l - k - 1)).eval 0) -
                ((2 - k : ℕ) : ℚ) * (Polynomial.euler (2 - k - 1)).eval 0)) *
          (Polynomial.euler k).eval 0 := by
  rw [eval_genocchiPowerPoly_two_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h02 : Finset.Ico 0 2 = {0, 1} := by decide
  have h12 : Finset.Ico 1 2 = {1} := by decide
  have h22 : Finset.Ico 2 2 = ∅ := by decide
  rw [h02, h12, h22]
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton, Finset.sum_empty]
  norm_num [eval_euler_zero_zero, eval_euler_one_zero, eval_euler_two_zero]

end MomentsAndPowerSumErrata

section FactorialSumErrata

/-- Counterexample to printed Theorem 2.5 (`arXiv:1209.0628v2`, lines 423–432) at $n = 1, x = 0$
with the literal index $G_{l - j + 1}$ (here $l = 1$ and $j \in \{0, 1\}$, so $l - j + 1 \in
\{2, 1\}$ is positive): LHS $= 1$, printed RHS $= 5/2$. -/
theorem counterexample_theorem_2_5_literal :
    (genocchiFactorialPoly 1).eval 0 ≠
      ∑ l ∈ Finset.Icc (1 : ℕ) 1,
        (((2 : ℚ) ^ ((l : ℤ) - 2) / (l.factorial : ℚ)) *
            (∑ j ∈ Finset.Icc (l - 1) 1,
              (2 - genocchiNumber (l + 1 - j)) /
                (((j + 1 - l).factorial : ℚ) * ((1 - j).factorial : ℚ))) *
            (Polynomial.genocchi l).eval 0 +
          ((2 : ℚ) ^ ((l : ℤ) - 2) / ((l.factorial : ℚ) * ((1 + 1 - l).factorial : ℚ))) *
            genocchiNumber (1 + 1 - l) * (Polynomial.genocchi l).eval 0) := by
  rw [eval_genocchiFactorialPoly_one_zero]
  have h11 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have h01 : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
  rw [h11, Finset.sum_singleton]
  simp only [Nat.sub_self, h01, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  norm_num [Polynomial.genocchi_one, genocchiNumber_one, genocchiNumber_two]

/-- Counterexample to Theorem 2.5 (`arXiv:1209.0628v2`, lines 423–432) at $n = 1, x = 0$ even
after correcting the transposed index $G_{l - j + 1}$ to $G_{j - l + 1}$: LHS $= 1$, RHS $= 2$. -/
theorem counterexample_theorem_2_5_reindexed :
    (genocchiFactorialPoly 1).eval 0 ≠
      ∑ l ∈ Finset.Icc (1 : ℕ) 1,
        (((2 : ℚ) ^ ((l : ℤ) - 2) / (l.factorial : ℚ)) *
            (∑ j ∈ Finset.Icc (l - 1) 1,
              (2 - genocchiNumber (j + 1 - l)) /
                (((j + 1 - l).factorial : ℚ) * ((1 - j).factorial : ℚ))) *
            (Polynomial.genocchi l).eval 0 +
          ((2 : ℚ) ^ ((l : ℤ) - 2) / ((l.factorial : ℚ) * ((1 + 1 - l).factorial : ℚ))) *
            genocchiNumber (1 + 1 - l) * (Polynomial.genocchi l).eval 0) := by
  rw [eval_genocchiFactorialPoly_one_zero]
  have h11 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have h01 : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
  rw [h11, Finset.sum_singleton]
  simp only [Nat.sub_self, h01, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  norm_num [Polynomial.genocchi_one, genocchiNumber_zero, genocchiNumber_one]

/-- Printed right-hand side of Theorem 2.6 (Equation (28), `main.tex` lines
468–475) evaluated at $n = 2, x = 0$. -/
noncomputable def printedTheorem26RHS_two_zero : ℚ :=
  (-2 * genocchiNumber 3 / 3) +
  (∑ l ∈ Finset.Ico 1 2,
    ((∑ j ∈ Finset.Icc 1 (2 - l),
        ((-1 : ℚ) ^ j / ((l.factorial : ℚ) * ((2 - l + 1).factorial : ℚ))) *
          (((2 - l + 1).choose j : ℚ) / ((l + j).choose l : ℚ)) * genocchiNumber (l + j)) +
      2 * ((-1 : ℚ) ^ (2 - l + 1) * genocchiNumber 3) / ((3 : ℚ) * (Nat.choose 2 l : ℚ)))) +
  ∑ k ∈ Finset.Icc 1 2,
    (((2 : ℚ) ^ (k - 1) / (k.factorial : ℚ)) *
        (∑ l ∈ Finset.Icc (k - 1) 2,
          (2 - genocchiNumber (l + 1 - k)) /
            (((l + 1 - k).factorial : ℚ) * ((2 - l).factorial : ℚ))) -
      ((2 : ℚ) ^ (k - 1) / ((k.factorial : ℚ) * ((2 + 1 - k).factorial : ℚ))) *
        genocchiNumber (2 + 1 - k)) *
      (Polynomial.bernoulli k).eval 0

/-- Counterexample to printed Theorem 2.6 (Equation (28), `arXiv:1209.0628v2`,
lines 463–477): at $n = 2, x = 0$, LHS $= -1/2$ while the printed RHS is $-7/6$. -/
theorem counterexample_theorem_2_6 :
    (genocchiFactorialPoly 2).eval 0 ≠ printedTheorem26RHS_two_zero := by
  rw [eval_genocchiFactorialPoly_two_zero]
  have h : printedTheorem26RHS_two_zero = -(7 / 6 : ℚ) := by
    unfold printedTheorem26RHS_two_zero
    have h1 : Finset.Ico 1 2 = {1} := by decide
    have h2 : Finset.Icc 1 2 = {1, 2} := by decide
    have h3 : Finset.Icc 1 1 = {1} := by decide
    have h02 : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [h1, h2]
    simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [h3, h02, h2, genocchiNumber_zero, genocchiNumber_one, genocchiNumber_two,
      genocchiNumber_three, eval_bernoulli_one_zero, eval_bernoulli_two_zero]
  rw [h]
  norm_num

/-- Counterexample to printed Equation (30) (`arXiv:1209.0628v2`, lines 492–495) for $a_0$ at
$n = 3$: $\int_0^1 q_3(x)\,\mathrm{d}x = 1/6$, whereas the printed formula evaluates to $-1/4$. -/
theorem counterexample_eq_30_a0 :
    Polynomial.uniformUmbralEval (genocchiFactorialPoly 3) ≠
      (-2 * genocchiNumber 4 / 4) +
      ∑ l ∈ Finset.Ico 1 3,
        ((∑ j ∈ Finset.Icc 1 (3 - l),
            ((-1 : ℚ) ^ j / ((l.factorial : ℚ) * ((3 - l + 1).factorial : ℚ))) *
              (((3 - l + 1).choose j : ℚ) / ((l + j).choose l : ℚ)) * genocchiNumber (l + j)) +
          2 * ((-1 : ℚ) ^ (3 - l + 1) * genocchiNumber 4) / ((4 : ℚ) * (Nat.choose 3 l : ℚ))) := by
  have hlhs : Polynomial.uniformUmbralEval (genocchiFactorialPoly 3) = 1 / 6 := by
    rw [genocchiFactorialPoly_eq_double_arg, genocchi_three]
    have hcomp : ((3 : ℚ[X]) * X ^ 2 - 3 * X).comp (2 * X) = 12 * X ^ 2 - 6 * X := by
      simp only [sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp]
      ring
    rw [hcomp, uniformUmbralEval_C_mul, map_sub]
    have h12 : Polynomial.uniformUmbralEval ((12 : ℚ[X]) * X ^ 2) = 4 := by
      rw [show (12 : ℚ[X]) = C (12 : ℚ) from (map_ofNat C 12).symm,
        uniformUmbralEval_C_mul, Polynomial.uniformUmbralEval_X_pow]
      norm_num
    have h6 : Polynomial.uniformUmbralEval ((6 : ℚ[X]) * X) = 3 := by
      rw [show (6 : ℚ[X]) = C (6 : ℚ) from (map_ofNat C 6).symm,
        uniformUmbralEval_C_mul, Polynomial.uniformUmbralEval_X]
      norm_num
    rw [h12, h6]
    norm_num
  have hrhs :
      (-2 * genocchiNumber 4 / 4) +
      (∑ l ∈ Finset.Ico 1 3,
        ((∑ j ∈ Finset.Icc 1 (3 - l),
            ((-1 : ℚ) ^ j / ((l.factorial : ℚ) * ((3 - l + 1).factorial : ℚ))) *
              (((3 - l + 1).choose j : ℚ) / ((l + j).choose l : ℚ)) * genocchiNumber (l + j)) +
          2 * ((-1 : ℚ) ^ (3 - l + 1) * genocchiNumber 4) / ((4 : ℚ) * (Nat.choose 3 l : ℚ)))) =
        -(1 / 4 : ℚ) := by
    have h13 : Finset.Ico 1 3 = {1, 2} := by decide
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    have h11 : Finset.Icc 1 1 = {1} := by decide
    rw [h13, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [h12, h11, genocchiNumber_two, genocchiNumber_three, genocchiNumber_four]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample to printed Corollary 2.7 (`arXiv:1209.0628v2`, lines 516–532) at $n = 2, x = 0$:
the printed inner sum starts at $l = k - 1$ (which divides by $l - k + 1 = 0$ and evaluates
$(-1)!$ and $E_{-1}$); even after omitting that singular $l = k - 1$ summand (starting at $l = k$),
the right-hand side evaluates to $-1 \ne -1/2$. -/
theorem counterexample_corollary_2_7_omitting_singular :
    (genocchiFactorialPoly 2).eval 0 ≠
      (-2 * (Polynomial.euler 2).eval 0) +
      (∑ l ∈ Finset.Ico 1 2,
        ((∑ j ∈ Finset.Icc 1 (2 - l),
            ((-1 : ℚ) ^ j / ((l.factorial : ℚ) * ((2 - l + 1).factorial : ℚ))) *
              ((((l + j : ℕ) : ℚ) * ((2 - l + 1).choose j : ℚ)) / ((l + j).choose l : ℚ)) *
              (Polynomial.euler (l + j - 1)).eval 0) +
          2 * ((-1 : ℚ) ^ (2 - l + 1) * (Polynomial.euler 2).eval 0) / (Nat.choose 2 l : ℚ))) +
      ∑ k ∈ Finset.Icc 1 2,
        (((2 : ℚ) ^ (k - 1) / (k.factorial : ℚ)) *
            (∑ l ∈ Finset.Icc k 2,
              ((2 / ((l - k + 1 : ℕ) : ℚ) - (Polynomial.euler (l - k)).eval 0) /
                (((l - k).factorial : ℚ) * ((2 - l).factorial : ℚ)))) -
          ((2 : ℚ) ^ (k - 1) / ((k.factorial : ℚ) * ((2 - k).factorial : ℚ))) *
            (Polynomial.euler (2 - k)).eval 0) *
          (Polynomial.bernoulli k).eval 0 := by
  rw [eval_genocchiFactorialPoly_two_zero]
  have h1 : Finset.Ico 1 2 = {1} := by decide
  have h2 : Finset.Icc 1 2 = {1, 2} := by decide
  have h3 : Finset.Icc 1 1 = {1} := by decide
  have h22 : Finset.Icc 2 2 = {2} := by decide
  rw [h1, h2]
  simp only [Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num [h3, h2, h22, eval_euler_zero_zero, eval_euler_one_zero, eval_euler_two_zero,
    eval_bernoulli_one_zero, eval_bernoulli_two_zero]

/-- Counterexample to printed Corollary 2.8 (`arXiv:1209.0628v2`, lines 549–554) at $n = 2, x = 0$:
$\frac{1}{2!} G_2(0) = -1/2$, while the printed right-hand side of Equation (28) / Theorem 2.6
(cited via the typo "Theorem 2.4" on line 552) evaluates to $-7/6$. -/
theorem counterexample_corollary_2_8 :
    ((Nat.factorial 2 : ℚ)⁻¹) * (Polynomial.genocchi 2).eval (2 * 0) ≠
      printedTheorem26RHS_two_zero := by
  have hlhs : ((Nat.factorial 2 : ℚ)⁻¹) * (Polynomial.genocchi 2).eval (2 * 0) = -(1 / 2 : ℚ) := by
    simp [Polynomial.genocchi_two]
  have h26 := counterexample_theorem_2_6
  rw [eval_genocchiFactorialPoly_two_zero] at h26
  rw [hlhs]
  exact h26

end FactorialSumErrata

section HarmonicSumAndMatrixErrata

/-- Counterexample to printed Equation (34) (`arXiv:1209.0628v2`, lines 576–581) at
$n = 2, k = 1, x = 1$: for $p_2(X) = X$, $p_2'(1) = 1$, whereas the printed right-hand side
$C_1 (1^1 + G_1(1))$ equals $2$. -/
theorem counterexample_eq_34_derivative :
    (Polynomial.derivative^[1] (genocchiRecipPoly 2)).eval 1 ≠
      harmonicCoeff 2 1 * ((1 : ℚ) ^ (2 - 1) + (Polynomial.genocchi (2 - 1)).eval 1) := by
  rw [genocchiRecipPoly_two]
  have hc : harmonicCoeff 2 1 = 1 := by
    rw [harmonicCoeff_eq_harmonic_sub (by omega : 1 < 2)]
    simp [harmonic]
  rw [hc]
  simp [Polynomial.genocchi_one]

/-- Counterexample to the printed claim $p_n^{(n)}(x) = C_{n-1} = (n - 1)! H_{n - 1}$
(`arXiv:1209.0628v2`, lines 590–597) at $n = 2$: $\deg p_2 = 1$, so
$p_2^{(2)}(X) = 0 \ne 1 = C_1$. -/
theorem counterexample_p_nth_derivative :
    Polynomial.derivative^[2] (genocchiRecipPoly 2) ≠ C (harmonicCoeff 2 1) := by
  rw [genocchiRecipPoly_two]
  have hc : harmonicCoeff 2 1 = 1 := by
    rw [harmonicCoeff_eq_harmonic_sub (by omega : 1 < 2)]
    simp [harmonic]
  rw [hc]
  intro h
  have hev := congr_arg (Polynomial.eval 0) h
  simp at hev

/-- Counterexample to printed Equation (36) (`arXiv:1209.0628v2`, lines 632–635) at $n = 2, k = 2$:
$C_1 / 2! = 1/2$, whereas the printed right-hand side $\frac{\binom{2}{2}}{2 - 2 + 1}(H_1 - H_0)$
equals $1$ (missing the factor $1/n$). -/
theorem counterexample_eq_36_harmonic_coeff :
    harmonicCoeff 2 1 / (Nat.factorial 2 : ℚ) ≠
      (Nat.choose 2 2 : ℚ) / ((2 - 2 + 1 : ℕ) : ℚ) * (harmonic (2 - 1) - harmonic (2 - 2)) := by
  rw [harmonicCoeff_eq_harmonic_sub (by omega : 1 < 2)]
  simp [harmonic]

/-- Counterexample to printed Theorem 2.9 (`arXiv:1209.0628v2`, lines 556–566)
at $n = 2, x = 0$: LHS $= 0$ while the printed RHS evaluates to $-1$. -/
theorem counterexample_theorem_2_9 :
    (genocchiRecipPoly 2).eval 0 ≠
      ∑ k ∈ Finset.range 3,
        (((Nat.choose 2 k : ℚ) / (2 * ((2 - k + 1 : ℕ) : ℚ))) * (harmonic 1 - harmonic (2 - k)) -
          ((Nat.choose 2 k : ℚ) / 4) *
            ∑ l ∈ Finset.Ico k 2,
              (2 - genocchiNumber (l - k + 1)) /
                (((2 - l : ℕ) : ℚ) * ((l - k + 1 : ℕ) : ℚ))) *
          (Polynomial.genocchi k).eval 0 := by
  rw [genocchiRecipPoly_two, eval_X, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h12 : Finset.Ico 1 2 = {1} := by decide
  have h22 : Finset.Ico 2 2 = ∅ := by decide
  rw [h12, h22]
  simp only [Finset.sum_singleton, Finset.sum_empty, Polynomial.genocchi_zero, eval_zero, mul_zero,
    zero_add]
  norm_num [Polynomial.genocchi_one, Polynomial.genocchi_two, genocchiNumber_one, harmonic]

/-- Counterexample to printed Corollary 2.10 (`arXiv:1209.0628v2`, lines 642–651) at $n = 2, x = 0$:
LHS $= 0$ while the printed RHS evaluates to $-1$. -/
theorem counterexample_corollary_2_10 :
    (genocchiRecipPoly 2).eval 0 ≠
      ∑ k ∈ Finset.Icc 1 2,
        (((Nat.choose 2 k : ℚ) / (2 * ((2 - k + 1 : ℕ) : ℚ))) * (harmonic 1 - harmonic (2 - k)) -
          ((Nat.choose 2 k : ℚ) / 4) *
            ∑ l ∈ Finset.Ico k 2,
              (2 / ((l - k + 1 : ℕ) : ℚ) - (Polynomial.euler (l - k)).eval 0) /
                ((2 - l : ℕ) : ℚ)) *
          ((k : ℚ) * (Polynomial.euler (k - 1)).eval 0) := by
  rw [genocchiRecipPoly_two, eval_X]
  have h12c : Finset.Icc 1 2 = {1, 2} := by decide
  have h12 : Finset.Ico 1 2 = {1} := by decide
  have h22 : Finset.Ico 2 2 = ∅ := by decide
  rw [h12c, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h12, h22]
  simp only [Finset.sum_singleton, Finset.sum_empty]
  norm_num [eval_euler_zero_zero, eval_euler_one_zero, harmonic]

/-- Counterexample to the printed Section 3 formula $G_4(x) = 4 x^3 - 6 x^2 - 1$
(`arXiv:1209.0628v2`, line 715): the constant term is $G_4(0) = G_4 = +1$, not $-1$. -/
theorem counterexample_sec3_genocchi_four :
    Polynomial.genocchi 4 ≠ 4 * X ^ 3 - 6 * X ^ 2 - 1 := by
  rw [genocchi_four]
  intro h
  have hev := congr_arg (Polynomial.eval 0) h
  norm_num at hev

/-- Counterexample to the printed entry $g_{1,4} = -1$ of the cubic transition matrix in Section 3
(`arXiv:1209.0628v2`, line 747): `genocchiMatrix 3 0 3 = 1 ≠ -1`. -/
theorem counterexample_sec3_cubic_matrix :
    genocchiMatrix 3 0 3 ≠ -1 := by
  rw [genocchiMatrix_eq_coeff]
  change (Polynomial.genocchi 4).coeff 0 ≠ -1
  rw [genocchi_four]
  norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow]

end HarmonicSumAndMatrixErrata

end Papers.arxiv_1209_0628

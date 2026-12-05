module

/- Source paper attribution (adapted work):
Mehmet Acikgoz and Serkan Araci, "A new approach to modified q-Bernstein polynomials
for functions of two variables with their generating and interpolation functions",
arXiv:1205.4192 (2012-05-18), https://arxiv.org/abs/1205.4192v1 (also published in
Turkish Journal of Analysis and Number Theory, 2013, Vol. 1, No. 1, 36-42,
DOI: 10.12691/tjant-1-1-8). Original paper copyright (c) 2012 the authors, licensed
under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see CC BY 3.0 Sections 5-6). Modifications: AI-generated Lean 4 formalization adapted
from the source preprint; no endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Enumerative.QStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1205_4192.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Modified $q$-Bernstein Identities via Higher-Order Bernoulli and $q$-Stirling Numbers

This module formalizes the generating-function, forward-difference, and $q$-difference identities
connecting two-variable modified $q$-Bernstein polynomials to higher-order Nörlund Bernoulli
polynomials, classical Stirling numbers of the second kind, Gaussian $q$-binomial coefficients, and
Carlitz $q$-Stirling numbers of the second kind:

1. **Nörlund higher-order Bernoulli numbers and polynomials**:
   `norlundBernoulliNum`, `norlundBernoulliPoly`, and `norlundBernoulliEval`, boundary evaluations
   at $n = 0$, $k = 0$, $k = 1$, and $x = 0$, formal power-series identities in `PowerSeries ℝ`,
   and convergent complex and real exponential generating series on the open disk of radius $2\pi$.
2. **Stirling numbers of the second kind and Bernoulli-Stirling expansions**:
   convergent exponential generating series of `Nat.stirlingSecond` and univariate/bivariate
   Cauchy-product expansions of `modQBernstein` and `modQBernstein2D` in terms of
   `norlundBernoulliEval` and `Nat.stirlingSecond`.
3. **Classical shift difference operator expansions**:
   binomial expansion of iterated forward differences `(fwdDiff 1)^[n] f 0`, finite-difference
   formula $S(n, k) = \frac{\Delta^k 0^n}{k!}$, and the resulting forward-difference representation
   of `modQBernstein2D`.
4. **Iterated $q$-difference operator, real Gaussian $q$-binomials, and $q$-Stirling expansions**:
   shift operator `shiftOp` and `shiftEnd`, iterated $q$-difference operator `qDiffIter` and its
   commuting operator-product representation, alternating Gaussian $q$-binomial expansion at $0$
   (together with a counterexample witness to the $q^{\binom{n}{2}}$ exponent misprint), real-upper
   Gaussian $q$-binomial `realQBinom`, explicit alternating sum, umbral $q$-difference formula,
   exponential generating series, and falling $q$-bracket expansion for
   `QAnalogue.tildeQStirlingSecond`, and the normalized factorial-moment expansion of
   `modQBernstein2D` (together with a counterexample witness to the unsubscripted classical binomial
   misprint).

## Main declarations

- `norlundBernoulliNum`, `norlundBernoulliPoly`, `norlundBernoulliEval`,
  `norlundBernoulliEval_eq_sum`, `norlundBernoulliNum_zero_right`,
  `norlundBernoulliPoly_zero_right`, `norlundBernoulliEval_zero_right`,
  `norlundBernoulliNum_zero_left`, `norlundBernoulliPoly_zero_left`,
  `norlundBernoulliEval_zero_left`, `norlundBernoulliNum_one_left`,
  `norlundBernoulliPoly_one_left`, `norlundBernoulliEval_one_left`,
  `eval_zero_norlundBernoulliPoly`, `norlundBernoulliEval_zero`
- `bernoulliPowerSeries_pow_mul_exp_sub_one_pow`, `bernoulliPowerSeries_pow_mul_rescale_exp`,
  `hasSum_norlundBernoulliEval_complex`, `hasSum_norlundBernoulliEval`,
  `hasSum_norlundBernoulliEval_of_ne_zero`
- `hasSum_stirlingSecond_mul_pow_div_factorial`, `tsum_stirlingSecond_mul_pow_div_factorial`,
  `modQBernstein_eq_sum_norlundBernoulli_stirlingSecond`,
  `modQBernstein2D_eq_sum_norlundBernoulli_stirlingSecond`
- `fwdDiff_iter_zero_eq_sum`, `hasSum_fwdDiff_iter_pow_zero_div_factorial`,
  `stirlingSecond_eq_fwdDiff_iter_pow_zero_div_factorial`,
  `modQBernstein2D_eq_sum_norlundBernoulli_fwdDiff`
- `shiftOp`, `shiftEnd`, `qDiffIter`, `qDiffIter_eq_list_prod_shiftEnd`, `qDiffIter_one_left`,
  `qDiffIter_apply_eq_sum`, `qDiffIter_zero_eq_sum`, `qDiffIter_zero_ne_typo_sum_witness`
- `realQBinom`, `qFactorial_pos`, `realQBinom_mul_qFactorial`, `realQBinom_natCast`,
  `realQBinom_one_left`, `realQBinom_one_left_eq_ringChoose`, `prod_qBracket_sub_qInt_eq`
- `pow_mul_qFactorial_mul_tildeQStirlingSecond`, `tildeQStirlingSecond_eq_sum`,
  `tildeQStirlingSecond_eq_sum_reflect`, `qDiffIter_qBracket_pow_zero`,
  `tildeQStirlingSecond_eq_qDiffIter`, `hasSum_tildeQStirlingSecond_div_factorial`,
  `qBracket_pow_eq_sum_tildeQStirlingSecond`
- `modQBernstein2D_moment_eq_sum_tildeQStirlingSecond`,
  `modQBernstein2D_moment_eq_sum_tildeQStirlingSecond_unitInterval`,
  `modQBernstein2D_moment_ne_classical_choose_witness`

## Source correspondence

- `main.tex` (`arXiv:1205.4192v1`):
  - Section 2 (lines 670–683): Nörlund higher-order Bernoulli polynomials and numbers
    (`norlundBernoulliNum`, `norlundBernoulliPoly`, `norlundBernoulliEval`,
    `bernoulliPowerSeries_pow_mul_rescale_exp`, `hasSum_norlundBernoulliEval_complex`,
    `hasSum_norlundBernoulliEval`)
  - Section 2 (lines 684–731): Eq. (80) (`hasSum_stirlingSecond_mul_pow_div_factorial`) and
    Theorem 10 (`modQBernstein2D_eq_sum_norlundBernoulli_stirlingSecond`)
  - Section 2 (lines 733–775): Eq. (90) (`fwdDiff_iter_zero_eq_sum`), Eq. (91)
    (`stirlingSecond_eq_fwdDiff_iter_pow_zero_div_factorial`), and Eq. (92)
    (`modQBernstein2D_eq_sum_norlundBernoulli_fwdDiff`)
  - Section 2 (lines 777–801): Eq. (93) (`qDiffIter`, `qDiffIter_eq_list_prod_shiftEnd`), Eq. (94)
    (`qDiffIter_zero_eq_sum`, `qDiffIter_zero_ne_typo_sum_witness`), and Eq. (95) (`realQBinom`,
    `realQBinom_natCast`)
  - Section 2 (lines 803–850): $q$-Stirling generating function and alternating-sum / $q$-difference
    identities (`hasSum_tildeQStirlingSecond_div_factorial`, `tildeQStirlingSecond_eq_sum`,
    `tildeQStirlingSecond_eq_qDiffIter`), Eqs. (98)–(99)
    (`qBracket_pow_eq_sum_tildeQStirlingSecond`), and Theorem 11
    (`modQBernstein2D_moment_eq_sum_tildeQStirlingSecond`,
    `modQBernstein2D_moment_eq_sum_tildeQStirlingSecond_unitInterval`,
    `modQBernstein2D_moment_ne_classical_choose_witness`)

## Formalization Notes

In Eq. (94) (lines 792–794), the printed factor $q^{\binom{n}{2}}$ inside the $k$-sum should be
$q^{\binom{k}{2}}$ (as used on line 831); see `qDiffIter_zero_eq_sum` and
`qDiffIter_zero_ne_typo_sum_witness`. In Eq. (95) (line 799), the upper argument on the left is
printed as $n$ while the right-hand side uses $x$. In the $q$-Stirling generating function (line
826), $e^{[i]_q t}$ has dummy index $j$ ($e^{[j]_q t}$), and $\Delta_q^k 0^n$ on line 833 denotes
the umbral evaluation $\Delta_q^k ([x]_q^n)\big|_{x=0}$ (`tildeQStirlingSecond_eq_qDiffIter`). In
Theorem 11 (lines 804–818), the moment identity requires $l \le n$ and $l \le m$ and uses the
Gaussian $q$-binomials $\binom{x}{k}_q \binom{y}{j}_q$ (`realQBinom`) as derived in Eqs. (98)–(99)
rather than classical binomials $\binom{x}{k} \binom{y}{j}$; see
`modQBernstein2D_moment_eq_sum_tildeQStirlingSecond_unitInterval` and
`modQBernstein2D_moment_ne_classical_choose_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1205_4192

open scoped Polynomial unitInterval

/-! ### 1. Nörlund higher-order Bernoulli numbers and polynomials -/

section NorlundBernoulli

/-- Higher-order Nörlund Bernoulli number $B_n^{(k)} \in \mathbb{Q}$ of order $k \in \mathbb{N}$,
defined as $n!$ times the $X^n$-coefficient of `(bernoulliPowerSeries ℚ) ^ k`. -/
noncomputable def norlundBernoulliNum (k n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n ((bernoulliPowerSeries ℚ) ^ k)

/-- Definitional unfolding of `norlundBernoulliNum`. -/
theorem norlundBernoulliNum_def (k n : ℕ) :
    norlundBernoulliNum k n =
      (n.factorial : ℚ) * PowerSeries.coeff n ((bernoulliPowerSeries ℚ) ^ k) := rfl

/-- Higher-order Nörlund Bernoulli polynomial $B_n^{(k)}(X) \in \mathbb{Q}[X]$ of order
$k \in \mathbb{N}$, defined by $\sum_{m=0}^n \binom{n}{m} B_m^{(k)} X^{n - m}$. -/
noncomputable def norlundBernoulliPoly (k n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.monomial (n - m) ((n.choose m : ℚ) * norlundBernoulliNum k m)

/-- Definitional unfolding of `norlundBernoulliPoly`. -/
theorem norlundBernoulliPoly_def (k n : ℕ) :
    norlundBernoulliPoly k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.monomial (n - m) ((n.choose m : ℚ) * norlundBernoulliNum k m) := rfl

/-- Real evaluation $B_n^{(k)}(x) \in \mathbb{R}$ of the $n$-th Nörlund Bernoulli polynomial of
order $k$ at $x \in \mathbb{R}$. -/
noncomputable def norlundBernoulliEval (k n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (norlundBernoulliPoly k n)

/-- Definitional unfolding of `norlundBernoulliEval`. -/
theorem norlundBernoulliEval_def (k n : ℕ) (x : ℝ) :
    norlundBernoulliEval k n x = Polynomial.aeval x (norlundBernoulliPoly k n) := rfl

/-- Explicit binomial-sum expansion of `norlundBernoulliEval`. -/
theorem norlundBernoulliEval_eq_sum (k n : ℕ) (x : ℝ) :
    norlundBernoulliEval k n x =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * (norlundBernoulliNum k m : ℝ) * x ^ (n - m) := by
  rw [norlundBernoulliEval_def, norlundBernoulliPoly_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.aeval_monomial, eq_ratCast]
  push_cast
  ring

private lemma constantCoeff_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (bernoulliPowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp

private lemma map_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.map (algebraMap ℚ R) (bernoulliPowerSeries ℚ) = bernoulliPowerSeries R := by
  ext n
  simp [bernoulliPowerSeries]

private lemma coeff_bernoulliPowerSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R] (k n : ℕ) :
    PowerSeries.coeff n ((bernoulliPowerSeries R) ^ k) =
      algebraMap ℚ R (norlundBernoulliNum k n / (n.factorial : ℚ)) := by
  rw [← map_bernoulliPowerSeries R, ← map_pow, PowerSeries.coeff_map, norlundBernoulliNum_def]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_div_cancel_left₀ _ hn0]

/-- Degree-$0$ evaluation $B_0^{(k)} = 1$ of `norlundBernoulliNum`. -/
@[simp, grind =]
theorem norlundBernoulliNum_zero_right (k : ℕ) : norlundBernoulliNum k 0 = 1 := by
  rw [norlundBernoulliNum_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_bernoulliPowerSeries, one_pow]

/-- Degree-$0$ evaluation $B_0^{(k)}(X) = 1$ of `norlundBernoulliPoly`. -/
@[simp, grind =]
theorem norlundBernoulliPoly_zero_right (k : ℕ) : norlundBernoulliPoly k 0 = 1 := by
  simp [norlundBernoulliPoly_def]

/-- Degree-$0$ evaluation $B_0^{(k)}(x) = 1$ of `norlundBernoulliEval`. -/
@[simp, grind =]
theorem norlundBernoulliEval_zero_right (k : ℕ) (x : ℝ) : norlundBernoulliEval k 0 x = 1 := by
  simp [norlundBernoulliEval_def]

/-- Order-$0$ specialization $B_n^{(0)} = \delta_{n, 0}$ of `norlundBernoulliNum`. -/
theorem norlundBernoulliNum_zero_left (n : ℕ) :
    norlundBernoulliNum 0 n = if n = 0 then 1 else 0 := by
  rw [norlundBernoulliNum_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

/-- Order-$0$ specialization $B_n^{(0)}(X) = X^n$ of `norlundBernoulliPoly`. -/
@[simp, grind =]
theorem norlundBernoulliPoly_zero_left (n : ℕ) : norlundBernoulliPoly 0 n = Polynomial.X ^ n := by
  rw [norlundBernoulliPoly_def, Finset.sum_eq_single 0]
  · simp [Polynomial.monomial_one_right_eq_X_pow]
  · intro m _ hm0
    simp [norlundBernoulliNum_zero_left, hm0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- Order-$0$ specialization $B_n^{(0)}(x) = x^n$ of `norlundBernoulliEval`. -/
@[simp, grind =]
theorem norlundBernoulliEval_zero_left (n : ℕ) (x : ℝ) : norlundBernoulliEval 0 n x = x ^ n := by
  simp [norlundBernoulliEval_def]

/-- Order-$1$ specialization $B_n^{(1)} = B_n$ of `norlundBernoulliNum` to Mathlib's `bernoulli`. -/
@[simp, grind =]
theorem norlundBernoulliNum_one_left (n : ℕ) :
    norlundBernoulliNum 1 n = _root_.bernoulli n := by
  rw [norlundBernoulliNum_def, pow_one, bernoulliPowerSeries, PowerSeries.coeff_mk, eq_ratCast,
    Rat.cast_id]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel₀ _ hn0

/-- Order-$1$ specialization $B_n^{(1)}(X) = B_n(X)$ of `norlundBernoulliPoly` to
`Polynomial.bernoulli`. -/
@[simp, grind =]
theorem norlundBernoulliPoly_one_left (n : ℕ) :
    norlundBernoulliPoly 1 n = Polynomial.bernoulli n := by
  rw [norlundBernoulliPoly_def, Polynomial.bernoulli]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norlundBernoulliNum_one_left, mul_comm]

/-- Order-$1$ specialization $B_n^{(1)}(x) = B_n(x)$ of `norlundBernoulliEval`. -/
@[simp, grind =]
theorem norlundBernoulliEval_one_left (n : ℕ) (x : ℝ) :
    norlundBernoulliEval 1 n x = Polynomial.aeval x (Polynomial.bernoulli n) := by
  simp [norlundBernoulliEval_def]

/-- Constant-term evaluation $B_n^{(k)}(0) = B_n^{(k)}$ for `norlundBernoulliPoly`. -/
@[simp, grind =]
theorem eval_zero_norlundBernoulliPoly (k n : ℕ) :
    (norlundBernoulliPoly k n).eval 0 = norlundBernoulliNum k n := by
  rw [norlundBernoulliPoly_def, Polynomial.eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    have hlt : m < n := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hm) hmn
    have hsub : n - m ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [Polynomial.eval_monomial, zero_pow hsub]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Evaluation $B_n^{(k)}(0) = B_n^{(k)}$ of `norlundBernoulliEval` at $x = 0$. -/
@[simp, grind =]
theorem norlundBernoulliEval_zero (k n : ℕ) :
    norlundBernoulliEval k n 0 = (norlundBernoulliNum k n : ℝ) := by
  rw [norlundBernoulliEval_eq_sum, Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    have hlt : m < n := Nat.lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hm) hmn
    have hsub : n - m ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [zero_pow hsub]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Formal power-series identity
$(\sum_{n \ge 0} B_n \frac{X^n}{n!})^k (e^X - 1)^k = X^k$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem bernoulliPowerSeries_pow_mul_exp_sub_one_pow (k : ℕ) :
    (bernoulliPowerSeries ℝ) ^ k * (PowerSeries.exp ℝ - 1) ^ k = PowerSeries.X ^ k := by
  rw [← mul_pow, bernoulliPowerSeries_mul_exp_sub_one]

/-- Formal exponential generating series of `norlundBernoulliEval` in
$\mathbb{R}\llbracket X \rrbracket$:
$(\sum_{n \ge 0} B_n \frac{X^n}{n!})^k e^{x X} = \sum_{n \ge 0} B_n^{(k)}(x) \frac{X^n}{n!}$. -/
theorem bernoulliPowerSeries_pow_mul_rescale_exp (k : ℕ) (x : ℝ) :
    (bernoulliPowerSeries ℝ) ^ k * PowerSeries.rescale x (PowerSeries.exp ℝ) =
      PowerSeries.mk fun n ↦ norlundBernoulliEval k n x / (n.factorial : ℝ) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((bernoulliPowerSeries ℝ) ^ k) *
      PowerSeries.coeff j (PowerSeries.rescale x (PowerSeries.exp ℝ))),
    norlundBernoulliEval_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Finset.mem_range_succ_iff.mp hm
  rw [coeff_bernoulliPowerSeries_pow ℝ k m, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast, eq_ratCast]
  push_cast
  have hfac : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  rw [← hfac]
  ring

private lemma coeff_bernoulliPowerSeries_pow_mul_rescale_exp_complex (k n : ℕ) (x : ℝ) :
    PowerSeries.coeff n
        ((bernoulliPowerSeries ℂ) ^ k * PowerSeries.rescale (x : ℂ) (PowerSeries.exp ℂ)) =
      (norlundBernoulliEval k n x : ℂ) / (n.factorial : ℂ) := by
  have hmap :
      PowerSeries.map Complex.ofRealHom
          ((bernoulliPowerSeries ℝ) ^ k * PowerSeries.rescale x (PowerSeries.exp ℝ)) =
        (bernoulliPowerSeries ℂ) ^ k * PowerSeries.rescale (x : ℂ) (PowerSeries.exp ℂ) := by
    ext m
    simp only [map_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_bernoulliPowerSeries_pow ℝ k p.1,
      coeff_bernoulliPowerSeries_pow ℂ k p.1, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_exp, eq_ratCast, eq_ratCast]
    simp
  rw [← hmap, bernoulliPowerSeries_pow_mul_rescale_exp, PowerSeries.coeff_map,
    PowerSeries.coeff_mk]
  simp

private lemma taylorSeries_bernoulliGenKernel_zero :
    TauCeti.taylorSeries (Bernoulli.bernoulliGenKernel 0) 0 = bernoulliPowerSeries ℂ := by
  have ha : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 0) 0 :=
    Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])
  ext n
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    Bernoulli.iteratedDeriv_bernoulliGenKernel_zero, bernoulliPowerSeries, PowerSeries.coeff_mk,
    eq_ratCast]
  have haeval : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) = (_root_.bernoulli n : ℂ) := by
    have h0 := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (0 : ℚ) (Polynomial.bernoulli n)
      (A := ℂ)
    simpa [eq_ratCast] using h0
  rw [haeval]
  push_cast
  ring

private lemma taylorSeries_complex_exp_const_mul (z : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (z * w)) 0 =
      PowerSeries.rescale z (PowerSeries.exp ℂ) := by
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (z * w)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hideriv : ∀ n : ℕ, iteratedDeriv n (fun w : ℂ ↦ Complex.exp (z * w)) =
      fun w ↦ z ^ n * Complex.exp (z * w) := by
    intro n
    induction n with
    | zero => ext w; simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext w
      have hd : HasDerivAt (fun u : ℂ ↦ Complex.exp (z * u)) (Complex.exp (z * w) * z) w := by
        simpa only [mul_one] using ((hasDerivAt_id' w).const_mul z).cexp
      refine ((hd.const_mul (z ^ n)).congr_deriv ?_).deriv
      rw [pow_succ]
      ring
  ext n
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    hideriv n]
  dsimp only
  rw [mul_zero, Complex.exp_zero, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    eq_ratCast]
  push_cast
  ring

/-- Complex convergent exponential generating series of the Nörlund Bernoulli polynomials on the
open disk $\|t\| < 2\pi$:
$\sum_{n=0}^{\infty} B_n^{(k)}(x) \frac{t^n}{n!} = g(0, t)^k e^{x t}$. -/
theorem hasSum_norlundBernoulliEval_complex (k : ℕ) (x : ℝ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ (norlundBernoulliEval k n x : ℂ) * (t ^ n / (n.factorial : ℂ)))
      ((Bernoulli.bernoulliGenKernel 0 t) ^ k * Complex.exp ((x : ℂ) * t)) := by
  let f : ℂ → ℂ := (Bernoulli.bernoulliGenKernel 0) ^ k * fun w ↦ Complex.exp ((x : ℂ) * w)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (2 * Real.pi)) := by
    have h1 : DifferentiableOn ℂ (Bernoulli.bernoulliGenKernel 0)
        (Metric.ball (0 : ℂ) (2 * Real.pi)) := by
      refine (Bernoulli.differentiableOn_bernoulliGenKernel 0).mono fun w hw ↦ ?_
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have h2 : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp ((x : ℂ) * w))
        (Metric.ball (0 : ℂ) (2 * Real.pi)) :=
      ((differentiable_id.const_mul (x : ℂ)).cexp).differentiableOn
    exact (h1.pow k).mul h2
  have ha0 : AnalyticAt ℂ (Bernoulli.bernoulliGenKernel 0) 0 :=
    Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])
  have haexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((x : ℂ) * w)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  have haf : AnalyticAt ℂ f 0 := (ha0.pow k).mul haexp
  have hts : TauCeti.taylorSeries f 0 =
      (bernoulliPowerSeries ℂ) ^ k * PowerSeries.rescale (x : ℂ) (PowerSeries.exp ℂ) := by
    dsimp [f]
    rw [TauCeti.taylorSeries_mul (ha0.pow k) haexp, TauCeti.taylorSeries_pow ha0 k,
      taylorSeries_bernoulliGenKernel_zero, taylorSeries_complex_exp_const_mul]
  have ht_ball : t ∈ Metric.ball (0 : ℂ) (2 * Real.pi) := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hsum := Complex.hasSum_taylorSeries_on_ball hf_diff ht_ball
  refine (hsum.congr_fun fun n ↦ ?_).trans_eq (by simp [f])
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [haf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts,
    coeff_bernoulliPowerSeries_pow_mul_rescale_exp_complex]
  ring

/-- Real convergent exponential generating series of the Nörlund Bernoulli polynomials on
$|t| < 2\pi$, with the removable-singularity value $1$ at $t = 0$. -/
theorem hasSum_norlundBernoulliEval (k : ℕ) (x : ℝ) {t : ℝ} (ht : |t| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ norlundBernoulliEval k n x * (t ^ n / (n.factorial : ℝ)))
      ((if t = 0 then 1 else t / (Real.exp t - 1)) ^ k * Real.exp (x * t)) := by
  have htC : ‖(t : ℂ)‖ < 2 * Real.pi := by simpa using ht
  have hC := Complex.hasSum_re (hasSum_norlundBernoulliEval_complex k x htC)
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm :
        (norlundBernoulliEval k n x : ℂ) * ((t : ℂ) ^ n / (n.factorial : ℂ)) =
          ((norlundBernoulliEval k n x * (t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  · have hkern :
        Bernoulli.bernoulliGenKernel 0 (t : ℂ) =
          (((if t = 0 then (1 : ℝ) else t / (Real.exp t - 1)) : ℝ) : ℂ) := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have ht0C : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
        rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 ht0C, ite_eq_right ht0]
        simp [← Complex.ofReal_exp]
    have hlim :
        (Bernoulli.bernoulliGenKernel 0 (t : ℂ)) ^ k * Complex.exp ((x : ℂ) * (t : ℂ)) =
          ((((if t = 0 then (1 : ℝ) else t / (Real.exp t - 1)) ^ k *
            Real.exp (x * t)) : ℝ) : ℂ) := by
      rw [hkern, show (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp]
      push_cast; rfl
    rw [hlim, Complex.ofReal_re]

/-- Nonzero-parameter form of the real exponential generating series
$\sum_{n=0}^{\infty} B_n^{(k)}(x) \frac{t^n}{n!} = \left(\frac{t}{e^t - 1}\right)^k e^{x t}$ for
$t \neq 0$ and $|t| < 2\pi$. -/
theorem hasSum_norlundBernoulliEval_of_ne_zero (k : ℕ) (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi) :
    HasSum
      (fun n : ℕ ↦ norlundBernoulliEval k n x * (t ^ n / (n.factorial : ℝ)))
      ((t / (Real.exp t - 1)) ^ k * Real.exp (x * t)) := by
  simpa [ht0] using hasSum_norlundBernoulliEval k x ht

end NorlundBernoulli

/-! ### 2. Stirling numbers of the second kind and Nörlund Bernoulli expansion -/

section StirlingBernoulliExpansion

/-- Real exponential generating series
$\sum_{n=0}^{\infty} S(n, k) \frac{t^n}{n!} = \frac{(e^t - 1)^k}{k!}$ valid for all
$k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasSum_stirlingSecond_mul_pow_div_factorial (k : ℕ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  refine (Real.hasSum_stirlingSecond_div_factorial k t).congr_fun fun n ↦ ?_
  ring

/-- `tsum` form of $\frac{(e^t - 1)^k}{k!} = \sum_{n=0}^{\infty} S(n, k) \frac{t^n}{n!}$ for all
$k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem tsum_stirlingSecond_mul_pow_div_factorial (k : ℕ) (t : ℝ) :
    (Real.exp t - 1) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, (Nat.stirlingSecond n k : ℝ) * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_stirlingSecond_mul_pow_div_factorial k t).tsum_eq.symm

/-- One-dimensional expansion of `modQBernstein` via higher-order Nörlund Bernoulli polynomials and
Stirling numbers of the second kind, valid for all $k, n \in \mathbb{N}$ and $q, x \in
\mathbb{R}$. -/
theorem modQBernstein_eq_sum_norlundBernoulli_stirlingSecond (k n : ℕ) (q x : ℝ) :
    modQBernstein k n q x =
      (Real.qBracket q x) ^ k *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
            (Nat.stirlingSecond (n - l) k : ℝ) := by
  let u : ℝ := Real.qBracket q (1 - x)
  let B : PowerSeries ℝ := PowerSeries.mk fun l ↦ norlundBernoulliEval k l u / (l.factorial : ℝ)
  have hps :
      B * ((k.factorial : ℝ) • PowerSeries.stirlingSecondPow ℝ k) =
        PowerSeries.X ^ k * PowerSeries.rescale u (PowerSeries.exp ℝ) := by
    dsimp [B]
    rw [← PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      ← bernoulliPowerSeries_pow_mul_rescale_exp]
    calc
      (bernoulliPowerSeries ℝ ^ k * PowerSeries.rescale u (PowerSeries.exp ℝ)) *
          (PowerSeries.exp ℝ - 1) ^ k
        = (bernoulliPowerSeries ℝ ^ k * (PowerSeries.exp ℝ - 1) ^ k) *
            PowerSeries.rescale u (PowerSeries.exp ℝ) := by ring
      _ = PowerSeries.X ^ k * PowerSeries.rescale u (PowerSeries.exp ℝ) := by
          rw [bernoulliPowerSeries_pow_mul_exp_sub_one_pow]
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  rw [mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcore :
      (n.choose k : ℝ) * u ^ (n - k) =
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * norlundBernoulliEval k l u * (Nat.stirlingSecond (n - l) k : ℝ) := by
    have hlhs :
        (n.factorial : ℝ) * PowerSeries.coeff n (B * PowerSeries.stirlingSecondPow ℝ k) =
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * norlundBernoulliEval k l u *
              (Nat.stirlingSecond (n - l) k : ℝ) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i B * PowerSeries.coeff j (PowerSeries.stirlingSecondPow ℝ k)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hle : l ≤ n := Finset.mem_range_succ_iff.mp hl
      dsimp [B]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_stirlingSecondPow, eq_ratCast]
      push_cast
      have hfac : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
      have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hnl0 : ((n - l).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
      field_simp
      rw [← hfac]
      ring
    have hrhs :
        (n.factorial : ℝ) *
            (PowerSeries.coeff n (PowerSeries.X ^ k * PowerSeries.rescale u (PowerSeries.exp ℝ)) /
              (k.factorial : ℝ)) =
          (n.choose k : ℝ) * u ^ (n - k) := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hkn
      · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
        push_cast
        have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
            (n.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp
        rw [← hfac]
        ring
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]
        simp
    rw [← hlhs, ← hrhs]
    congr 1
    exact ((eq_div_iff hk0).mpr (by rw [mul_comm]; exact hcoeff)).symm
  rw [modQBernstein_eq_prod]
  calc
    (n.choose k : ℝ) * Real.qBracket q x ^ k * u ^ (n - k)
      = Real.qBracket q x ^ k * ((n.choose k : ℝ) * u ^ (n - k)) := by ring
    _ = Real.qBracket q x ^ k *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * norlundBernoulliEval k l u *
              (Nat.stirlingSecond (n - l) k : ℝ) := by rw [hcore]

/-- Expansion of `modQBernstein2D` in terms of higher-order Nörlund Bernoulli polynomials and
Stirling numbers of the second kind, valid for all $k, j, n, m \in \mathbb{N}$ and
$q, x, y \in \mathbb{R}$. -/
theorem modQBernstein2D_eq_sum_norlundBernoulli_stirlingSecond (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (n.choose l : ℝ) * (m.choose r : ℝ) *
            norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
            norlundBernoulliEval j r (Real.qBracket q (1 - y)) *
            (Nat.stirlingSecond (n - l) k : ℝ) * (Nat.stirlingSecond (m - r) j : ℝ) := by
  rw [modQBernstein2D_eq_mul, modQBernstein_eq_sum_norlundBernoulli_stirlingSecond,
    modQBernstein_eq_sum_norlundBernoulli_stirlingSecond]
  calc
    (Real.qBracket q x ^ k *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
            (Nat.stirlingSecond (n - l) k : ℝ)) *
      (Real.qBracket q y ^ j *
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * norlundBernoulliEval j r (Real.qBracket q (1 - y)) *
            (Nat.stirlingSecond (m - r) j : ℝ))
      = Real.qBracket q x ^ k * Real.qBracket q y ^ j *
          ((∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
                (Nat.stirlingSecond (n - l) k : ℝ)) *
            ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * norlundBernoulliEval j r (Real.qBracket q (1 - y)) *
                (Nat.stirlingSecond (m - r) j : ℝ)) := by ring
    _ = Real.qBracket q x ^ k * Real.qBracket q y ^ j *
          ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
            (n.choose l : ℝ) * (m.choose r : ℝ) *
              norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
              norlundBernoulliEval j r (Real.qBracket q (1 - y)) *
              (Nat.stirlingSecond (n - l) k : ℝ) * (Nat.stirlingSecond (m - r) j : ℝ) := by
        congr 1
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring

end StirlingBernoulliExpansion

/-! ### 3. Classical shift difference operator and forward-difference expansions -/

section ForwardDifference

private lemma eq_of_hasSum_div_factorial_real {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ t : ℝ, HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (hb : ∀ t : ℝ, HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) (f t))
    (n : ℕ) : a n = b n := by
  have hps₁ : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ a k / (k.factorial : ℝ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    exact (ha t).congr_fun fun k ↦ by ring
  have hps₂ : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ b k / (k.factorial : ℝ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    exact (hb t).congr_fun fun k ↦ by ring
  have heq := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (hps₁.eq_formalMultilinearSeries hps₂)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_left_inj₀ hn0).mp (congrFun heq n)

/-- Binomial expansion of the $n$-th forward difference at $0$:
$\Delta^n f(0) = \sum_{k=0}^n \binom{n}{k} (-1)^{n - k} f(k)$ for all $n \in \mathbb{N}$ and
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem fwdDiff_iter_zero_eq_sum (n : ℕ) (f : ℝ → ℝ) :
    (fwdDiff (1 : ℝ))^[n] f 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * f k := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zero_add, nsmul_one, zsmul_eq_mul]
  push_cast
  ring

/-- Exponential generating series of $\frac{\Delta^k 0^n}{k!}$ summing to $\frac{(e^t - 1)^k}{k!}$
for all $k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasSum_fwdDiff_iter_pow_zero_div_factorial (k : ℕ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (((fwdDiff (1 : ℝ))^[k] (fun x : ℝ ↦ x ^ n) 0) / (k.factorial : ℝ)) *
          (t ^ n / (n.factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  have hexp : ∀ l : ℕ,
      HasSum
        (fun n : ℕ ↦
          ((k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) * (l : ℝ) ^ n) * (t ^ n / (n.factorial : ℝ)))
        ((k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) * Real.exp ((l : ℝ) * t)) := fun l ↦ by
    have h0 : HasSum (fun n : ℕ ↦ ((l : ℝ) * t) ^ n / (n.factorial : ℝ))
        (Real.exp ((l : ℝ) * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((l : ℝ) * t)
    refine (h0.mul_left ((k.choose l : ℝ) * (-1 : ℝ) ^ (k - l))).congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  have hsum := hasSum_sum (s := Finset.range (k + 1)) fun l _ ↦ hexp l
  have hdiv := hsum.div_const (k.factorial : ℝ)
  have hbinom :
      (∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * (-1 : ℝ) ^ (k - l) * Real.exp ((l : ℝ) * t)) =
        (Real.exp t - 1) ^ k := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Real.exp_nat_mul]
    ring
  rw [hbinom] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  rw [fwdDiff_iter_zero_eq_sum k (fun x : ℝ ↦ x ^ n), ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Classical forward-difference identity $S(n, k) = \frac{\Delta^k 0^n}{k!}$ valid for all
$n, k \in \mathbb{N}$. -/
theorem stirlingSecond_eq_fwdDiff_iter_pow_zero_div_factorial (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) =
      ((fwdDiff (1 : ℝ))^[k] (fun x : ℝ ↦ x ^ n) 0) / (k.factorial : ℝ) :=
  eq_of_hasSum_div_factorial_real
    (fun t ↦ hasSum_stirlingSecond_mul_pow_div_factorial k t)
    (fun t ↦ hasSum_fwdDiff_iter_pow_zero_div_factorial k t) n

/-- Expansion of `modQBernstein2D` in terms of higher-order Nörlund Bernoulli polynomials and
normalized forward differences $\frac{\Delta^k 0^{n - l}}{k!}$ and $\frac{\Delta^j 0^{m - r}}{j!}$,
valid for all $k, j, n, m \in \mathbb{N}$ and $q, x, y \in \mathbb{R}$. -/
theorem modQBernstein2D_eq_sum_norlundBernoulli_fwdDiff (k j n m : ℕ) (q x y : ℝ) :
    modQBernstein2D k j n m q x y =
      (Real.qBracket q x) ^ k * (Real.qBracket q y) ^ j *
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          (n.choose l : ℝ) * (m.choose r : ℝ) *
            norlundBernoulliEval k l (Real.qBracket q (1 - x)) *
            norlundBernoulliEval j r (Real.qBracket q (1 - y)) *
            (((fwdDiff (1 : ℝ))^[k] (fun u : ℝ ↦ u ^ (n - l)) 0) / (k.factorial : ℝ)) *
            (((fwdDiff (1 : ℝ))^[j] (fun u : ℝ ↦ u ^ (m - r)) 0) / (j.factorial : ℝ)) := by
  rw [modQBernstein2D_eq_sum_norlundBernoulli_stirlingSecond]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← stirlingSecond_eq_fwdDiff_iter_pow_zero_div_factorial (n - l) k,
    ← stirlingSecond_eq_fwdDiff_iter_pow_zero_div_factorial (m - r) j]

end ForwardDifference

/-! ### 4. Iterated $q$-difference operator, real Gaussian $q$-binomials, and $q$-Stirling -/

section QDifferenceAndQStirling

/-- Unit shift operator $(E f)(x) = f(x + 1)$ on functions $\mathbb{R} \to \mathbb{R}$. -/
def shiftOp (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + 1)

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def (f : ℝ → ℝ) (x : ℝ) : shiftOp f x = f (x + 1) := rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (f : ℝ → ℝ) (x : ℝ) : shiftOp f x = f (x + 1) := rfl

/-- The unit shift operator $E$ bundled as an $\mathbb{R}$-linear endomorphism of
$\mathbb{R} \to \mathbb{R}$. -/
def shiftEnd : Module.End ℝ (ℝ → ℝ) where
  toFun := shiftOp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `shiftEnd`. -/
theorem shiftEnd_def (f : ℝ → ℝ) : shiftEnd f = shiftOp f := rfl

/-- Pointwise evaluation of `shiftEnd`. -/
@[simp, grind =]
theorem shiftEnd_apply (f : ℝ → ℝ) (x : ℝ) : shiftEnd f x = f (x + 1) := rfl

/-- Iterated $q$-difference operator $\Delta_q^n$ on $\mathbb{R} \to \mathbb{R}$, defined
recursively by $\Delta_q^0 f = f$ and $(\Delta_q^{n + 1} f)(x) = (\Delta_q^n f)(x + 1) - q^n
(\Delta_q^n f)(x)$. -/
noncomputable def qDiffIter (q : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦ qDiffIter q n f (x + 1) - q ^ n * qDiffIter q n f x

/-- Structural unfolding of `qDiffIter`. -/
theorem qDiffIter_def (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    qDiffIter q n f =
      match n with
      | 0 => f
      | m + 1 => fun x ↦ qDiffIter q m f (x + 1) - q ^ m * qDiffIter q m f x := by
  cases n <;> rfl

/-- Base case $\Delta_q^0 f = f$ of `qDiffIter`. -/
@[simp, grind =]
theorem qDiffIter_zero (q : ℝ) (f : ℝ → ℝ) : qDiffIter q 0 f = f := rfl

/-- Step recurrence $\Delta_q^{n + 1} f = E(\Delta_q^n f) - q^n \Delta_q^n f$ of `qDiffIter`. -/
@[grind =]
theorem qDiffIter_succ (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    qDiffIter q (n + 1) f = fun x ↦ qDiffIter q n f (x + 1) - q ^ n * qDiffIter q n f x := rfl

/-- Pointwise step recurrence of `qDiffIter`. -/
@[simp, grind =]
theorem qDiffIter_succ_apply (q : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    qDiffIter q (n + 1) f x = qDiffIter q n f (x + 1) - q ^ n * qDiffIter q n f x := rfl

private lemma commute_shiftEnd_sub_smul (q : ℝ) (i j : ℕ) :
    Commute
      (shiftEnd - (q ^ i) • (1 : Module.End ℝ (ℝ → ℝ)))
      (shiftEnd - (q ^ j) • (1 : Module.End ℝ (ℝ → ℝ))) := by
  ext f x
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    shiftEnd_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Commuting linear-endomorphism product representation
$\Delta_q^n = \prod_{j=0}^{n - 1} (E - q^j I)$ on $\mathbb{R} \to \mathbb{R}$. -/
theorem qDiffIter_eq_list_prod_shiftEnd (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    qDiffIter q n f =
      (((List.range n).map fun j ↦
        shiftEnd - (q ^ j) • (1 : Module.End ℝ (ℝ → ℝ))).prod) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g : ℕ → Module.End ℝ (ℝ → ℝ) := fun j ↦ shiftEnd - (q ^ j) • (1 : Module.End ℝ (ℝ → ℝ))
    have hcomm : Commute (((List.range n).map g).prod) (g n) := by
      refine Commute.list_prod_left _ _ fun u hu ↦ ?_
      rcases List.mem_map.mp hu with ⟨j, _, rfl⟩
      exact commute_shiftEnd_sub_smul q j n
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]
    change qDiffIter q (n + 1) f = (((List.range n).map g).prod * g n) f
    rw [hcomm.eq, mul_apply_eq_comp, ← ih]
    ext x
    simp [g]

/-- At $q = 1$, `qDiffIter 1 n` specializes to the $n$-th iterate `(fwdDiff 1)^[n]`. -/
theorem qDiffIter_one_left (n : ℕ) (f : ℝ → ℝ) :
    qDiffIter 1 n f = (fwdDiff (1 : ℝ))^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    ext x
    simp [fwdDiff]

private lemma choose_two_succ_eq (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Alternating Gaussian $q$-binomial expansion of `qDiffIter` at an arbitrary point $x \in
\mathbb{R}$:
$(\Delta_q^n f)(x) = \sum_{k=0}^n \binom{n}{k}_q (-1)^k q^{\binom{k}{2}} f(x + (n - k))$. -/
theorem qDiffIter_apply_eq_sum (q : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    qDiffIter q n f x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) * f (x + ((n - k : ℕ) : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [qDiffIter_succ_apply, ih (x + 1), ih x]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) *
              f (x + 1 + ((n - k : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (n + 2),
            QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) *
              f (x + ((n + 1 - k : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ (fun k ↦ QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) *
        f (x + ((n + 1 - k : ℕ) : ℝ))) (n + 1)]
      rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have hsub : ((n + 1 - k : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by
        rw [show n + 1 - k = (n - k) + 1 by omega]
        push_cast; rfl
      rw [hsub]
      ring_nf
    let t1 : ℕ → ℝ := fun k ↦
      QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) * f (x + ((n + 1 - k : ℕ) : ℝ))
    let t2 : ℕ → ℝ := fun k ↦
      QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) * f (x + ((n - k : ℕ) : ℝ))
    let t3 : ℕ → ℝ := fun k ↦
      QAnalogue.qBinom q (n + 1) k * (-1 : ℝ) ^ k * q ^ (k.choose 2) *
        f (x + ((n + 1 - k : ℕ) : ℝ))
    rw [h1]
    change (∑ k ∈ Finset.range (n + 2), t1 k) - q ^ n * (∑ k ∈ Finset.range (n + 1), t2 k) =
      ∑ k ∈ Finset.range (n + 2), t3 k
    rw [Finset.sum_range_succ' t1 (n + 1), Finset.sum_range_succ' t3 (n + 1)]
    have h0_eq : t1 0 = t3 0 := by simp [t1, t3]
    have hrest :
        (∑ k ∈ Finset.range (n + 1), t1 (k + 1)) - q ^ n * (∑ k ∈ Finset.range (n + 1), t2 k) =
          ∑ k ∈ Finset.range (n + 1), t3 (k + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [t1, t2, t3]
      have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have hpow : q ^ n = q ^ (n - k) * q ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [Nat.succ_sub_succ_eq_sub, QAnalogue.qBinom_succ_succ', choose_two_succ_eq, pow_succ,
        pow_add q k (k.choose 2), hpow]
      ring
    linarith

/-- Alternating Gaussian $q$-binomial expansion of `qDiffIter` at $x = 0$:
$\Delta_q^n f(0) = \sum_{k=0}^n \binom{n}{k}_q (-1)^k q^{\binom{k}{2}} f(n - k)$ for all
$q \in \mathbb{R}$, $n \in \mathbb{N}$, and $f : \mathbb{R} \to \mathbb{R}$. -/
theorem qDiffIter_zero_eq_sum (q : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    qDiffIter q n f 0 =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (-1 : ℝ) ^ k * q ^ (k.choose 2) * f ((n - k : ℕ) : ℝ) := by
  simpa using qDiffIter_apply_eq_sum q n f 0

/-- Counterexample witness on $f = \mathrm{id}$ (continuous on $[0, 1]$), $n = 2$, and $q = 1 / 2$:
$\Delta_{1/2}^2 \mathrm{id}(0) = 1 / 2$, whereas replacing $q^{\binom{k}{2}}$ by $q^{\binom{n}{2}}$
inside the $k$-sum yields $1 / 4 \neq 1 / 2$. -/
theorem qDiffIter_zero_ne_typo_sum_witness :
    qDiffIter (1 / 2) 2 id 0 ≠
      ∑ k ∈ Finset.range (2 + 1),
        QAnalogue.qBinom (1 / 2 : ℝ) 2 k * (-1 : ℝ) ^ k *
          (1 / 2 : ℝ) ^ (Nat.choose 2 2) * id ((2 - k : ℕ) : ℝ) := by
  have hlhs : qDiffIter (1 / 2) 2 id 0 = 1 / 2 := by
    simp only [qDiffIter_succ_apply, qDiffIter_zero, id_eq]
    norm_num
  have hrhs :
      (∑ k ∈ Finset.range (2 + 1),
        QAnalogue.qBinom (1 / 2 : ℝ) 2 k * (-1 : ℝ) ^ k *
          (1 / 2 : ℝ) ^ (Nat.choose 2 2) * id ((2 - k : ℕ) : ℝ)) = 1 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    have hq21 : QAnalogue.qBinom (1 / 2 : ℝ) 2 1 = 3 / 2 := by
      rw [QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
      norm_num
    simp only [QAnalogue.qBinom_zero_right, hq21, QAnalogue.qBinom_self,
      show Nat.choose 2 2 = 1 from rfl, id_eq]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-! ### 5. Real-upper-argument Gaussian $q$-binomial coefficients -/

/-- Real-upper-argument Gaussian $q$-binomial coefficient
$\binom{x}{k}_q = \frac{\prod_{i=0}^{k - 1} [x - i]_q}{[k]_q!}$ for $q, x \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
noncomputable def realQBinom (q x : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, Real.qBracket q (x - i)) / QAnalogue.qFactorial q k

/-- Definitional unfolding of `realQBinom`. -/
theorem realQBinom_def (q x : ℝ) (k : ℕ) :
    realQBinom q x k =
      (∏ i ∈ Finset.range k, Real.qBracket q (x - i)) / QAnalogue.qFactorial q k := rfl

/-- Zero-lower-index evaluation $\binom{x}{0}_q = 1$ of `realQBinom`. -/
@[simp, grind =]
theorem realQBinom_zero (q x : ℝ) : realQBinom q x 0 = 1 := by
  simp [realQBinom_def]

/-- First-lower-index evaluation $\binom{x}{1}_q = [x]_q$ of `realQBinom`. -/
@[simp, grind =]
theorem realQBinom_one (q x : ℝ) : realQBinom q x 1 = Real.qBracket q x := by
  simp [realQBinom_def]

private lemma qInt_pos_of_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < QAnalogue.qInt q (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qInt_succ]
    exact add_pos ih (pow_pos hq (n + 1))

/-- Positivity $[k]_q! > 0$ of `QAnalogue.qFactorial` for every $q > 0$ and $k \in \mathbb{N}$. -/
theorem qFactorial_pos {q : ℝ} (hq : 0 < q) (k : ℕ) : 0 < QAnalogue.qFactorial q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_pos ih (qInt_pos_of_pos hq k)

/-- Denominator-cleared identity $\binom{x}{k}_q [k]_q! = \prod_{i=0}^{k - 1} [x - i]_q$ for
$q > 0$. -/
theorem realQBinom_mul_qFactorial {q : ℝ} (hq : 0 < q) (x : ℝ) (k : ℕ) :
    realQBinom q x k * QAnalogue.qFactorial q k =
      ∏ i ∈ Finset.range k, Real.qBracket q (x - i) :=
  div_mul_cancel₀ _ (qFactorial_pos hq k).ne'

private lemma prod_qInt_sub_mul_qFactorial (q : ℝ) {n k : ℕ} (h : k ≤ n) :
    (∏ i ∈ Finset.range k, QAnalogue.qInt q (n - i)) * QAnalogue.qFactorial q (n - k) =
      QAnalogue.qFactorial q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ n := Nat.le_of_succ_le h
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    calc
      (∏ i ∈ Finset.range (k + 1), QAnalogue.qInt q (n - i)) *
          QAnalogue.qFactorial q (n - (k + 1))
        = (∏ i ∈ Finset.range k, QAnalogue.qInt q (n - i)) *
            (QAnalogue.qFactorial q (n - (k + 1)) * QAnalogue.qInt q ((n - (k + 1)) + 1)) := by
          rw [Finset.prod_range_succ, ← hsub]
          ring
      _ = (∏ i ∈ Finset.range k, QAnalogue.qInt q (n - i)) * QAnalogue.qFactorial q (n - k) := by
          rw [← QAnalogue.qFactorial_succ, ← hsub]
      _ = QAnalogue.qFactorial q n := ih hle

/-- On natural-number upper arguments $x = n$, `realQBinom` agrees with `QAnalogue.qBinom` for
every $q > 0$ and $n, k \in \mathbb{N}$. -/
theorem realQBinom_natCast {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realQBinom q (n : ℝ) k = QAnalogue.qBinom q n k := by
  rw [realQBinom_def]
  by_cases hkn : k ≤ n
  · have hprod :
        ∏ i ∈ Finset.range k, Real.qBracket q ((n : ℝ) - i) =
          ∏ i ∈ Finset.range k, QAnalogue.qInt q (n - i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hkn
      have hcast : (n : ℝ) - (i : ℝ) = (((n - i : ℕ) : ℤ) : ℝ) := by
        rw [Int.cast_natCast, Nat.cast_sub hin]
      rw [hcast, Real.qBracket_intCast hq, qBracket_natCast]
    rw [hprod]
    have hfk : QAnalogue.qFactorial q k ≠ 0 := (qFactorial_pos hq k).ne'
    have hfnk : QAnalogue.qFactorial q (n - k) ≠ 0 := (qFactorial_pos hq (n - k)).ne'
    refine (div_eq_iff hfk).mpr ?_
    refine mul_right_cancel₀ hfnk ?_
    rw [prod_qInt_sub_mul_qFactorial q hkn, QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hzero : ∏ i ∈ Finset.range k, Real.qBracket q ((n : ℝ) - i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)
    rw [hzero, zero_div, QAnalogue.qBinom_eq_zero_of_lt q hlt]

/-- Classical specialization of `realQBinom` at $q = 1$:
$\binom{x}{k}_1 = \frac{\prod_{i=0}^{k - 1} (x - i)}{k!}$. -/
theorem realQBinom_one_left (x : ℝ) (k : ℕ) :
    realQBinom 1 x k = (∏ i ∈ Finset.range k, (x - i)) / (k.factorial : ℝ) := by
  simp [realQBinom_def]

/-- Agreement of `realQBinom 1 x k` with Mathlib's `Ring.choose x k` on $\mathbb{R}$. -/
theorem realQBinom_one_left_eq_ringChoose (x : ℝ) (k : ℕ) :
    realQBinom 1 x k = Ring.choose x k := by
  have hprod : ∏ i ∈ Finset.range k, (x - i) = (descPochhammer ℤ k).smeval x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [realQBinom_one_left, hprod, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hk0]

/-- Falling $q$-bracket factorization for real arguments $x \in \mathbb{R}$ and $q > 0$:
$\prod_{i=0}^{k - 1} ([x]_q - [i]_q) = q^{\binom{k}{2}} \prod_{i=0}^{k - 1} [x - i]_q$. -/
theorem prod_qBracket_sub_qInt_eq {q : ℝ} (hq : 0 < q) (x : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (Real.qBracket q x - QAnalogue.qInt q i) =
      q ^ (k.choose 2) * ∏ i ∈ Finset.range k, Real.qBracket q (x - i) := by
  have hterm : ∀ i : ℕ, Real.qBracket q x - QAnalogue.qInt q i =
      q ^ i * Real.qBracket q (x - i) := fun i ↦ by
    have hadd := Real.qBracket_add hq (i : ℝ) (x - i)
    have hi : Real.qBracket q (i : ℝ) = QAnalogue.qInt q i := by
      simpa using Real.qBracket_intCast hq (i : ℤ)
    rw [add_sub_cancel, hi, Real.rpow_natCast] at hadd
    linarith
  calc
    ∏ i ∈ Finset.range k, (Real.qBracket q x - QAnalogue.qInt q i)
      = ∏ i ∈ Finset.range k, (q ^ i * Real.qBracket q (x - i)) :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
    _ = (∏ i ∈ Finset.range k, q ^ i) * ∏ i ∈ Finset.range k, Real.qBracket q (x - i) :=
          Finset.prod_mul_distrib
    _ = q ^ (k.choose 2) * ∏ i ∈ Finset.range k, Real.qBracket q (x - i) := by
          congr 1
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.prod_range_succ, ih, ← pow_add, add_comm, ← choose_two_succ_eq]

/-! ### 6. Carlitz $q$-Stirling generating function, $q$-difference formula, and moments -/

private lemma sum_alternating_qBinom_eq_zero (q : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (k + 1) j =
      0 := by
  have hconst : ∀ m : ℕ, qDiffIter q (m + 1) (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    intro m
    induction m with
    | zero => ext x; simp
    | succ m ih =>
      ext x
      rw [qDiffIter_succ_apply, ih]
      simp
  have h0 := (qDiffIter_zero_eq_sum q (k + 1) (fun _ : ℝ ↦ (1 : ℝ))).symm
  rw [hconst k] at h0
  dsimp only at h0
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
  ring

/-- Denominator-free alternating Gaussian $q$-binomial identity for Carlitz $q$-Stirling numbers of
the second kind over $\mathbb{R}$:
$q^{\binom{k}{2}} [k]_q! \tilde{S}_q(n, k) = \sum_{j=0}^k (-1)^j q^{\binom{j}{2}} \binom{k}{j}_q
[k - j]_q^n$. -/
theorem pow_mul_qFactorial_mul_tildeQStirlingSecond (q : ℝ) (n k : ℕ) :
    q ^ (k.choose 2) * QAnalogue.qFactorial q k * QAnalogue.tildeQStirlingSecond q n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
          (QAnalogue.qInt q (k - j)) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [QAnalogue.tildeQStirlingSecond_zero_succ, mul_zero, pow_zero, mul_one]
      exact (sum_alternating_qBinom_eq_zero q k).symm
  | succ n ih =>
    cases k with
    | zero => simp [zero_pow (Nat.succ_ne_zero n)]
    | succ k =>
      have hstep :
          (∑ j ∈ Finset.range (k + 2),
              (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (k + 1) j *
                (QAnalogue.qInt q (k + 1 - j)) ^ n) +
            q ^ k *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
                  (QAnalogue.qInt q (k - j)) ^ n) =
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
                (QAnalogue.qInt q (k + 1 - j)) ^ n := by
        let s1 : ℕ → ℝ := fun j ↦
          (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (k + 1) j *
            (QAnalogue.qInt q (k + 1 - j)) ^ n
        let s2 : ℕ → ℝ := fun j ↦
          (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
            (QAnalogue.qInt q (k - j)) ^ n
        let s3 : ℕ → ℝ := fun j ↦
          (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
            (QAnalogue.qInt q (k + 1 - j)) ^ n
        change (∑ j ∈ Finset.range (k + 2), s1 j) + q ^ k * (∑ j ∈ Finset.range (k + 1), s2 j) =
          ∑ j ∈ Finset.range (k + 1), s3 j
        rw [Finset.sum_range_succ' s1 (k + 1), Finset.sum_range_succ' s3 k]
        have hs0 : s1 0 = s3 0 := by simp [s1, s3]
        rw [hs0, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_range_succ (fun j ↦ s1 (j + 1) + q ^ k * s2 j) k]
        have hlast : s1 (k + 1) + q ^ k * s2 k = 0 := by
          dsimp [s1, s2]
          have hksub : k - k = 0 := Nat.sub_self k
          rw [Nat.sub_self, hksub, QAnalogue.qBinom_self, QAnalogue.qBinom_self,
            choose_two_succ_eq, pow_succ, pow_add q k (k.choose 2)]
          ring
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        dsimp [s1, s2, s3]
        have hlt : r < k := Finset.mem_range.mp hr
        have hpow : q ^ k = q ^ (k - r) * q ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hlt.le]
        rw [Nat.succ_sub_succ_eq_sub, QAnalogue.qBinom_succ_succ', choose_two_succ_eq, pow_succ,
          pow_add q r (r.choose 2), hpow]
        ring
      have hrhs :
          ∑ j ∈ Finset.range (k + 2),
              (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (k + 1) j *
                (QAnalogue.qInt q (k + 1 - j)) ^ (n + 1) =
            QAnalogue.qInt q (k + 1) *
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
                  (QAnalogue.qInt q (k + 1 - j)) ^ n := by
        rw [Finset.sum_range_succ _ (k + 1), Nat.sub_self, QAnalogue.qInt_zero, zero_pow
          (Nat.succ_ne_zero n), mul_zero, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have habs := QAnalogue.qBinom_mul_qInt_sub q k j
        calc
          (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q (k + 1) j *
              QAnalogue.qInt q (k + 1 - j) ^ (n + 1)
            = (-1 : ℝ) ^ j * q ^ (j.choose 2) *
                (QAnalogue.qBinom q (k + 1) j * QAnalogue.qInt q (k + 1 - j)) *
                QAnalogue.qInt q (k + 1 - j) ^ n := by rw [pow_succ']; ring
          _ = QAnalogue.qInt q (k + 1) *
                ((-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
                  QAnalogue.qInt q (k + 1 - j) ^ n) := by rw [habs]; ring
      rw [hrhs, ← hstep, ← ih (k + 1), ← ih k, QAnalogue.tildeQStirlingSecond_succ_succ,
        QAnalogue.qFactorial_succ, choose_two_succ_eq, pow_add q k (k.choose 2)]
      ring

/-- Explicit alternating Gaussian $q$-binomial formula for `QAnalogue.tildeQStirlingSecond` when
$q > 0$:
$\tilde{S}_q(n, k) = \frac{q^{-\binom{k}{2}}}{[k]_q!} \sum_{j=0}^k (-1)^j q^{\binom{j}{2}}
\binom{k}{j}_q [k - j]_q^n$. -/
theorem tildeQStirlingSecond_eq_sum {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    QAnalogue.tildeQStirlingSecond q n k =
      (q ^ (-(k.choose 2 : ℤ)) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
            (QAnalogue.qInt q (k - j)) ^ n := by
  have hqk : q ^ (k.choose 2) ≠ 0 := pow_ne_zero _ hq.ne'
  have hfk : QAnalogue.qFactorial q k ≠ 0 := (qFactorial_pos hq k).ne'
  rw [← pow_mul_qFactorial_mul_tildeQStirlingSecond q n k, zpow_neg, zpow_natCast]
  field_simp

/-- Reverse-indexed alternating Gaussian $q$-binomial formula for `QAnalogue.tildeQStirlingSecond`
when $q > 0$:
$\tilde{S}_q(n, k) = \frac{q^{-\binom{k}{2}}}{[k]_q!} \sum_{j=0}^k (-1)^{k - j} \binom{k}{j}_q
q^{\binom{k - j}{2}} [j]_q^n$. -/
theorem tildeQStirlingSecond_eq_sum_reflect {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    QAnalogue.tildeQStirlingSecond q n k =
      (q ^ (-(k.choose 2 : ℤ)) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * QAnalogue.qBinom q k j *
            q ^ ((k - j).choose 2) * (QAnalogue.qInt q j) ^ n := by
  rw [tildeQStirlingSecond_eq_sum hq n k]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hjk, QAnalogue.qBinom_sub_self q hjk]
  ring

/-- Evaluation of the iterated $q$-difference operator $\Delta_q^k$ on $x \mapsto [x]_q^n$ at
$x = 0$ for $q > 0$. -/
theorem qDiffIter_qBracket_pow_zero {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qDiffIter q k (fun x : ℝ ↦ (Real.qBracket q x) ^ n) 0 =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * q ^ (j.choose 2) * QAnalogue.qBinom q k j *
          (QAnalogue.qInt q (k - j)) ^ n := by
  rw [qDiffIter_zero_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbr : Real.qBracket q ((k - j : ℕ) : ℝ) = QAnalogue.qInt q (k - j) := by
    simpa using Real.qBracket_intCast hq ((k - j : ℕ) : ℤ)
  rw [hbr]
  ring

/-- Umbral $q$-difference representation of `QAnalogue.tildeQStirlingSecond` for $q > 0$:
$\tilde{S}_q(n, k) = \frac{q^{-\binom{k}{2}}}{[k]_q!} \Delta_q^k ([x]_q^n)\big|_{x=0}$. -/
theorem tildeQStirlingSecond_eq_qDiffIter {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    QAnalogue.tildeQStirlingSecond q n k =
      (q ^ (-(k.choose 2 : ℤ)) / QAnalogue.qFactorial q k) *
        qDiffIter q k (fun x : ℝ ↦ (Real.qBracket q x) ^ n) 0 := by
  rw [tildeQStirlingSecond_eq_sum hq n k, qDiffIter_qBracket_pow_zero hq n k]

/-- Exponential generating series of `QAnalogue.tildeQStirlingSecond` for $q > 0$:
$\sum_{n=0}^{\infty} \tilde{S}_q(n, k) \frac{t^n}{n!} = \frac{q^{-\binom{k}{2}}}{[k]_q!}
\sum_{j=0}^k (-1)^{k - j} \binom{k}{j}_q q^{\binom{k - j}{2}} e^{[j]_q t}$. -/
theorem hasSum_tildeQStirlingSecond_div_factorial {q : ℝ} (hq : 0 < q) (k : ℕ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦ QAnalogue.tildeQStirlingSecond q n k * (t ^ n / (n.factorial : ℝ)))
      ((q ^ (-(k.choose 2 : ℤ)) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * QAnalogue.qBinom q k j *
            q ^ ((k - j).choose 2) * Real.exp (QAnalogue.qInt q j * t)) := by
  have hexp : ∀ j : ℕ,
      HasSum
        (fun n : ℕ ↦
          ((-1 : ℝ) ^ (k - j) * QAnalogue.qBinom q k j *
            q ^ ((k - j).choose 2) * (QAnalogue.qInt q j) ^ n) * (t ^ n / (n.factorial : ℝ)))
        ((-1 : ℝ) ^ (k - j) * QAnalogue.qBinom q k j *
          q ^ ((k - j).choose 2) * Real.exp (QAnalogue.qInt q j * t)) := fun j ↦ by
    have h0 : HasSum (fun n : ℕ ↦ (QAnalogue.qInt q j * t) ^ n / (n.factorial : ℝ))
        (Real.exp (QAnalogue.qInt q j * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (QAnalogue.qInt q j * t)
    refine (h0.mul_left ((-1 : ℝ) ^ (k - j) * QAnalogue.qBinom q k j *
      q ^ ((k - j).choose 2))).congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  have hsum := (hasSum_sum (s := Finset.range (k + 1)) fun j _ ↦ hexp j).mul_left
    (q ^ (-(k.choose 2 : ℤ)) / QAnalogue.qFactorial q k)
  refine hsum.congr_fun fun n ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← tildeQStirlingSecond_eq_sum_reflect hq n k]

/-- Real $q$-bracket power expansion in terms of `realQBinom` and `QAnalogue.tildeQStirlingSecond`
for $q > 0$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$:
$[x]_q^n = \sum_{k=0}^n q^{\binom{k}{2}} \binom{x}{k}_q [k]_q! \tilde{S}_q(n, k)$. -/
theorem qBracket_pow_eq_sum_tildeQStirlingSecond {q : ℝ} (hq : 0 < q) (x : ℝ) (n : ℕ) :
    (Real.qBracket q x) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        q ^ (k.choose 2) * realQBinom q x k * QAnalogue.qFactorial q k *
          QAnalogue.tildeQStirlingSecond q n k := by
  rw [QAnalogue.pow_eq_sum_tildeQStirlingSecond q (Real.qBracket q x) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_qBracket_sub_qInt_eq hq x k, mul_assoc (q ^ (k.choose 2)),
    ← realQBinom_mul_qFactorial hq x k]
  ring

private lemma sum_Icc_choose_div_mul_modQBernstein {l n : ℕ} (hln : l ≤ n) (q x : ℝ) :
    (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) =
      (Real.qBracket q x) ^ l * (Real.qBracket q x + Real.qBracket q (1 - x)) ^ (n - l) := by
  have hchoose_pos : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
  have hbij :
      (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) =
        ∑ s ∈ Finset.range (n - l + 1),
          (((s + l).choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein (s + l) n q x := by
    refine Finset.sum_nbij (fun k ↦ k - l) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have := (Finset.mem_Icc.mp hk₁).1
      have := (Finset.mem_Icc.mp hk₂).1
      dsimp only at heq
      omega
    · intro s hs
      have := Finset.mem_range.mp hs
      exact ⟨s + l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel s l⟩
    · intro k hk
      have hlk := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel hlk]
  rw [hbij, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsl : s + l ≤ n := by have := Finset.mem_range.mp hs; omega
  have hcmul : n.choose (s + l) * (s + l).choose l = n.choose l * (n - l).choose s := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := n) (Nat.le_add_left l s)
  have hcmulR : (n.choose (s + l) : ℝ) * ((s + l).choose l : ℝ) =
      (n.choose l : ℝ) * ((n - l).choose s : ℝ) := by exact_mod_cast hcmul
  rw [modQBernstein_eq_prod, show n - (s + l) = n - l - s by omega, pow_add (Real.qBracket q x) s l]
  refine (div_mul_eq_mul_div _ _ _).trans ?_
  refine (div_eq_iff hchoose_pos).mpr ?_
  calc
    ((s + l).choose l : ℝ) * ((n.choose (s + l) : ℝ) *
        (Real.qBracket q x ^ s * Real.qBracket q x ^ l) * Real.qBracket q (1 - x) ^ (n - l - s))
      = ((n.choose (s + l) : ℝ) * ((s + l).choose l : ℝ)) *
          (Real.qBracket q x ^ l * Real.qBracket q x ^ s *
            Real.qBracket q (1 - x) ^ (n - l - s)) := by ring
    _ = Real.qBracket q x ^ l * (Real.qBracket q x ^ s * Real.qBracket q (1 - x) ^ (n - l - s) *
          ((n - l).choose s : ℝ)) * (n.choose l : ℝ) := by rw [hcmulR]; ring

/-- Normalized factorial-moment expansion of `modQBernstein2D` in terms of `realQBinom` and
`QAnalogue.tildeQStirlingSecond` for $q > 0$, $l \le n$, $l \le m$, and nonvanishing normalizing
factors $[x]_q + [1 - x]_q \neq 0$ and $[y]_q + [1 - y]_q \neq 0$. -/
theorem modQBernstein2D_moment_eq_sum_tildeQStirlingSecond {l n m : ℕ} (hln : l ≤ n) (hlm : l ≤ m)
    {q x y : ℝ} (hq : 0 < q)
    (hx : Real.qBracket q x + Real.qBracket q (1 - x) ≠ 0)
    (hy : Real.qBracket q y + Real.qBracket q (1 - y) ≠ 0) :
    (1 / ((Real.qBracket q x + Real.qBracket q (1 - x)) ^ (n - l) *
          (Real.qBracket q y + Real.qBracket q (1 - y)) ^ (m - l))) *
      (∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
        (((k.choose l : ℝ) * (j.choose l : ℝ)) /
          ((n.choose l : ℝ) * (m.choose l : ℝ))) *
          modQBernstein2D k j n m q x y) =
      ∑ k ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (l + 1),
        q ^ (k.choose 2 + j.choose 2) *
          realQBinom q x k * realQBinom q y j *
          QAnalogue.qFactorial q k * QAnalogue.qFactorial q j *
          QAnalogue.tildeQStirlingSecond q l k * QAnalogue.tildeQStirlingSecond q l j := by
  have hdsum :
      (∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
        (((k.choose l : ℝ) * (j.choose l : ℝ)) /
          ((n.choose l : ℝ) * (m.choose l : ℝ))) *
          modQBernstein2D k j n m q x y) =
        (∑ k ∈ Finset.Icc l n, ((k.choose l : ℝ) / (n.choose l : ℝ)) * modQBernstein k n q x) *
          ∑ j ∈ Finset.Icc l m, ((j.choose l : ℝ) / (m.choose l : ℝ)) * modQBernstein j m q y := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [modQBernstein2D_eq_mul, ← div_mul_div_comm]
    ring
  have hxpow : (Real.qBracket q x + Real.qBracket q (1 - x)) ^ (n - l) ≠ 0 := pow_ne_zero _ hx
  have hypow : (Real.qBracket q y + Real.qBracket q (1 - y)) ^ (m - l) ≠ 0 := pow_ne_zero _ hy
  have hlhs :
      (1 / ((Real.qBracket q x + Real.qBracket q (1 - x)) ^ (n - l) *
            (Real.qBracket q y + Real.qBracket q (1 - y)) ^ (m - l))) *
        (∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
          (((k.choose l : ℝ) * (j.choose l : ℝ)) /
            ((n.choose l : ℝ) * (m.choose l : ℝ))) *
            modQBernstein2D k j n m q x y) =
        (Real.qBracket q x) ^ l * (Real.qBracket q y) ^ l := by
    rw [hdsum, sum_Icc_choose_div_mul_modQBernstein hln q x,
      sum_Icc_choose_div_mul_modQBernstein hlm q y]
    field_simp [hxpow, hypow]
  rw [hlhs, qBracket_pow_eq_sum_tildeQStirlingSecond hq x l,
    qBracket_pow_eq_sum_tildeQStirlingSecond hq y l, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Normalized factorial-moment expansion of `modQBernstein2D` on the standing domain
$0 < q < 1$, $(x, y) \in [0, 1]^2$, $l \le n$, and $l \le m$. -/
theorem modQBernstein2D_moment_eq_sum_tildeQStirlingSecond_unitInterval {l n m : ℕ}
    (hln : l ≤ n) (hlm : l ≤ m) {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) :
    (1 / ((Real.qBracket q x + Real.qBracket q (1 - x)) ^ (n - l) *
          (Real.qBracket q y + Real.qBracket q (1 - y)) ^ (m - l))) *
      (∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l m,
        (((k.choose l : ℝ) * (j.choose l : ℝ)) /
          ((n.choose l : ℝ) * (m.choose l : ℝ))) *
          modQBernstein2D k j n m q x y) =
      ∑ k ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (l + 1),
        q ^ (k.choose 2 + j.choose 2) *
          realQBinom q x k * realQBinom q y j *
          QAnalogue.qFactorial q k * QAnalogue.qFactorial q j *
          QAnalogue.tildeQStirlingSecond q l k * QAnalogue.tildeQStirlingSecond q l j :=
  modQBernstein2D_moment_eq_sum_tildeQStirlingSecond hln hlm hq0
    (by linarith [one_le_qBracket_add_qBracket_one_sub hq0 hq1 hx])
    (by linarith [one_le_qBracket_add_qBracket_one_sub hq0 hq1 hy])

/-- Counterexample witness on the standing domain ($q = 1 / 2 \in (0, 1)$, $x = y = 1 / 2 \in
[0, 1]$, $l = n = m = 1$) refuting the replacement of `realQBinom q x k * realQBinom q y j` by
classical binomial coefficients `Ring.choose x k * Ring.choose y j`. -/
theorem modQBernstein2D_moment_ne_classical_choose_witness :
    (1 / ((Real.qBracket (1 / 2) (1 / 2) + Real.qBracket (1 / 2) (1 - 1 / 2)) ^ (1 - 1) *
          (Real.qBracket (1 / 2) (1 / 2) + Real.qBracket (1 / 2) (1 - 1 / 2)) ^ (1 - 1))) *
      (∑ k ∈ Finset.Icc 1 1, ∑ j ∈ Finset.Icc 1 1,
        (((k.choose 1 : ℝ) * (j.choose 1 : ℝ)) /
          ((Nat.choose 1 1 : ℝ) * (Nat.choose 1 1 : ℝ))) *
          modQBernstein2D k j 1 1 (1 / 2) (1 / 2) (1 / 2)) ≠
      ∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        (1 / 2 : ℝ) ^ (k.choose 2 + j.choose 2) *
          Ring.choose (1 / 2 : ℝ) k * Ring.choose (1 / 2 : ℝ) j *
          QAnalogue.qFactorial (1 / 2 : ℝ) k * QAnalogue.qFactorial (1 / 2 : ℝ) j *
          QAnalogue.tildeQStirlingSecond (1 / 2 : ℝ) 1 k *
          QAnalogue.tildeQStirlingSecond (1 / 2 : ℝ) 1 j := by
  intro heq
  have hlhs :
      (1 / ((Real.qBracket (1 / 2) (1 / 2) + Real.qBracket (1 / 2) (1 - 1 / 2)) ^ (1 - 1) *
            (Real.qBracket (1 / 2) (1 / 2) + Real.qBracket (1 / 2) (1 - 1 / 2)) ^ (1 - 1))) *
        (∑ k ∈ Finset.Icc 1 1, ∑ j ∈ Finset.Icc 1 1,
          (((k.choose 1 : ℝ) * (j.choose 1 : ℝ)) /
            ((Nat.choose 1 1 : ℝ) * (Nat.choose 1 1 : ℝ))) *
            modQBernstein2D k j 1 1 (1 / 2) (1 / 2) (1 / 2)) =
        (Real.qBracket (1 / 2) (1 / 2)) ^ 2 := by
    simp only [Nat.sub_self, pow_zero, mul_one, div_one, one_mul, Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, modQBernstein2D_eq_prod, pow_one]
    ring
  have hrhs :
      (∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        (1 / 2 : ℝ) ^ (k.choose 2 + j.choose 2) *
          Ring.choose (1 / 2 : ℝ) k * Ring.choose (1 / 2 : ℝ) j *
          QAnalogue.qFactorial (1 / 2 : ℝ) k * QAnalogue.qFactorial (1 / 2 : ℝ) j *
          QAnalogue.tildeQStirlingSecond (1 / 2 : ℝ) 1 k *
          QAnalogue.tildeQStirlingSecond (1 / 2 : ℝ) 1 j) = 1 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      QAnalogue.tildeQStirlingSecond_succ_zero, QAnalogue.tildeQStirlingSecond_self,
      QAnalogue.qFactorial_one_right, Ring.choose_one_right, Nat.choose_zero_succ]
    norm_num
  rw [hlhs, hrhs] at heq
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hbr : Real.qBracket (1 / 2) (1 / 2) = 2 - 2 * r := by
    rw [qBracket_eq_one_sub_pow_div (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    dsimp [r]
    ring
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hbr] at heq
  nlinarith [hr2]

end QDifferenceAndQStirling

end Papers.arxiv_1205_4192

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

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genocchi Numbers, Genocchi Polynomials, and Section 1 Generating Identities

This module formalizes the foundational Genocchi, Bernoulli, and Euler polynomial identities from
Section 1 (together with the Appell addition and duplication identities used in Section 2) of
Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
Polynomials involving Bernoulli and Euler polynomials* (`arXiv:1209.0628v2`):

* exact algebraic bridge $G_{n+1}(X) = (n + 1) E_n(X)$ and $G_{n+1} / (n + 1) = E_n(0)$ connecting
  the canonical `Polynomial.genocchi` and `Polynomial.euler` polynomials, together with convergent
  complex exponential generating functions on $\|t\| < \pi$ and explicit low-index Genocchi numbers;
* formal derivative $G_n'(X) = n G_{n-1}(X)$, degree $\deg G_{n+1}(X) = n$, definite integral
  $\int_b^a G_n(x)\,\mathrm{d}x = (G_{n+1}(a) - G_{n+1}(b)) / (n + 1)$, unit-interval integral
  $\int_0^1 G_n(x)\,\mathrm{d}x = -2 G_{n+1} / (n + 1)$ ($n \ge 1$), difference identity
  $2 X^n = (G_{n+1}(X + 1) + G_{n+1}(X)) / (n + 1)$, and Appell addition and duplication formulas;
* boundary recurrence relations $B_n(1) - B_n(0) = \delta_{1,n}$ and
  $E_n(1) + E_n(0) = 2\delta_{0,n}$.

## Main declarations

- `genocchi_add_one_eq_mul_euler`, `genocchiNumber_add_one_eq_mul_eval_euler_zero`,
  `genocchiNumber_div_succ_eq_eval_euler_zero`: polynomial and numerical Euler–Genocchi bridge
- `hasSum_aeval_genocchi_complex`, `hasSum_genocchiNumber_complex`: convergent complex EGFs
- `derivative_genocchi_add_one`, `derivative_genocchi`, `iteratedDerivative_genocchi`,
  `natDegree_genocchi_add_one`, `degree_genocchi_add_one`: Appell derivative and degree formulas
- `integral_aeval_genocchi`, `uniformUmbralEval_genocchi`, `integral_aeval_genocchi_unit`:
  definite and unit-interval integral formulas
- `two_mul_X_pow_eq_genocchi_add`, `aeval_genocchi_add`, `genocchi_comp_X_add_C`,
  `genocchi_comp_two_mul_X`: difference, Appell addition, and duplication identities
- `bernoulli_eval_one_sub_zero`, `euler_eval_one_add_zero`: Bernoulli and Euler boundary recurrences

## Source correspondence

- `main.tex` (`arXiv:1209.0628v2`):
  - Eqs. (1), (2), (17): `hasSum_genocchiNumber_complex`, `hasSum_aeval_genocchi_complex`
  - Eq. (3): `derivative_genocchi`, `derivative_genocchi_add_one`,
    `natDegree_genocchi_add_one`, `degree_genocchi_add_one`
  - Eq. (4): `integral_aeval_genocchi`
  - Eq. (5): `Polynomial.eval_genocchi` (imported), `genocchiNumber_seven`,
    `genocchiNumber_eight`, `genocchiNumber_two_mul_add_one_eq_zero`
  - Eq. (6): `uniformUmbralEval_genocchi`, `integral_aeval_genocchi_unit`
  - Eqs. (7)–(8): `two_mul_X_pow_eq_genocchi_add`
  - Eq. (15): `bernoulli_eval_one_sub_zero`, `euler_eval_one_add_zero`
  - Eq. (18): `genocchiNumber_div_succ_eq_eval_euler_zero`
  - Eqs. (32)–(33): `aeval_genocchi_add`, `genocchi_comp_X_add_C`, `genocchi_comp_two_mul_X`

For Equation (6) and $G_{2n+1} = 0$, the paper's standing convention $n \ge 1$ for
$\mathbb{N} = \{1, 2, \dots\}$ is stated explicitly.
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section GenocchiEulerBridge

/-- The fundamental polynomial bridge between Genocchi and Euler polynomials in $\mathbb{Q}[X]$:
for every $n \in \mathbb{N}$, $G_{n+1}(X) = (n + 1) E_n(X)$. -/
theorem genocchi_add_one_eq_mul_euler (n : ℕ) :
    Polynomial.genocchi (n + 1) = C ((n + 1 : ℕ) : ℚ) * Polynomial.euler n := by
  apply Polynomial.funext
  intro x
  have hu : IsUnit (PowerSeries.exp ℚ + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hser : PowerSeries.genocchiPoly x = PowerSeries.X * PowerSeries.eulerPoly x := by
    apply hu.mul_right_injective
    have h1 := PowerSeries.exp_add_one_mul_genocchiPoly x
    have h2 := PowerSeries.exp_add_one_mul_eulerPoly x
    calc
      (PowerSeries.exp ℚ + 1) * PowerSeries.genocchiPoly x
          = (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp ℚ) := h1
      _ = PowerSeries.X * ((2 : PowerSeries ℚ) * PowerSeries.rescale x (PowerSeries.exp ℚ)) := by
            rw [nsmul_eq_mul]; ring
      _ = PowerSeries.X * ((PowerSeries.exp ℚ + 1) * PowerSeries.eulerPoly x) := by rw [← h2]
      _ = (PowerSeries.exp ℚ + 1) * (PowerSeries.X * PowerSeries.eulerPoly x) := by ring
  have hc := congr_arg (PowerSeries.coeff (n + 1)) hser
  rw [PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerPoly,
    smul_eq_mul, smul_eq_mul] at hc
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) :=
    mod_cast Nat.factorial_succ n
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hc' := congr_arg (((n + 1).factorial : ℚ) * ·) hc
  simp only [eval_mul, eval_C]
  calc
    (Polynomial.genocchi (n + 1)).eval x
        = ((n + 1).factorial : ℚ) *
            (((n + 1).factorial : ℚ)⁻¹ * (Polynomial.genocchi (n + 1)).eval x) := by
          rw [mul_inv_cancel_left₀ hn1_ne]
    _ = ((n + 1).factorial : ℚ) *
          ((n.factorial : ℚ)⁻¹ * (Polynomial.euler n).eval x) := hc'
    _ = ((n + 1 : ℕ) : ℚ) * (Polynomial.euler n).eval x := by
          rw [hfac, mul_assoc, mul_inv_cancel_left₀ hn_ne]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, $G_{n+1}(x) = (n + 1) E_n(x)$. -/
theorem aeval_genocchi_add_one_eq_mul_euler {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval x (Polynomial.genocchi (n + 1)) =
      ((n + 1 : ℕ) : R) * aeval x (Polynomial.euler n) := by
  have h := congr_arg (aeval x) (genocchi_add_one_eq_mul_euler n)
  simpa [map_mul, aeval_C] using h

/-- Relation between Genocchi numbers and Euler polynomials evaluated at $0$:
$G_{n+1} = (n + 1) E_n(0)$ for all $n \in \mathbb{N}$. -/
theorem genocchiNumber_add_one_eq_mul_eval_euler_zero (n : ℕ) :
    genocchiNumber (n + 1) = ((n + 1 : ℕ) : ℚ) * (Polynomial.euler n).eval 0 := by
  have h := congr_arg (Polynomial.eval 0) (genocchi_add_one_eq_mul_euler n)
  simpa [Polynomial.eval_genocchi_zero] using h

/-- Division form of the Genocchi–Euler number relation:
$\frac{G_{n+1}}{n + 1} = E_n(0)$ for all $n \in \mathbb{N}$. -/
theorem genocchiNumber_div_succ_eq_eval_euler_zero (n : ℕ) :
    genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ) = (Polynomial.euler n).eval 0 := by
  rw [genocchiNumber_add_one_eq_mul_eval_euler_zero,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

/-- Every odd-indexed Genocchi number $G_{2n+1}$ with $n \ge 1$ vanishes. -/
theorem genocchiNumber_two_mul_add_one_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    genocchiNumber (2 * n + 1) = 0 :=
  genocchiNumber_eq_zero_of_odd ⟨n, rfl⟩ (by omega)

/-- The seventh Genocchi number vanishes: $G_7 = 0$. -/
theorem genocchiNumber_seven : genocchiNumber 7 = 0 :=
  genocchiNumber_two_mul_add_one_eq_zero (n := 3) (by decide)

/-- The eighth Genocchi number equals $17$: $G_8 = 17$. -/
theorem genocchiNumber_eight : genocchiNumber 8 = 17 := by
  have hrec := sum_choose_genocchiNumber_add_genocchiNumber 8
  have h2 : (Nat.choose 8 2 : ℚ) = 28 := by decide
  have h4 : (Nat.choose 8 4 : ℚ) = 70 := by decide
  have h6 : (Nat.choose 8 6 : ℚ) = 28 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, genocchiNumber_zero, genocchiNumber_one,
    genocchiNumber_two, genocchiNumber_three, genocchiNumber_four, genocchiNumber_five,
    genocchiNumber_six, genocchiNumber_seven, h2, h4, h6] at hrec
  norm_num at hrec
  linarith

/-- Convergent complex exponential generating function of the Genocchi polynomials on
$\|t\| < \pi$: $\sum_{n=0}^\infty G_n(x) \frac{t^n}{n!} = \frac{2 t}{e^t + 1} e^{x t}$. -/
theorem hasSum_aeval_genocchi_complex (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ aeval x (Polynomial.genocchi n) * t ^ n / (n.factorial : ℂ))
      (2 * t / (Complex.exp t + 1) * Complex.exp (x * t)) := by
  have hE := (hasSum_aeval_euler_mul_pow_div_factorial x ht).mul_left t
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Polynomial.genocchi_zero, map_zero, zero_mul, zero_div, sub_zero]
  have hrhs : t * eulerGenKernel x t = 2 * t / (Complex.exp t + 1) * Complex.exp (x * t) := by
    rw [eulerGenKernel_def]
    ring
  rw [← hrhs]
  refine hE.congr_fun fun n ↦ ?_
  rw [aeval_genocchi_add_one_eq_mul_euler, Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

/-- Convergent complex exponential generating function of the Genocchi numbers on $\|t\| < \pi$:
$\sum_{n=0}^\infty G_n \frac{t^n}{n!} = \frac{2 t}{e^t + 1}$. -/
theorem hasSum_genocchiNumber_complex {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ (genocchiNumber n : ℂ) * t ^ n / (n.factorial : ℂ))
      (2 * t / (Complex.exp t + 1)) := by
  simpa only [Polynomial.aeval_genocchi_zero, zero_mul, Complex.exp_zero, mul_one,
    eq_ratCast] using hasSum_aeval_genocchi_complex (0 : ℂ) ht

end GenocchiEulerBridge

section GenocchiDerivativesIntegralsAndAddition

/-- Appell formal derivative identity for Genocchi polynomials:
$G_{n+1}'(X) = (n + 1) G_n(X)$ for all $n \in \mathbb{N}$. -/
theorem derivative_genocchi_add_one (n : ℕ) :
    (Polynomial.genocchi (n + 1)).derivative =
      C ((n + 1 : ℕ) : ℚ) * Polynomial.genocchi n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genocchi_add_one_eq_mul_euler (m + 1), genocchi_add_one_eq_mul_euler m,
      derivative_C_mul, Polynomial.derivative_euler_add_one]
    have hcast : ((m : ℚ[X]) + 1) = C ((m + 1 : ℕ) : ℚ) := by simp
    rw [hcast]

/-- Formal derivative identity for Genocchi polynomials in $\mathbb{Q}[X]$:
$G_n'(X) = n G_{n-1}(X)$ for all $n \in \mathbb{N}$. -/
theorem derivative_genocchi (n : ℕ) :
    (Polynomial.genocchi n).derivative = C (n : ℚ) * Polynomial.genocchi (n - 1) := by
  cases n with
  | zero => simp
  | succ m => exact derivative_genocchi_add_one m

/-- Iterated formal derivative of Genocchi polynomials: for all $k \le n$,
$G_n^{(k)}(X) = \frac{n!}{(n - k)!} G_{n - k}(X)$. -/
theorem iteratedDerivative_genocchi {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (Polynomial.genocchi n) =
      C ((n.factorial : ℚ) / ((n - k).factorial : ℚ)) * Polynomial.genocchi (n - k) := by
  induction k with
  | zero =>
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hn]
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkle, derivative_C_mul]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, derivative_genocchi_add_one, ← mul_assoc, ← C_mul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((n - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - (k + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

/-- Iterated formal derivative of Genocchi polynomials vanishes when $k \ge n$. -/
theorem iteratedDerivative_genocchi_eq_zero {n k : ℕ} (hk : n ≤ k) :
    Polynomial.derivative^[k] (Polynomial.genocchi n) = 0 := by
  have hk' : k = (k - n) + n := by omega
  rw [hk', Function.iterate_add_apply, iteratedDerivative_genocchi (le_refl n), Nat.sub_self,
    Polynomial.genocchi_zero, mul_zero]
  clear hk hk'
  induction (k - n) with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_zero]

/-- Coefficient formula for `Polynomial.genocchi n`: the $i$-th coefficient of $G_n(X)$ is
$\binom{n}{n - i} G_{n - i}$ for $i \le n$, and $0$ for $i > n$. -/
theorem coeff_genocchi (n i : ℕ) :
    (Polynomial.genocchi n).coeff i =
      if i ≤ n then (n.choose (n - i) : ℚ) * genocchiNumber (n - i) else 0 := by
  rw [Polynomial.genocchi_def, finsetSum_coeff]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - i)]
    · simp [Nat.sub_sub_self h]
    · intro k hk hne
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have : n - k ≠ i := by omega
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_range_succ_iff.mpr (Nat.sub_le n i)) hmem
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have : n - k ≠ i := by omega
    simp [this]

/-- The natural degree of the $(n + 1)$-th Genocchi polynomial is $n$: $\deg G_{n+1}(X) = n$. -/
theorem natDegree_genocchi_add_one (n : ℕ) : (Polynomial.genocchi (n + 1)).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_genocchi]
    split_ifs with h
    · have hmn : m = n + 1 := by omega
      subst hmn
      simp
    · rfl
  · rw [coeff_genocchi, ite_eq_left (Nat.le_succ n), Nat.add_sub_cancel_left,
      Nat.choose_one_right, genocchiNumber_one, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

/-- The `WithBot ℕ` degree of the $(n + 1)$-th Genocchi polynomial is $n$. -/
theorem degree_genocchi_add_one (n : ℕ) : (Polynomial.genocchi (n + 1)).degree = n := by
  have hne : Polynomial.genocchi (n + 1) ≠ 0 := by
    intro h
    have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff n) h
    rw [coeff_genocchi, ite_eq_left (Nat.le_succ n), Nat.add_sub_cancel_left,
      Nat.choose_one_right, genocchiNumber_one, mul_one, coeff_zero] at hc
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) hc
  rw [Polynomial.degree_eq_natDegree hne, natDegree_genocchi_add_one]

/-- The leading coefficient of $G_{n+1}(X)$ is $n + 1$. -/
theorem leadingCoeff_genocchi_add_one (n : ℕ) :
    (Polynomial.genocchi (n + 1)).leadingCoeff = ((n + 1 : ℕ) : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_genocchi_add_one, coeff_genocchi,
    ite_eq_left (Nat.le_succ n), Nat.add_sub_cancel_left, Nat.choose_one_right,
    genocchiNumber_one, mul_one]

/-- The $n$-th Euler polynomial has natural degree $n$. -/
theorem natDegree_euler (n : ℕ) : (Polynomial.euler n).natDegree = n := by
  have h := congr_arg Polynomial.natDegree (genocchi_add_one_eq_mul_euler n)
  rw [natDegree_genocchi_add_one, natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at h
  exact h.symm

/-- The $n$-th Euler polynomial is monic. -/
theorem monic_euler (n : ℕ) : (Polynomial.euler n).Monic := by
  have h := congr_arg Polynomial.leadingCoeff (genocchi_add_one_eq_mul_euler n)
  rw [leadingCoeff_genocchi_add_one, leadingCoeff_mul, leadingCoeff_C] at h
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact mul_left_cancel₀ hn (by rw [mul_one, ← h])

/-- Definite integral of a Genocchi polynomial on $[b, a]$:
$\int_b^a G_n(x)\,\mathrm{d}x = \frac{G_{n+1}(a) - G_{n+1}(b)}{n + 1}$. -/
theorem integral_aeval_genocchi (n : ℕ) (a b : ℝ) :
    (∫ x in b..a, aeval x (Polynomial.genocchi n)) =
      (aeval a (Polynomial.genocchi (n + 1)) - aeval b (Polynomial.genocchi (n + 1))) /
        ((n + 1 : ℕ) : ℝ) := by
  let P : ℝ[X] := (Polynomial.genocchi (n + 1)).map (algebraMap ℚ ℝ)
  let Q : ℝ[X] := (Polynomial.genocchi n).map (algebraMap ℚ ℝ)
  have hderiv : ∀ x ∈ Set.uIcc b a,
      HasDerivAt (fun t : ℝ ↦ P.eval t / ((n + 1 : ℕ) : ℝ)) (Q.eval x) x := by
    intro x _
    have hP := P.hasDerivAt x
    have hPd : P.derivative = C ((n + 1 : ℕ) : ℝ) * Q := by
      dsimp only [P, Q]
      rw [Polynomial.derivative_map, derivative_genocchi_add_one, Polynomial.map_mul,
        Polynomial.map_C, eq_ratCast, Rat.cast_natCast]
    rw [hPd, eval_mul, eval_C] at hP
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (hP.div_const ((n + 1 : ℕ) : ℝ)).congr_deriv (mul_div_cancel_left₀ _ hn)
  have hcont : IntervalIntegrable (fun x : ℝ ↦ Q.eval x) MeasureTheory.volume b a :=
    Q.continuous.intervalIntegrable b a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  have hQ : ∀ x : ℝ, Q.eval x = aeval x (Polynomial.genocchi n) := fun x ↦ by
    dsimp only [Q]; rw [Polynomial.eval_map_algebraMap]
  have hP : ∀ x : ℝ, P.eval x = aeval x (Polynomial.genocchi (n + 1)) := fun x ↦ by
    dsimp only [P]; rw [Polynomial.eval_map_algebraMap]
  simpa only [hQ, hP, sub_div] using hftc

/-- Compatibility of `Polynomial.uniformUmbralEval` with coefficient extension from $\mathbb{Q}$ to
$\mathbb{R}$: $\mathcal{L}_U(p_{\mathbb{R}}) = \mathcal{L}_U(p)$. -/
private lemma uniformUmbralEval_map_real (p : ℚ[X]) :
    Polynomial.uniformUmbralEval (p.map (algebraMap ℚ ℝ)) =
      ((Polynomial.uniformUmbralEval p : ℚ) : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq, Rat.cast_add]
  | monomial k c =>
    simp only [Polynomial.map_monomial, Polynomial.uniformUmbralEval_monomial, eq_ratCast,
      Algebra.algebraMap_self, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_add, Rat.cast_natCast]

/-- Real interval integral of a rational polynomial on $[0, 1]$ equals the cast of its uniform
umbral evaluation: $\int_0^1 p(x)\,\mathrm{d}x = (\mathcal{L}_U(p) : \mathbb{R})$. -/
theorem integral_aeval_eq_uniformUmbralEval (p : ℚ[X]) :
    (∫ u in (0 : ℝ)..1, aeval u p) = ((Polynomial.uniformUmbralEval p : ℚ) : ℝ) := by
  rw [← uniformUmbralEval_map_real, Polynomial.uniformUmbralEval_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun u _ ↦ (Polynomial.eval_map_algebraMap p u).symm

/-- Unit-interval integral of $G_n(x)$ on $[0, 1]$ for $n \ge 1$:
$\int_0^1 G_n(x)\,\mathrm{d}x = -2 \frac{G_{n+1}}{n + 1}$. -/
theorem integral_aeval_genocchi_unit {n : ℕ} (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..1, aeval x (Polynomial.genocchi n)) =
      -2 * (genocchiNumber (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [integral_aeval_genocchi]
  have h1 := Polynomial.eval_genocchi_one_add_genocchiNumber (n + 1)
  have hne : n + 1 ≠ 1 := by omega
  rw [ite_eq_right hne] at h1
  have he1 : (Polynomial.genocchi (n + 1)).eval 1 = -genocchiNumber (n + 1) := by linarith
  have ha1 : aeval (1 : ℝ) (Polynomial.genocchi (n + 1)) = -(genocchiNumber (n + 1) : ℝ) := by
    rw [← map_one (algebraMap ℚ ℝ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, he1,
      eq_ratCast, Rat.cast_neg]
  rw [ha1, Polynomial.aeval_genocchi_zero, eq_ratCast]
  ring

/-- Algebraic unit-interval integral of $G_n(X)$ via `Polynomial.uniformUmbralEval`:
for every $n \ge 1$, $\mathcal{L}_U(G_n) = -2 \frac{G_{n+1}}{n + 1}$. -/
theorem uniformUmbralEval_genocchi {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.uniformUmbralEval (Polynomial.genocchi n) =
      -2 * genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  rw [← integral_aeval_eq_uniformUmbralEval, integral_aeval_genocchi_unit hn]
  push_cast
  ring

/-- Difference identity expressing $2 X^n$ in terms of Genocchi polynomials:
$2 X^n = \frac{1}{n + 1}\bigl(G_{n+1}(X + 1) + G_{n+1}(X)\bigr)$ in $\mathbb{Q}[X]$. -/
theorem two_mul_X_pow_eq_genocchi_add (n : ℕ) :
    (2 : ℚ[X]) * X ^ n =
      C (((n + 1 : ℕ) : ℚ)⁻¹) *
        ((Polynomial.genocchi (n + 1)).comp (X + 1) + Polynomial.genocchi (n + 1)) := by
  rw [Polynomial.genocchi_comp_X_add_one_add (n + 1), Nat.add_sub_cancel]
  have hcast : ((n + 1 : ℕ) : ℚ[X]) = C ((n + 1 : ℕ) : ℚ) := by simp
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hcast]
  calc
    (2 : ℚ[X]) * X ^ n = (1 : ℚ[X]) * (2 * X ^ n) := by ring
    _ = (C (((n + 1 : ℕ) : ℚ)⁻¹) * C ((n + 1 : ℕ) : ℚ)) * (2 * X ^ n) := by
          rw [← C_mul, inv_mul_cancel₀ hn, map_one]
    _ = C (((n + 1 : ℕ) : ℚ)⁻¹) * (2 * C ((n + 1 : ℕ) : ℚ) * X ^ n) := by ring

/-- Appell addition theorem for Genocchi polynomials over any commutative $\mathbb{Q}$-algebra $R$:
$G_n(x + y) = \sum_{k=0}^n \binom{n}{k} G_k(x) y^{n-k}$. -/
theorem aeval_genocchi_add {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x y : R) :
    aeval (x + y) (Polynomial.genocchi n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * aeval x (Polynomial.genocchi k) * y ^ (n - k) := by
  cases n with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ m =>
    rw [aeval_genocchi_add_one_eq_mul_euler, Polynomial.aeval_euler_add, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Polynomial.genocchi_zero, map_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aeval_genocchi_add_one_eq_mul_euler, Nat.succ_sub_succ_eq_sub]
    have hch : ((m + 1 : ℕ) : R) * (m.choose k : R) =
        ((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
    calc
      ((m + 1 : ℕ) : R) * ((m.choose k : R) * aeval x (Polynomial.euler k) * y ^ (m - k))
          = (((m + 1 : ℕ) : R) * (m.choose k : R)) *
              aeval x (Polynomial.euler k) * y ^ (m - k) := by ring
      _ = (((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R)) *
            aeval x (Polynomial.euler k) * y ^ (m - k) := by rw [hch]
      _ = ((m + 1).choose (k + 1) : R) *
            (((k + 1 : ℕ) : R) * aeval x (Polynomial.euler k)) * y ^ (m - k) := by ring

/-- Polynomial translation identity in $\mathbb{Q}[X]$:
$G_n(X + C(y)) = \sum_{k=0}^n C\!\left(\binom{n}{k} y^{n-k}\right) G_k(X)$. -/
theorem genocchi_comp_X_add_C (n : ℕ) (y : ℚ) :
    (Polynomial.genocchi n).comp (X + C y) =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) * y ^ (n - k)) * Polynomial.genocchi k := by
  apply Polynomial.funext
  intro x
  have h := aeval_genocchi_add (R := ℚ) n x y
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, eval_comp, eval_add, eval_X, eval_C,
    eval_finsetSum, eval_mul] at h ⊢
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Double-argument identity in $\mathbb{Q}[X]$:
$\frac{1}{n!} G_n(2 X) = \sum_{k=0}^n \frac{1}{k!(n - k)!} G_k(X) X^{n-k}$. -/
theorem genocchi_comp_two_mul_X (n : ℕ) :
    C ((n.factorial : ℚ)⁻¹) * (Polynomial.genocchi n).comp (2 * X) =
      ∑ k ∈ Finset.range (n + 1),
        C (1 / ((k.factorial : ℚ) * ((n - k).factorial : ℚ))) *
          (Polynomial.genocchi k * X ^ (n - k)) := by
  apply Polynomial.funext
  intro x
  have h := aeval_genocchi_add (R := ℚ) n x x
  simp only [coe_aeval_eq_eval] at h
  have h2x : (2 : ℚ) * x = x + x := by ring
  rw [eval_mul, eval_C, eval_comp, eval_mul, eval_ofNat, eval_X, h2x, h, Finset.mul_sum,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hrat : (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
      1 / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
    field_simp [hn, hk_ne, hnk_ne]
    linarith [hch]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  calc
    (n.factorial : ℚ)⁻¹ * ((n.choose k : ℚ) * (Polynomial.genocchi k).eval x * x ^ (n - k))
        = ((n.factorial : ℚ)⁻¹ * (n.choose k : ℚ)) *
            ((Polynomial.genocchi k).eval x * x ^ (n - k)) := by ring
    _ = 1 / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) *
          ((Polynomial.genocchi k).eval x * x ^ (n - k)) := by rw [hrat]

/-- Boundary recurrence for Bernoulli polynomials: $B_n(1) - B_n(0) = \delta_{1,n}$. -/
theorem bernoulli_eval_one_sub_zero (n : ℕ) :
    (Polynomial.bernoulli n).eval 1 - (Polynomial.bernoulli n).eval 0 =
      if n = 1 then 1 else 0 := by
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero]
  rcases eq_or_ne n 1 with rfl | hn
  · norm_num
  · simp [hn, bernoulli_eq_bernoulli'_of_ne_one hn]

/-- Boundary recurrence for Euler polynomials: $E_n(1) + E_n(0) = 2 \delta_{0,n}$. -/
theorem euler_eval_one_add_zero (n : ℕ) :
    (Polynomial.euler n).eval 1 + (Polynomial.euler n).eval 0 =
      if n = 0 then 2 else 0 := by
  have h := Polynomial.aeval_euler_add_one_add (R := ℚ) n 0
  simp only [zero_add, coe_aeval_eq_eval] at h
  cases n with
  | zero => simpa using h
  | succ m => simp [h]

end GenocchiDerivativesIntegralsAndAddition

end Papers.arxiv_1209_0628

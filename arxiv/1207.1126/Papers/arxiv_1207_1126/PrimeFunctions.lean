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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
public import TauCeti.NumberTheory.PrimeCounting

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime-Counting, Chebyshev, and von Mangoldt Functions and Wolstenholme Divisibility

This module formalizes the prime-number identities and asymptotics from Section 2.4 of
Stephen Crowley, *"Two New Zeta Constants: Fractal String, Continued Fraction, and
Hypergeometric Aspects of the Riemann Zeta Function"* (`arXiv:1207.1126v1`), together with
the rational sequence $q_3(m)$, its homogeneous third-order recurrence, its first ten values,
and its Wolstenholme prime-divisibility property from Section 3.2.2:

1. **Prime counting and Chebyshev functions**:
   `primeCounting_floor_eq_sum_Icc`, `chebyshev_theta_eq_sum_range_nth`,
   `chebyshev_theta_eq_log_prod_range_nth`, and the counterexample
   `chebyshev_theta_five_ne_log_sum_primes` showing why the logarithm of a sum of primes
   cannot replace the logarithm of their product.
2. **Chebyshev's $\psi$, least common multiples, and von Mangoldt's $\Lambda$**:
   `chebyshev_psi_eq_sum_prime_pow`, `chebyshev_psi_eq_sum_mul_log_prime`,
   `chebyshev_psi_eq_sum_theta_logb`, `chebyshev_psi_eq_log_lcmUpto_floor`,
   `chebyshev_psi_eq_sum_Icc_vonMangoldt`, `vonMangoldt_eq_log_lcmUpto_div`,
   `neg_deriv_riemannZeta_div_eq_tsum_vonMangoldt`, and Havil's `gcd` erratum witness
   `havil_gcd_ne_chebyshevPsi`.
3. **Prime Number Theorem asymptotics**:
   bridging `TauCeti.primeIdealTheorem ℚ` and `TauCeti.primeCount_univ_isEquivalent_div_log ℚ`
   to the classical real-valued prime-counting and Chebyshev functions, yielding
   `tendsto_primeCounting_div`, `tendsto_chebyshevPsi_div`, and `tendsto_chebyshevTheta_div`.
4. **The rational sequence $q_3(m)$ and Wolstenholme divisibility**:
   `q3Rat`, its exact homogeneous third-order linear recurrence `q3Rat_recurrence`, the
   counterexample `q3Rat_recurrence_literal_ne` to the non-zero left-hand side typo, all ten
   explicit values `q3Rat_zero` through `q3Rat_nine`, and the Wolstenholme divisibility theorems
   `prime_dvd_num_quadraticHarmonic_pred`, `prime_dvd_num_q3Rat_sub_two`, and the off-by-one
   counterexample `not_five_dvd_num_q3Rat_four`.

## Main declarations

* `Papers.arxiv_1207_1126.primeCounting_floor_eq_sum_Icc`,
  `Papers.arxiv_1207_1126.primeCounting_two_ne_sum_lt`
* `Papers.arxiv_1207_1126.chebyshev_theta_eq_sum_range_nth`,
  `Papers.arxiv_1207_1126.chebyshev_theta_eq_log_prod_range_nth`,
  `Papers.arxiv_1207_1126.chebyshev_theta_five_ne_log_sum_primes`
* `Papers.arxiv_1207_1126.chebyshev_psi_eq_sum_prime_pow`,
  `Papers.arxiv_1207_1126.chebyshev_psi_eq_sum_mul_log_prime`,
  `Papers.arxiv_1207_1126.chebyshev_psi_eq_sum_theta_logb`,
  `Papers.arxiv_1207_1126.chebyshev_psi_eq_log_lcmUpto_floor`,
  `Papers.arxiv_1207_1126.chebyshev_psi_eq_sum_Icc_vonMangoldt`
* `Papers.arxiv_1207_1126.vonMangoldt_eq_log_lcmUpto_div`,
  `Papers.arxiv_1207_1126.neg_deriv_riemannZeta_div_eq_tsum_vonMangoldt`
* `Papers.arxiv_1207_1126.tendsto_primeCounting_div`,
  `Papers.arxiv_1207_1126.tendsto_chebyshevPsi_div`,
  `Papers.arxiv_1207_1126.tendsto_chebyshevTheta_div`,
  `Papers.arxiv_1207_1126.havil_gcd_ne_chebyshevPsi`
* `Papers.arxiv_1207_1126.q3Rat`, `Papers.arxiv_1207_1126.q3Rat_def`,
  `Papers.arxiv_1207_1126.q3Rat_recurrence`,
  `Papers.arxiv_1207_1126.q3Rat_recurrence_literal_ne`,
  `Papers.arxiv_1207_1126.q3Rat_zero`–`q3Rat_nine`
* `Papers.arxiv_1207_1126.prime_dvd_num_quadraticHarmonic_pred`,
  `Papers.arxiv_1207_1126.prime_dvd_num_q3Rat_sub_two`,
  `Papers.arxiv_1207_1126.not_five_dvd_num_q3Rat_four`

## Source correspondence

* `TwoNewZetaConstants.tex`, Section 2.4.1, Eq (74):
  `primeCounting_floor_eq_sum_Icc`, `primeCounting_two_ne_sum_lt`.
* `TwoNewZetaConstants.tex`, Section 2.4.2, Eq (75):
  `chebyshev_theta_eq_sum_range_nth`, `chebyshev_theta_eq_log_prod_range_nth`,
  `chebyshev_theta_five_ne_log_sum_primes`.
* `TwoNewZetaConstants.tex`, Section 2.4.2, Eqs (76)–(78) and
  von Mangoldt identities: `chebyshev_psi_eq_sum_prime_pow`,
  `chebyshev_psi_eq_sum_mul_log_prime`, `chebyshev_psi_eq_sum_theta_logb`,
  `chebyshev_psi_eq_log_lcmUpto_floor`, `chebyshev_psi_eq_sum_Icc_vonMangoldt`,
  `vonMangoldt_eq_log_lcmUpto_div`, `neg_deriv_riemannZeta_div_eq_tsum_vonMangoldt`,
  `havil_gcd_ne_chebyshevPsi`.
* `TwoNewZetaConstants.tex`, Section 2.4.2, Eq (79):
  `tendsto_primeCounting_div`, `tendsto_chebyshevPsi_div`, `tendsto_chebyshevTheta_div`.
* `TwoNewZetaConstants.tex`, Section 3.2.2, Eqs (104)–(110):
  `q3Rat`, `q3Rat_recurrence`, `q3Rat_recurrence_literal_ne`, `q3Rat_zero`–`q3Rat_nine`,
  `prime_dvd_num_quadraticHarmonic_pred`, `prime_dvd_num_q3Rat_sub_two`,
  `not_five_dvd_num_q3Rat_four`.

## Formalization notes

* In Section 2.4.1, Eq (74), the prime-counting sum is printed with a strict inequality $p < x$
  rather than $p \le x$; at $x = 2$ this omits the prime $2$, giving $0 \ne 1 = \pi(2)$
  (`primeCounting_two_ne_sum_lt`).
* In Section 2.4.2, Eq (75), the second expression for $\theta(x)$ writes
  $\ln(\sum_{k=1}^{\pi(x)} p_k)$
  instead of $\ln(\prod_{k=1}^{\pi(x)} p_k)$; see `chebyshev_theta_five_ne_log_sum_primes` and
  `chebyshev_theta_eq_log_prod_range_nth`.
* In Section 3.2.2, Eq (104), the third-order linear recurrence for $q_3(m)$ writes $q_3(m)$ on the
  left-hand side instead of $0$; see `q3Rat_recurrence_literal_ne` and `q3Rat_recurrence`.
* In Section 3.2.2 (following Eq (110)), the Wolstenholme divisibility remark states
  $p \mid \mathrm{numer}(q_3(p-1))$
  rather than $p \mid \mathrm{numer}(q_3(p-2))$ for primes $p \ge 5$ (due to $0$-based indexing
  of $q_3(m)$); see `not_five_dvd_num_q3Rat_four` and `prime_dvd_num_q3Rat_sub_two`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Filter Finset
open scoped Asymptotics Topology NumberField

/-! ### Prime Counting and Chebyshev's $\theta(x)$ -/

/-- The prime counting function $\pi(\lfloor x \rfloor)$ equals the sum of $1$ over all primes
$p \in \{1, \dots, \lfloor x \rfloor\}$ (valid for all $x \in \mathbb{R}$, in particular $0 \le x$).
-/
theorem primeCounting_floor_eq_sum_Icc (x : ℝ) :
    Nat.primeCounting ⌊x⌋₊ = ∑ p ∈ Finset.Icc 1 ⌊x⌋₊ with p.Prime, 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one, Finset.card_eq_sum_ones]

/-- Counterexample to the strict inequality $p < x$ in Section 2.4.1, Eq (74): at $x = 2$,
$\pi(2) = 1$, whereas summing $1$ over primes strictly less than $2$ gives $0$. -/
theorem primeCounting_two_ne_sum_lt :
    Nat.primeCounting 2 ≠ ∑ p ∈ Finset.Icc 1 2 with p.Prime ∧ p < 2, 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  decide

/-- Chebyshev's first function $\theta(x)$ equals the sum of $\log p_k$ over the first
$\pi(\lfloor x \rfloor)$ primes $p_k = \mathrm{nth\ Prime}\ k$ ($0$-indexed). -/
theorem chebyshev_theta_eq_sum_range_nth (x : ℝ) :
    Chebyshev.theta x =
      ∑ k ∈ Finset.range (Nat.primeCounting ⌊x⌋₊), Real.log (Nat.nth Nat.Prime k) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.sum_primesLE_eq_sum_range_nth]

/-- Chebyshev's first function $\theta(x)$ equals the logarithm of the product of the first
$\pi(\lfloor x \rfloor)$ primes $p_k = \mathrm{nth\ Prime}\ k$. -/
theorem chebyshev_theta_eq_log_prod_range_nth (x : ℝ) :
    Chebyshev.theta x =
      Real.log (∏ k ∈ Finset.range (Nat.primeCounting ⌊x⌋₊), (Nat.nth Nat.Prime k : ℝ)) := by
  rw [chebyshev_theta_eq_sum_range_nth, Real.log_prod]
  intro k _
  exact Nat.cast_ne_zero.mpr (Nat.prime_nth_prime k).ne_zero

private lemma primeCounting_five : Nat.primeCounting 5 = 3 := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]
  decide

private lemma nth_prime_one_eq_three : Nat.nth Nat.Prime 1 = 3 := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hlt : 2 < Nat.nth Nat.Prime 1 := h0 ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (by decide : 0 < 1)
  have hle : Nat.nth Nat.Prime 1 ≤ 3 := by
    have hcount : Nat.count Nat.Prime 3 = 1 := by decide
    have := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 3)
    rw [hcount] at this
    exact this.le
  omega

private lemma nth_prime_two_eq_five : Nat.nth Nat.Prime 2 = 5 := by
  have hcount : Nat.count Nat.Prime 5 = 2 := by decide
  have := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 5)
  rwa [hcount] at this

/-- Counterexample showing that Chebyshev's $\theta(5) = \log 30$ does not equal the logarithm of
the sum of primes up to $5$, namely $\log(2 + 3 + 5) = \log 10$. -/
theorem chebyshev_theta_five_ne_log_sum_primes :
    Chebyshev.theta 5 ≠
      Real.log (∑ k ∈ Finset.range (Nat.primeCounting 5), (Nat.nth Nat.Prime k : ℝ)) := by
  have hfloor : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [chebyshev_theta_eq_log_prod_range_nth, hfloor, primeCounting_five]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.nth_prime_zero_eq_two, nth_prime_one_eq_three, nth_prime_two_eq_five]
  intro hEq
  have hArg := Real.log_injOn_pos (by norm_num) (by norm_num) hEq
  norm_num at hArg

/-! ### Chebyshev's $\psi(x)$ and the von Mangoldt Function $\Lambda(n)$ -/

/-- Chebyshev's second function $\psi(x)$ expressed via prime multiplicities:
$\psi(x) = \sum_{p \le \lfloor x \rfloor} \lfloor \log_p \lfloor x \rfloor \rfloor \ln p$. -/
theorem chebyshev_psi_eq_sum_mul_log_prime (x : ℝ) :
    Chebyshev.psi x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p.log ⌊x⌋₊ : ℝ) * Real.log p := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_sum_mul_log_prime]

/-- Chebyshev's second function $\psi(x)$ as the sum over prime powers $p^r \le \lfloor x \rfloor$
($p$ prime, $r \ge 1$) of $\ln p$ (Section 2.4.2, Eq (76)):
$$\psi(x) = \sum_{p^r \le \lfloor x \rfloor}^{\{p \in \mathbb{P},\, r \ge 1\}} \ln p.$$ -/
theorem chebyshev_psi_eq_sum_prime_pow (x : ℝ) :
    Chebyshev.psi x =
      ∑ pr ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter (fun pr ↦ pr.1 ^ pr.2 ≤ ⌊x⌋₊),
        Real.log (pr.1 : ℝ) := by
  rw [chebyshev_psi_eq_sum_mul_log_prime, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hple : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp
  have hn0 : ⌊x⌋₊ ≠ 0 := by have := hp_prime.pos; omega
  have hfilter :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun r ↦ p ^ r ≤ ⌊x⌋₊) = Finset.Icc 1 (p.log ⌊x⌋₊) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr1, _⟩, hpow⟩
      exact ⟨hr1, Nat.le_log_of_pow_le hp_prime.one_lt hpow⟩
    · rintro ⟨hr1, hrlog⟩
      have hpow : p ^ r ≤ ⌊x⌋₊ := Nat.pow_le_of_le_log hn0 hrlog
      have hr_le : r ≤ p ^ r := (Nat.lt_pow_self hp_prime.one_lt (n := r)).le
      exact ⟨⟨hr1, hr_le.trans hpow⟩, hpow⟩
  dsimp only
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]

/-- Chebyshev's second function $\psi(x)$ as a sum of $\theta(x^{1/k})$ for
$1 \le k \le \lfloor \log_2 x \rfloor$ (valid for all $0 \le x$). -/
theorem chebyshev_psi_eq_sum_theta_logb {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x = ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊, Chebyshev.theta (x ^ ((k : ℝ)⁻¹)) := by
  rw [Chebyshev.psi_eq_sum_theta hx, Real.logb]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_div]

/-- Chebyshev's second function $\psi(x)$ equals $\log(\mathrm{lcm}(1, \dots, \lfloor x \rfloor))$.
-/
theorem chebyshev_psi_eq_log_lcmUpto_floor (x : ℝ) :
    Chebyshev.psi x = Real.log (Nat.lcmUpto ⌊x⌋₊) := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]

/-- Chebyshev's second function $\psi(x)$ equals $\sum_{n=1}^{\lfloor x \rfloor} \Lambda(n)$. -/
theorem chebyshev_psi_eq_sum_Icc_vonMangoldt (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi]
  rfl

/-- For every positive integer $n \ge 1$, the von Mangoldt function satisfies the telescoping
least-common-multiple ratio identity
$$\Lambda(n) = \log\!\left(\frac{\mathrm{lcm}(1, \dots, n)}{\mathrm{lcm}(1, \dots, n - 1)}\right).$$
-/
theorem vonMangoldt_eq_log_lcmUpto_div {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n =
      Real.log ((Nat.lcmUpto n : ℝ) / (Nat.lcmUpto (n - 1) : ℝ)) := by
  have h1 : (Nat.lcmUpto n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
  have h2 : (Nat.lcmUpto (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero (n - 1))
  rw [Real.log_div h1 h2, ← Chebyshev.psi_eq_log_lcmUpto n, ← Chebyshev.psi_eq_log_lcmUpto (n - 1),
    chebyshev_psi_eq_sum_Icc_vonMangoldt, chebyshev_psi_eq_sum_Icc_vonMangoldt,
    Nat.floor_natCast, Nat.floor_natCast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
  ring

/-- For every complex number $s$ with $\mathrm{Re}(s) > 1$, the negative logarithmic derivative of
the Riemann zeta function equals the Dirichlet series of the von Mangoldt function:
$$-\frac{\zeta'(s)}{\zeta(s)} = \sum_{n=1}^{\infty} \frac{\Lambda(n)}{n^s}.$$ -/
theorem neg_deriv_riemannZeta_div_eq_tsum_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) / ((n + 1 : ℂ) ^ s) := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  have hSumm : Summable (fun n : ℕ ↦
      LSeries.term (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [hSumm.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Nat.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one]

/-- Erratum witness regarding Havil's definition of $\psi(x)$ with $\gcd$ in place of
$\mathrm{lcm}$: at $x = 4$, $\log(\gcd(1, 2, 3, 4)) = \log 1 = 0$, whereas
$\psi(4) = \log 12 > 0$. -/
theorem havil_gcd_ne_chebyshevPsi :
    Real.log ((((Finset.Icc 1 4).gcd id : ℕ) : ℝ)) ≠ Chebyshev.psi 4 := by
  have hgcd : (Finset.Icc 1 4).gcd id = 1 := by decide
  rw [hgcd, Nat.cast_one, Real.log_one]
  have hpos : (0 : ℝ) < Chebyshev.psi 4 := by
    rw [chebyshev_psi_eq_log_lcmUpto_floor]
    have hfl : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
    have hlcm : Nat.lcmUpto 4 = 12 := by decide
    rw [hfl, hlcm]
    exact Real.log_pos (by norm_num)
  exact hpos.ne

/-! ### Prime Number Theorem Asymptotics via `TauCeti.primeIdealTheorem ℚ` -/

private lemma tauCeti_primesLE_rat_image (x : ℝ) :
    (TauCeti.primesLE ℚ x).image (fun v ↦ Rat.HeightOneSpectrum.natGenerator v) =
      Nat.primesLE ⌊x⌋₊ := by
  classical
  ext p
  simp only [Finset.mem_image, TauCeti.mem_normLE, Rat.HeightOneSpectrum.absNorm_asIdeal,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hprime : (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      Rat.HeightOneSpectrum.prime_natGenerator v
    have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hv
    exact ⟨(Nat.le_floor_iff hx0).mpr hv, hprime⟩
  · rintro ⟨hple, hp⟩
    have hx0 : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
      have := hp.two_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    refine ⟨v, ?_, hv⟩
    rw [hv]
    exact (Nat.cast_le.mpr hple).trans (Nat.floor_le hx0)

private lemma natGenerator_rat_injective :
    Function.Injective (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦
      Rat.HeightOneSpectrum.natGenerator v) := by
  intro v w hvw
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hvw)

private lemma primeCount_rat_univ_eq (x : ℝ) :
    TauCeti.primeCount ℚ Set.univ x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card, Finset.filter_true_of_mem (fun _ _ ↦ Set.mem_univ _),
    ← Nat.primesLE_card_eq_primeCounting, ← tauCeti_primesLE_rat_image x,
    Finset.card_image_of_injective _ natGenerator_rat_injective]

private lemma primeTheta_rat_univ_eq (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  classical
  rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE, ← tauCeti_primesLE_rat_image x,
    Finset.sum_image (fun a _ b _ hab ↦ natGenerator_rat_injective hab)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Rat.HeightOneSpectrum.absNorm_asIdeal]

private lemma primeVonMangoldtCoeff_rat_univ_eq (n : ℕ) :
    TauCeti.primeVonMangoldtCoeff ℚ Set.univ n = ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    rw [← hv, TauCeti.primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk, hv,
      ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

private lemma primePsi_rat_univ_eq (x : ℝ) :
    TauCeti.primePsi ℚ Set.univ x = Chebyshev.psi x := by
  rw [TauCeti.primePsi_eq_sum_range, Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
  exact Finset.sum_congr rfl fun n _ ↦ primeVonMangoldtCoeff_rat_univ_eq n

/-- **Prime Number Theorem for $\pi(x)$**:
$$\lim_{x \to \infty} \frac{\pi(\lfloor x \rfloor)}{x / \log x} = 1.$$ -/
theorem tendsto_primeCounting_div :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  have hEq : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) := by
    have h := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
    have hfun : TauCeti.primeCount ℚ Set.univ = fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
      funext primeCount_rat_univ_eq
    rwa [hfun] at h
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hEq

/-- **Prime Number Theorem for Chebyshev's $\psi(x)$**:
$$\lim_{x \to \infty} \frac{\psi(x)}{x} = 1.$$ -/
theorem tendsto_chebyshevPsi_div :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hEq : Chebyshev.psi ~[atTop] (fun x : ℝ ↦ x) := by
    have h := (TauCeti.primeIdealTheorem ℚ).1
    have hfun : TauCeti.primePsi ℚ Set.univ = Chebyshev.psi := funext primePsi_rat_univ_eq
    rwa [hfun] at h
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hx.ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hEq

/-- **Prime Number Theorem for Chebyshev's $\theta(x)$**:
$$\lim_{x \to \infty} \frac{\theta(x)}{x} = 1.$$ -/
theorem tendsto_chebyshevTheta_div :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hEq : Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) := by
    have h := (TauCeti.primeIdealTheorem ℚ).2.1
    have hfun : TauCeti.primeTheta ℚ Set.univ = Chebyshev.theta := funext primeTheta_rat_univ_eq
    rwa [hfun] at h
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hx.ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hEq

/-! ### The Rational Sequence $q_3(m)$ and Wolstenholme Divisibility -/

/-- The rational sequence $q_3(m) = -\frac{1}{m + 1} \sum_{k=1}^{m+1} \frac{1}{k^2}$ arising from
the analytic continuation of the fractal-string zeta series $\zeta^F(3)$. -/
def q3Rat (m : ℕ) : ℚ :=
  -(∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((k + 1 : ℚ) ^ 2)) / (m + 1 : ℚ)

/-- Definitional unfolding of `Papers.arxiv_1207_1126.q3Rat`. -/
theorem q3Rat_def (m : ℕ) :
    q3Rat m = -(∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((k + 1 : ℚ) ^ 2)) / (m + 1 : ℚ) :=
  rfl

/-- Connection between `q3Rat m` and `NumberTheory.quadraticHarmonic (m + 1)`. -/
theorem q3Rat_eq_neg_quadraticHarmonic_div (m : ℕ) :
    q3Rat m = -NumberTheory.quadraticHarmonic (m + 1) / (m + 1 : ℚ) := by
  rw [q3Rat_def, NumberTheory.quadraticHarmonic_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rw [one_div]

/-- Exact homogeneous third-order linear recurrence satisfied by `q3Rat` for all $m \in \mathbb{N}$:
$$(m^3 + 8 m^2 + 21 m + 18) q_3(m + 1)
  + (-2 m^3 - 20 m^2 - 67 m - 75) q_3(m + 2)
  + (m^3 + 12 m^2 + 48 m + 64) q_3(m + 3) = 0.$$ -/
theorem q3Rat_recurrence (m : ℕ) :
    q3Rat (m + 1) * ((m : ℚ) ^ 3 + 8 * (m : ℚ) ^ 2 + 21 * (m : ℚ) + 18) +
      q3Rat (m + 2) * (-2 * (m : ℚ) ^ 3 - 20 * (m : ℚ) ^ 2 - 67 * (m : ℚ) - 75) +
      q3Rat (m + 3) * ((m : ℚ) ^ 3 + 12 * (m : ℚ) ^ 2 + 48 * (m : ℚ) + 64) = 0 := by
  rw [q3Rat_eq_neg_quadraticHarmonic_div, q3Rat_eq_neg_quadraticHarmonic_div,
    q3Rat_eq_neg_quadraticHarmonic_div]
  have h1 : (m + 2 : ℚ) ≠ 0 := by positivity
  have h2 : (m + 3 : ℚ) ≠ 0 := by positivity
  have h3 : (m + 4 : ℚ) ≠ 0 := by positivity
  have hStep2 : NumberTheory.quadraticHarmonic (m + 3) =
      NumberTheory.quadraticHarmonic (m + 2) + ((m + 3 : ℚ) ^ 2)⁻¹ := by
    rw [NumberTheory.quadraticHarmonic_succ]; push_cast; ring
  have hStep3 : NumberTheory.quadraticHarmonic (m + 4) =
      NumberTheory.quadraticHarmonic (m + 2) + ((m + 3 : ℚ) ^ 2)⁻¹ + ((m + 4 : ℚ) ^ 2)⁻¹ := by
    rw [NumberTheory.quadraticHarmonic_succ, hStep2]; push_cast; ring
  rw [show (m + 1 + 1 : ℕ) = m + 2 by omega, show (m + 2 + 1 : ℕ) = m + 3 by omega,
    show (m + 3 + 1 : ℕ) = m + 4 by omega, hStep2, hStep3]
  push_cast
  field_simp [h1, h2, h3]
  ring

/-- Explicit value $q_3(0) = -1$. -/
@[simp, grind =]
theorem q3Rat_zero : q3Rat 0 = -1 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(1) = -5 / 8$. -/
@[simp, grind =]
theorem q3Rat_one : q3Rat 1 = -5 / 8 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(2) = -49 / 108$. -/
@[simp, grind =]
theorem q3Rat_two : q3Rat 2 = -49 / 108 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(3) = -205 / 576$. -/
theorem q3Rat_three : q3Rat 3 = -205 / 576 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(4) = -5269 / 18000$. -/
theorem q3Rat_four : q3Rat 4 = -5269 / 18000 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(5) = -5369 / 21600$. -/
theorem q3Rat_five : q3Rat 5 = -5369 / 21600 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(6) = -266681 / 1234800$. -/
theorem q3Rat_six : q3Rat 6 = -266681 / 1234800 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(7) = -1077749 / 5644800$. -/
theorem q3Rat_seven : q3Rat 7 = -1077749 / 5644800 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(8) = -9778141 / 57153600$. -/
theorem q3Rat_eight : q3Rat 8 = -9778141 / 57153600 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Explicit value $q_3(9) = -1968329 / 12700800$. -/
theorem q3Rat_nine : q3Rat 9 = -1968329 / 12700800 := by
  norm_num [q3Rat_def, Finset.sum_range_succ]

/-- Counterexample showing that the literal inhomogeneous form of the third-order recurrence with
$q_3(m)$ on the left-hand side fails at $m = 0$, where $q_3(0) = -1 \ne 0$. -/
theorem q3Rat_recurrence_literal_ne :
    q3Rat 0 ≠
      q3Rat 1 * ((0 : ℚ) ^ 3 + 8 * (0 : ℚ) ^ 2 + 21 * (0 : ℚ) + 18) +
        q3Rat 2 * (-2 * (0 : ℚ) ^ 3 - 20 * (0 : ℚ) ^ 2 - 67 * (0 : ℚ) - 75) +
        q3Rat 3 * ((0 : ℚ) ^ 3 + 12 * (0 : ℚ) ^ 2 + 48 * (0 : ℚ) + 64) := by
  have h0 := q3Rat_recurrence 0
  simp only [Nat.cast_zero, zero_add] at h0
  rw [h0, q3Rat_zero]
  norm_num

/-- **Wolstenholme divisibility for quadratic harmonic numbers**: for every prime $p \ge 5$,
$p$ divides the numerator of $\sum_{k=1}^{p-1} \frac{1}{k^2}$. -/
theorem prime_dvd_num_quadraticHarmonic_pred {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k + 1 : ℚ) ^ 2)).num := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hMod := NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (p := p) hp5
  have hSumEq : NumberTheory.quadraticHarmonic (p - 1) =
      ∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k + 1 : ℚ) ^ 2) := by
    rw [NumberTheory.quadraticHarmonic_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [one_div]
  rw [Rat.qModEq_iff, sub_zero, hSumEq] at hMod
  exact hMod.2

/-- **Wolstenholme divisibility for $q_3(p - 2)$**: for every prime $p \ge 5$,
$p$ divides the reduced numerator of $q_3(p - 2) = -\frac{1}{p - 1} \sum_{k=1}^{p-1} \frac{1}{k^2}$.
-/
theorem prime_dvd_num_q3Rat_sub_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ (q3Rat (p - 2)).num := by
  have hFact : Fact p.Prime := ⟨hp⟩
  have hMod : Rat.QModEq p (NumberTheory.quadraticHarmonic (p - 1)) 0 :=
    NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (p := p) hp5
  have hp1_ne : p - 1 ≠ 0 := by omega
  have hCop : (p - 1).Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hInvInt : Rat.IsModIntegral p (-(((p - 1 : ℕ) : ℚ)⁻¹)) := by
    have h1 : Rat.IsModIntegral p ((1 : ℚ) / ((p - 1 : ℕ) : ℚ)) :=
      (Rat.isModIntegral_one p).div_natCast hp1_ne hCop
    simpa [one_div] using h1.neg
  have hMul := hMod.mul_left hInvInt
  have hEq : q3Rat (p - 2) = -(((p - 1 : ℕ) : ℚ)⁻¹) * NumberTheory.quadraticHarmonic (p - 1) := by
    rw [q3Rat_eq_neg_quadraticHarmonic_div, show p - 2 + 1 = p - 1 by omega]
    have hCast : ((p - 2 : ℕ) : ℚ) + 1 = ((p - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show p - 2 + 1 = p - 1 by omega)
    rw [hCast]
    ring
  rw [Rat.qModEq_iff, mul_zero, sub_zero, ← hEq] at hMul
  exact hMul.2

/-- Counterexample for the off-by-one shift $q_3(p - 1)$ at $p = 5$: $q_3(4) = -5269 / 18000$,
whose reduced numerator $-5269$ is not divisible by $5$. -/
theorem not_five_dvd_num_q3Rat_four : ¬ ((5 : ℤ) ∣ (q3Rat 4).num) := by
  rw [q3Rat_four]
  norm_num

end Papers.arxiv_1207_1126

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

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletEta.Series
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Hypergeometric Foundations for Zeta, Polylogarithm, and Special Functions

This module formalizes the foundational parameter-vector notation, Riemann/Hurwitz zeta and Lerch
transcendent representations, hypergeometric polylogarithm and zeta series, and appendix
special-function identities from Stephen Crowley's preprint *Two New Zeta Constants: Fractal String,
Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function* (`arXiv:1207.1126v1`).

## Main declarations

- **Parameter-vector helpers**: `Papers.arxiv_1207_1126.constVec`,
  `Papers.arxiv_1207_1126.oneConsConstVec`,
  `Papers.arxiv_1207_1126.shiftLastVec` with definitional and evaluation lemmas.
- **Riemann zeta, Dirichlet eta, Hurwitz zeta, and Lerch transcendent**:
  `Papers.arxiv_1207_1126.riemannZeta_eq_inv_one_sub_two_neg_pow_mul_tsum_odd`,
  `Papers.arxiv_1207_1126.riemannZeta_eq_inv_one_sub_two_pow_mul_dirichletEta`,
  `Papers.arxiv_1207_1126.riemannZeta_two_ne_one_sub_two_neg_pow_mul_dirichletEta`,
  `Papers.arxiv_1207_1126.tendsto_sum_dirichletEtaTerm`,
  `Papers.arxiv_1207_1126.hasSum_dirichletEtaTerm`,
  `Papers.arxiv_1207_1126.dirichletEta_eq_inv_Gamma_mul_integral_Ioi`,
  `Papers.arxiv_1207_1126.riemannZeta_reflection`, `Papers.arxiv_1207_1126.hurwitzZetaSeries`,
  `Papers.arxiv_1207_1126.hurwitzZetaReal`, `Papers.arxiv_1207_1126.hurwitzZetaSeries_one`,
  `Papers.arxiv_1207_1126.hurwitzZetaSeries_one_half`, `Papers.arxiv_1207_1126.lerchPhi`,
  `Papers.arxiv_1207_1126.lerchPhi_one_eq_hurwitzZetaSeries`,
  `Papers.arxiv_1207_1126.lerchPhi_one_one`,
  `Papers.arxiv_1207_1126.lerchPhi_one_one_half`,
  `Papers.arxiv_1207_1126.lerchPhi_one_middle_eq_hypergeometric`,
  `Papers.arxiv_1207_1126.lerchPhi_nat_eq_generalized`,
  `Papers.arxiv_1207_1126.summable_hurwitzZetaSeries_nat`,
  `Papers.arxiv_1207_1126.hurwitzZetaSeries_nat_eq_generalized`,
  `Papers.arxiv_1207_1126.riemannZeta_nat_eq_half_generalized`,
  `Papers.arxiv_1207_1126.riemannZeta_nat_eq_constOne_generalized`,
  `Papers.arxiv_1207_1126.generalized_oneHalf_eq_one_sub_two_neg_pow_mul`.
- **Hypergeometric polylogarithm and zeta series**:
  `Papers.arxiv_1207_1126.polylogHG`, `Papers.arxiv_1207_1126.zetaHG`,
  `Papers.arxiv_1207_1126.generalizedCoeff_constOne_constTwo`,
  `Papers.arxiv_1207_1126.polylogHG_eq_complexPolylog`,
  `Papers.arxiv_1207_1126.polylogHG_eq_complexPolylog_of_le`,
  `Papers.arxiv_1207_1126.zetaHG_eq_riemannZeta`, `Papers.arxiv_1207_1126.hasDerivAt_polylogHG`,
  `Papers.arxiv_1207_1126.deriv_polylogHG`,
  `Papers.arxiv_1207_1126.integral_generalized_constOne_constTwo`,
  `Papers.arxiv_1207_1126.complexPolylog_one_eq_neg_one_div`,
  `Papers.arxiv_1207_1126.balanceExcess_polylogHG`,
  `Papers.arxiv_1207_1126.isKBalanced_polylogHG`,
  `Papers.arxiv_1207_1126.isBalanced_polylogHG_iff`,
  `Papers.arxiv_1207_1126.tauCeti_polylog_zero_neg_one`,
  `Papers.arxiv_1207_1126.riemannZeta_zero_eq_tauCeti_polylog`.
- **Appendix special-function identities**:
  `Papers.arxiv_1207_1126.harmonic_two_ne_sum_const_inv`,
  `Papers.arxiv_1207_1126.harmonic_eq_digamma_add_eulerMascheroni`,
  `Papers.arxiv_1207_1126.harmonic_eq_tsum_div`,
  `Papers.arxiv_1207_1126.harmonic_eq_generalized`,
  `Papers.arxiv_1207_1126.polygamma_zero_eq_tsum_sub_eulerMascheroni`,
  `Papers.arxiv_1207_1126.digamma_eq_generalized_sub_eulerMascheroni`,
  `Papers.arxiv_1207_1126.polygamma_eq_tsum_neg`,
  `Papers.arxiv_1207_1126.polygamma_eq_generalized`,
  `Papers.arxiv_1207_1126.polygamma_eq_mul_hurwitzZetaReal`,
  `Papers.arxiv_1207_1126.hurwitzZetaReal_two_three_ne_three_two`,
  `Papers.arxiv_1207_1126.polygamma_one_nat_eq_pi_sq_div_six_sub_sum`,
  `Papers.arxiv_1207_1126.besselI_eq_generalized`,
  `Papers.arxiv_1207_1126.cauchyExpIntegral_eq_generalized`.

## Source correspondence

- `TwoNewZetaConstants.tex`:
  - Parameter vectors (Eqs (83) and (88)): `constVec`,
    `oneConsConstVec`, `shiftLastVec`.
  - Sections 1.1–1.1.2 (Eqs (1)–(12)):
    zeta, eta, Hurwitz, and Lerch identities.
  - Sections 1.1.3 & 1.1.5 (Eqs (13)–(17) and Eq (27)): hypergeometric polylogarithm,
    derivatives, integrals, balance, and
    `ζ(0) = Li_0(-1) = -1/2`.
  - Harmonic, polygamma (Eqs (121)–(123)), Bessel `I_n`, and exponential integral
    `Ei` hypergeometric representations.

## Formalization notes

- In Section 1.1, Eq (1), the preprint writes `\zeta(t) = (1 - 2^{-t}) \eta(t)` instead of
  `\zeta(t) = (1 - 2^{1 - t})^{-1} \eta(t)`; we formalize the repaired identity and provide the
  counterexample `riemannZeta_two_ne_one_sub_two_neg_pow_mul_dirichletEta` at `t = 2`.
- In Section 3.2.3, Eq (113), the preprint prints `H(n) = \sum_{i=1}^n 1 / n`
  with constant summand `1 / n` instead of `1 / i`; we provide the counterexample
  `harmonic_two_ne_sum_const_inv` at `n = 2`.
- In Appendix Section 4.2.1, Eq (122), the preprint writes
  `\Psi^{(n)}(x) = (-1)^{n+1} n! \zeta(x, n+1)`
  with swapped arguments in `\zeta`; we formalize the repaired identity with `\zeta(n + 1, x)` and
  provide the counterexample `hurwitzZetaReal_two_three_ne_three_two` at `n = 1, x = 3`.
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter PaperLib.DirichletEta Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Parameter-Vector Helpers -/
section ParameterVectors

/-- Constant parameter vector `\vec{c}_n = (c, ..., c)` of length `n`. -/
def constVec {K : Type*} (c : K) (n : ℕ) : Fin n → K := fun _ ↦ c

/-- Definitional expansion of `constVec`. -/
theorem constVec_def {K : Type*} (c : K) (n : ℕ) :
    constVec c n = fun _ : Fin n ↦ c := rfl

/-- Pointwise evaluation of `constVec`. -/
@[simp, grind =]
theorem constVec_apply {K : Type*} (c : K) (n : ℕ) (i : Fin n) :
    constVec c n i = c := rfl

/-- Parameter vector `(1, \vec{c}_n) = (1, c, ..., c)` of length `n + 1`. -/
def oneConsConstVec {K : Type*} [One K] (c : K) (n : ℕ) : Fin (n + 1) → K :=
  Fin.cons 1 (constVec c n)

/-- Definitional expansion of `oneConsConstVec`. -/
theorem oneConsConstVec_def {K : Type*} [One K] (c : K) (n : ℕ) :
    oneConsConstVec c n = Fin.cons 1 (constVec c n) := rfl

/-- Head evaluation of `oneConsConstVec`. -/
@[simp, grind =]
theorem oneConsConstVec_zero {K : Type*} [One K] (c : K) (n : ℕ) :
    oneConsConstVec c n 0 = 1 := rfl

/-- Tail evaluation of `oneConsConstVec`. -/
@[simp, grind =]
theorem oneConsConstVec_succ {K : Type*} [One K] (c : K) (n : ℕ) (i : Fin n) :
    oneConsConstVec c n i.succ = c := rfl

/-- Shifted constant parameter vector `\vec{c}^{+j}_n = (c, ..., c, c + j)` of length `n`. -/
def shiftLastVec {K : Type*} [Add K] (c : K) (n : ℕ) (j : K) : Fin n → K :=
  fun i ↦ if i.val + 1 = n then c + j else c

/-- Definitional expansion of `shiftLastVec`. -/
theorem shiftLastVec_def {K : Type*} [Add K] (c : K) (n : ℕ) (j : K) :
    shiftLastVec c n j = fun i : Fin n ↦ if i.val + 1 = n then c + j else c := rfl

/-- Evaluation of `shiftLastVec` at the last coordinate. -/
@[simp, grind =]
theorem shiftLastVec_last {K : Type*} [Add K] (c : K) (n : ℕ) (j : K) :
    shiftLastVec c (n + 1) j (Fin.last n) = c + j := by
  simp [shiftLastVec_def]

/-- Evaluation of `shiftLastVec` at a non-last coordinate. -/
@[simp, grind =]
theorem shiftLastVec_castSucc {K : Type*} [Add K] (c : K) (n : ℕ) (j : K) (i : Fin n) :
    shiftLastVec c (n + 1) j i.castSucc = c := by
  simp [shiftLastVec_def, Fin.val_castSucc, Nat.ne_of_lt i.isLt]

end ParameterVectors

/-! ### 2. Pochhammer and Hypergeometric Coefficient Identities -/
section HypergeometricCoeffs

private lemma ascPochhammer_eval_one {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (1 : R) = (k ! : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two {R : Type*} [CommSemiring R] (k : ℕ) :
    (ascPochhammer R k).eval (2 : R) = ((k + 1)! : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma ascPochhammer_eval_one_add_ne_zero {K : Type*} [Field K]
    (v : K) (k : ℕ) (hv : ∀ m : ℕ, v + (m : K) ≠ 0) :
    (ascPochhammer K k).eval (1 + v) ≠ 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    have hm := hv (m + 1)
    push_cast at hm
    convert hm using 1
    ring

private lemma ascPochhammer_eval_succ_div {K : Type*} [Field K]
    (v : K) (k : ℕ) (hv : ∀ m : ℕ, v + (m : K) ≠ 0) :
    (ascPochhammer K k).eval v / (ascPochhammer K k).eval (1 + v) = v / (v + k) := by
  have h1 : (ascPochhammer K (k + 1)).eval v = (ascPochhammer K k).eval v * (v + k) :=
    ascPochhammer_succ_eval k v
  have h2 : (ascPochhammer K (k + 1)).eval v = v * (ascPochhammer K k).eval (1 + v) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left, add_comm]
  rw [div_eq_div_iff (ascPochhammer_eval_one_add_ne_zero v k hv) (hv k)]
  linear_combination h1.symm.trans h2

/-- Over any characteristic-zero field `K`, the `k`-th term of
`_{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; t)` equals `t ^ k / (k + 1) ^ n`. -/
theorem generalizedCoeff_constOne_constTwo {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (t : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff (constVec (1 : K) (n + 1)) (constVec (2 : K) n) t k =
      t ^ k / ((k + 1 : K) ^ n) := by
  rw [Hypergeometric.generalizedCoeff_def]
  simp only [constVec_apply, ascPochhammer_eval_one, ascPochhammer_eval_two, prod_const,
    card_univ, Fintype.card_fin]
  have hfac : ((k + 1)! : K) = (k + 1 : K) * (k ! : K) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hfac, mul_pow, pow_succ]
  field_simp [hkf, hk1]

private lemma generalizedCoeff_oneConsConstVec {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (v z : K) (k : ℕ) (hv : ∀ m : ℕ, v + (m : K) ≠ 0) :
    Hypergeometric.generalizedCoeff (oneConsConstVec v n) (constVec (1 + v) n) z k =
      (v / (v + k)) ^ n * z ^ k := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_succ]
  simp only [oneConsConstVec_zero, oneConsConstVec_succ, constVec_apply, ascPochhammer_eval_one,
    prod_const, card_univ, Fintype.card_fin]
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdenn : ((ascPochhammer K k).eval (1 + v)) ^ n ≠ 0 :=
    pow_ne_zero n (ascPochhammer_eval_one_add_ne_zero v k hv)
  rw [← ascPochhammer_eval_succ_div v k hv, div_pow]
  field_simp [hkf, hdenn]

end HypergeometricCoeffs

/-! ### 3. Riemann Zeta, Dirichlet Eta, Hurwitz Zeta, and Lerch Transcendent -/
section ZetaAndLerch

private lemma summable_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s := by
  have h0 : Summable fun n : ℕ ↦ 1 / (n : ℂ) ^ s :=
    Complex.summable_one_div_nat_cpow.mpr hs
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0

private lemma summable_odd_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ((2 * n + 1 : ℂ)) ^ (-s) := by
  have hbase := summable_one_div_nat_add_one_cpow hs
  have hcomp : Summable fun n : ℕ ↦ 1 / ((2 * n : ℕ) + 1 : ℂ) ^ s :=
    hbase.comp_injective (fun a b hab ↦ by omega)
  refine hcomp.congr fun n ↦ ?_
  rw [Complex.cpow_neg, one_div]
  push_cast
  rfl

private lemma summable_even_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ((2 * n + 2 : ℂ)) ^ (-s) := by
  have hbase := summable_one_div_nat_add_one_cpow hs
  have hcomp : Summable fun n : ℕ ↦ 1 / ((2 * n + 1 : ℕ) + 1 : ℂ) ^ s :=
    hbase.comp_injective (fun a b hab ↦ by omega)
  refine hcomp.congr fun n ↦ ?_
  rw [Complex.cpow_neg, one_div]
  congr 2
  push_cast
  ring

private lemma one_sub_two_neg_cpow_ne_zero {s : ℂ} (hs : 1 < s.re) :
    1 - (2 : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hpow : (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hnorm := congrArg norm hpow
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re] at hnorm
  have hlt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  linarith

/-- Odd-term Dirichlet series representation of the Riemann zeta function: for `1 < s.re`,
`ζ(s) = (1 - 2^(-s))⁻¹ * ∑' n, (2 * n + 1)^(-s)`. -/
theorem riemannZeta_eq_inv_one_sub_two_neg_pow_mul_tsum_odd {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = (1 - (2 : ℂ) ^ (-s))⁻¹ * ∑' n : ℕ, ((2 * n + 1 : ℂ)) ^ (-s) := by
  let f : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1) ^ (-s)
  have hzeta : riemannZeta s = ∑' n : ℕ, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun n ↦ ?_
    simp only [f, one_div, Complex.cpow_neg]
  have h0 : Summable fun k : ℕ ↦ f (2 * k) := by
    refine (summable_odd_cpow hs).congr fun k ↦ ?_; simp only [f]; push_cast; rfl
  have h1 : Summable fun k : ℕ ↦ f (2 * k + 1) := by
    refine (summable_even_cpow hs).congr fun k ↦ ?_; simp only [f]; congr 1; push_cast; ring
  have hsplit_eq : riemannZeta s =
      (∑' n : ℕ, ((2 * n + 1 : ℂ)) ^ (-s)) + ∑' n : ℕ, ((2 * n + 2 : ℂ)) ^ (-s) := by
    rw [hzeta, ← tsum_even_add_odd h0 h1]
    congr 1
    · refine tsum_congr fun k ↦ ?_; simp only [f]; push_cast; rfl
    · refine tsum_congr fun k ↦ ?_; simp only [f]; congr 1; push_cast; ring
  have heven_eq : (∑' n : ℕ, ((2 * n + 2 : ℂ)) ^ (-s)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hzeta, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h2 : (2 * n + 2 : ℂ) = (((2 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, Complex.mul_cpow_ofReal_nonneg zero_le_two (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
    simp only [f]; push_cast; rfl
  have hfactor : (1 - (2 : ℂ) ^ (-s)) * riemannZeta s =
      ∑' n : ℕ, ((2 * n + 1 : ℂ)) ^ (-s) := by
    rw [sub_mul, one_mul, ← heven_eq, hsplit_eq, add_sub_cancel_right]
  rw [← hfactor, inv_mul_cancel_left₀ (one_sub_two_neg_cpow_ne_zero hs)]

/-- Repaired Dirichlet eta relation for the Riemann zeta function: whenever `s ≠ 1` and
`1 - 2^(1 - s) ≠ 0`, `ζ(s) = (1 - 2^(1 - s))⁻¹ * η(s)`. -/
theorem riemannZeta_eq_inv_one_sub_two_pow_mul_dirichletEta {s : ℂ} (hs : s ≠ 1)
    (h2 : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    riemannZeta s = (1 - (2 : ℂ) ^ (1 - s))⁻¹ * dirichletEta s := by
  rw [dirichletEta_eq_of_ne_one hs, inv_mul_cancel_left₀ h2]

/-- Counterexample showing that the preprint's formula `ζ(t) = (1 - 2^(-t)) * η(t)` fails at
`t = 2`: `(1 - 2^(-2)) * η(2) = (3/4) * (1/2) * ζ(2) ≠ ζ(2)` since `ζ(2) = π²/6 ≠ 0`. -/
theorem riemannZeta_two_ne_one_sub_two_neg_pow_mul_dirichletEta :
    riemannZeta 2 ≠ (1 - (2 : ℂ) ^ (-(2 : ℂ))) * dirichletEta 2 := by
  have h2ne1 : (2 : ℂ) ≠ 1 := by norm_num
  rw [dirichletEta_eq_of_ne_one h2ne1]
  have hpow1 : (2 : ℂ) ^ (-(2 : ℂ)) = (4 : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, show (2 : ℂ) ^ (2 : ℂ) = 4 by norm_cast]
  have hpow2 : (2 : ℂ) ^ (1 - (2 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [show (1 : ℂ) - 2 = -1 by ring, Complex.cpow_neg_one]
  rw [hpow1, hpow2]
  intro h
  have hzeta0 : riemannZeta 2 = 0 := by
    have hmul : ((1 - (4 : ℂ)⁻¹) * (1 - (2 : ℂ)⁻¹) - 1) * riemannZeta 2 = 0 := by
      linear_combination -h
    have hcoeff : ((1 - (4 : ℂ)⁻¹) * (1 - (2 : ℂ)⁻¹) - 1 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff
  have hne : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  exact hne hzeta0

/-- Convergent alternating partial sums for the Dirichlet eta function on `0 < s.re`:
`∑_{n=0}^{N-1} (-1)^n / (n + 1)^s → η(s)` as `N → ∞`. -/
theorem tendsto_sum_dirichletEtaTerm {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) atTop
      (𝓝 (dirichletEta s)) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simpa only [dirichletEta_one, dirichletEtaTerm_def] using tendsto_sum_dirichletEtaTerm_one
  · simpa only [dirichletEta_eq_of_ne_one hs1, dirichletEtaTerm_def] using
      tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1

/-- Absolute `HasSum` representation of the Dirichlet eta function on `1 < s.re`:
`HasSum (fun n ↦ (-1)^n / (n + 1)^s) (η(s))`. -/
theorem hasSum_dirichletEtaTerm {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) (dirichletEta s) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [dirichletEta_eq_of_ne_one hs1,
    ← tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs]
  exact (summable_dirichletEtaTerm_iff.mpr hs).hasSum.congr_fun fun n ↦ by
    simp only [dirichletEtaTerm_def]

private lemma integrableOn_cpow_mul_exp_neg_mul_Ioi {t : ℂ} (ht : 0 < t.re) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (t - 1) * Complex.exp (-(r * x)))
      (Set.Ioi (0 : ℝ)) := by
  have hreal : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (t.re - 1) * Real.exp (-(r * x)))
      (Set.Ioi (0 : ℝ)) := by
    have hcomp := ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent ht)).comp_mul_left' hr.ne'
    have hcomp' : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ (t.re - 1)) (Set.Ioi (0 : ℝ)) := by
      rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
      refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · have hrx : r * x ∈ Set.Ioi (0 : ℝ) := mul_pos hr hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hrx]
      · have hrx : r * x ∉ Set.Ioi (0 : ℝ) := by
          intro h; apply hx; exact (mul_pos_iff_of_pos_left hr).mp h
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hrx]
    have hcmul : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ r ^ (-(t.re - 1)) * (Real.exp (-(r * x)) * (r * x) ^ (t.re - 1)))
        (Set.Ioi (0 : ℝ)) := hcomp'.const_mul (r ^ (-(t.re - 1)))
    refine hcmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    dsimp only
    rw [Real.mul_rpow hr.le hx.le, mul_comm (Real.exp _), ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ (x : ℂ) ^ (t - 1) * Complex.exp (-(r * x)))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hx
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
    have hcp : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (t - 1)) x :=
      ((Complex.hasStrictDerivAt_cpow_const (c := t - 1)
        hslit).hasDerivAt.continuousAt).comp Complex.continuous_ofReal.continuousAt
    have hexp : ContinuousAt (fun y : ℝ ↦ Complex.exp (-(r * (y : ℂ)))) x := by fun_prop
    exact (hcp.mul hexp).continuousWithinAt
  refine MeasureTheory.Integrable.mono' hreal hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Set.mem_Ioi] at hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
    show -((r : ℂ) * (x : ℂ)) = ((-(r * x) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

/-- Mellin integral representation of the Dirichlet eta function on the open right half-plane
`0 < t.re`:
`η(t) = (Γ(t))⁻¹ * ∫ x in Ioi 0, x^(t - 1) * (1 / (exp x + 1))`. -/
theorem dirichletEta_eq_inv_Gamma_mul_integral_Ioi {t : ℂ} (ht : 0 < t.re) :
    dirichletEta t = (Complex.Gamma t)⁻¹ *
      ∫ x : ℝ in Set.Ioi (0 : ℝ), (x : ℂ) ^ (t - 1) * (1 / (Real.exp x + 1 : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun k x ↦
    (x : ℂ) ^ (t - 1) *
      (Complex.exp (-(((2 * k + 1 : ℝ) : ℂ) * x)) - Complex.exp (-(((2 * k + 2 : ℝ) : ℂ) * x)))
  have hF_int : ∀ k : ℕ, MeasureTheory.IntegrableOn (F k) (Set.Ioi (0 : ℝ)) := fun k ↦ by
    have h1 := integrableOn_cpow_mul_exp_neg_mul_Ioi ht (r := (2 * k + 1 : ℝ)) (by positivity)
    have h2 := integrableOn_cpow_mul_exp_neg_mul_Ioi ht (r := (2 * k + 2 : ℝ)) (by positivity)
    exact (h1.sub h2).congr_fun (fun x _ ↦ by dsimp [F]; ring) measurableSet_Ioi
  have hF_norm_le : ∀ k : ℕ, ∫ x : ℝ in Set.Ioi (0 : ℝ), ‖F k x‖ ≤
      (1 / (2 * k + 1 : ℝ)) ^ (t.re + 1) * Real.Gamma (t.re + 1) := fun k ↦ by
    have hr : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
    have hdom_int : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ x ^ (t.re + 1 - 1) * Real.exp (-((2 * k + 1 : ℝ) * x)))
        (Set.Ioi (0 : ℝ)) := by
      have hc : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ ‖(x : ℂ) ^ (((t.re + 1 : ℝ) : ℂ) - 1) *
            Complex.exp (-(((2 * k + 1 : ℝ) : ℂ) * x))‖) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_cpow_mul_exp_neg_mul_Ioi (t := ((t.re + 1 : ℝ) : ℂ))
          (by simp; linarith) hr).norm
      refine hc.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at hx
      dsimp only
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re, show -(((2 * k + 1 : ℝ) : ℂ) * (x : ℂ)) =
          ((-((2 * k + 1 : ℝ) * x) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < t.re + 1) hr]
    refine MeasureTheory.setIntegral_mono_on (hF_int k).norm hdom_int measurableSet_Ioi
      fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    have hdiff : Complex.exp (-(((2 * k + 1 : ℝ) : ℂ) * x)) -
        Complex.exp (-(((2 * k + 2 : ℝ) : ℂ) * x)) =
        (((Real.exp (-((2 * k + 1 : ℝ) * x)) * (1 - Real.exp (-x)) : ℝ)) : ℂ) := by
      have harg1 : -(((2 * k + 1 : ℝ) : ℂ) * (x : ℂ)) = ((-((2 * k + 1 : ℝ) * x) : ℝ) : ℂ) := by
        push_cast; ring
      have harg2 : -(((2 * k + 2 : ℝ) : ℂ) * (x : ℂ)) = ((-((2 * k + 2 : ℝ) * x) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg1, harg2, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub]
      congr 1
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h1sub_nn : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h1sub_le : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    dsimp [F]
    rw [hdiff, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h1sub_nn),
      add_sub_cancel_right]
    calc x ^ (t.re - 1) * (Real.exp (-((2 * k + 1 : ℝ) * x)) * (1 - Real.exp (-x)))
        ≤ x ^ (t.re - 1) * (Real.exp (-((2 * k + 1 : ℝ) * x)) * x) := by gcongr
      _ = (x ^ (t.re - 1) * x ^ (1 : ℝ)) * Real.exp (-((2 * k + 1 : ℝ) * x)) := by
          rw [Real.rpow_one]; ring
      _ = x ^ t.re * Real.exp (-((2 * k + 1 : ℝ) * x)) := by
          rw [← Real.rpow_add hx, sub_add_cancel]
  have hF_sum : Summable fun k : ℕ ↦ ∫ x : ℝ in Set.Ioi (0 : ℝ), ‖F k x‖ := by
    have hbase : Summable fun k : ℕ ↦ (1 / (2 * k + 1 : ℝ)) ^ (t.re + 1) := by
      have h0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (t.re + 1) :=
        Real.summable_one_div_nat_rpow.mpr (by linarith)
      have hcomp : Summable fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (t.re + 1) :=
        h0.comp_injective (fun a b hab ↦ by omega)
      refine hcomp.congr fun k ↦ ?_
      have hpos : (0 : ℝ) ≤ (2 * k + 1 : ℝ) := by positivity
      change (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (t.re + 1) =
        (1 / (2 * (k : ℝ) + 1)) ^ (t.re + 1)
      push_cast
      rw [one_div, one_div, Real.inv_rpow hpos]
    refine (hbase.mul_right (Real.Gamma (t.re + 1))).of_nonneg_of_le
      (fun k ↦ MeasureTheory.integral_nonneg fun x ↦ norm_nonneg _) hF_norm_le
  have hpointwise : ∀ x : ℝ, 0 < x →
      (∑' k : ℕ, F k x) = (x : ℂ) ^ (t - 1) * (1 / (Real.exp x + 1 : ℂ)) := by
    intro x hx
    have hnorm : ‖Complex.exp (-((2 : ℂ) * (x : ℂ)))‖ < 1 := by
      rw [show -((2 : ℂ) * (x : ℂ)) = ((-(2 * x) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      ((x : ℂ) ^ (t - 1) * (Complex.exp (-(x : ℂ)) - Complex.exp (-((2 : ℂ) * (x : ℂ)))))
    have hfun : (fun k : ℕ ↦
        ((x : ℂ) ^ (t - 1) * (Complex.exp (-(x : ℂ)) - Complex.exp (-((2 : ℂ) * (x : ℂ))))) *
          Complex.exp (-((2 : ℂ) * (x : ℂ))) ^ k) = fun k ↦ F k x := by
      funext k
      dsimp [F]
      rw [← Complex.exp_nat_mul, mul_assoc]
      congr 1
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> (push_cast; ring)
    rw [hfun] at hgeom
    rw [hgeom.tsum_eq]
    have hdenom1 : (1 - Complex.exp (-((2 : ℂ) * (x : ℂ)))) ≠ 0 := by
      intro h0
      have h1 : Complex.exp (-((2 : ℂ) * (x : ℂ))) = 1 := by linear_combination -h0
      have := congrArg norm h1
      rw [norm_one] at this; linarith
    have hdenom2 : (Real.exp x + 1 : ℂ) ≠ 0 := by
      rw [show (Real.exp x + 1 : ℂ) = ((Real.exp x + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hexp_inv : Complex.exp (-(x : ℂ)) * (Real.exp x : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (-((2 : ℂ) * (x : ℂ))) =
        Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have halg : (Complex.exp (-(x : ℂ)) - Complex.exp (-((2 : ℂ) * (x : ℂ)))) *
        (1 - Complex.exp (-((2 : ℂ) * (x : ℂ))))⁻¹ = 1 / (Real.exp x + 1 : ℂ) := by
      rw [one_div, ← div_eq_mul_inv, div_eq_iff hdenom1]
      apply mul_right_cancel₀ hdenom2
      rw [mul_assoc, mul_comm (1 - _), ← mul_assoc, inv_mul_cancel₀ hdenom2, one_mul, hexp2]
      linear_combination (1 - Complex.exp (-(x : ℂ))) * hexp_inv
    rw [mul_assoc, halg]
  have hterm_int : ∀ k : ℕ, (∫ x : ℝ in Set.Ioi (0 : ℝ), F k x) =
      Complex.Gamma t * dirichletEtaPairTerm t k := fun k ↦ by
    have h1 := integrableOn_cpow_mul_exp_neg_mul_Ioi ht (r := (2 * k + 1 : ℝ)) (by positivity)
    have h2 := integrableOn_cpow_mul_exp_neg_mul_Ioi ht (r := (2 * k + 2 : ℝ)) (by positivity)
    have hsplit : (∫ x : ℝ in Set.Ioi (0 : ℝ), F k x) =
        (∫ x : ℝ in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (t - 1) * Complex.exp (-(((2 * k + 1 : ℝ) : ℂ) * x))) -
        ∫ x : ℝ in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (t - 1) * Complex.exp (-(((2 * k + 2 : ℝ) : ℂ) * x)) := by
      rw [← MeasureTheory.integral_sub h1 h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp [F]; ring
    rw [hsplit, Complex.integral_cpow_mul_exp_neg_mul_Ioi ht (by positivity : (0 : ℝ) < 2 * k + 1),
      Complex.integral_cpow_mul_exp_neg_mul_Ioi ht (by positivity : (0 : ℝ) < 2 * k + 2),
      dirichletEtaPairTerm_def]
    have hinv1 : (1 / ((2 * k + 1 : ℝ) : ℂ)) ^ t = 1 / (2 * k + 1 : ℂ) ^ t := by
      rw [one_div, Complex.inv_cpow_eq_ite,
        show ((2 * k + 1 : ℝ) : ℂ) = (2 * k + 1 : ℂ) by push_cast; rfl]
      have harg : (2 * k + 1 : ℂ).arg ≠ Real.pi := by
        rw [show (2 * k + 1 : ℂ) = (((2 * k + 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_ne_zero.symm
      simp [harg, one_div]
    have hinv2 : (1 / ((2 * k + 2 : ℝ) : ℂ)) ^ t = 1 / (2 * k + 2 : ℂ) ^ t := by
      rw [one_div, Complex.inv_cpow_eq_ite,
        show ((2 * k + 2 : ℝ) : ℂ) = (2 * k + 2 : ℂ) by push_cast; rfl]
      have harg : (2 * k + 2 : ℂ).arg ≠ Real.pi := by
        rw [show (2 * k + 2 : ℂ) = (((2 * k + 2 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_ne_zero.symm
      simp [harg, one_div]
    rw [hinv1, hinv2]; ring
  have htsum_eq : (∫ x : ℝ in Set.Ioi (0 : ℝ), (x : ℂ) ^ (t - 1) * (1 / (Real.exp x + 1 : ℂ))) =
      Complex.Gamma t * dirichletEta t := by
    have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    have hcongr : (∫ x : ℝ in Set.Ioi (0 : ℝ), (x : ℂ) ^ (t - 1) * (1 / (Real.exp x + 1 : ℂ))) =
        ∫ x : ℝ in Set.Ioi (0 : ℝ), ∑' k : ℕ, F k x :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        (hpointwise x hx).symm
    rw [hcongr, hswap]
    simp_rw [hterm_int]
    rw [tsum_mul_left]
    congr 1
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [tsum_dirichletEtaPairTerm_one, dirichletEta_one]
    · rw [tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta ht ht1,
        dirichletEta_eq_of_ne_one ht1]
  have hGne : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht
  rw [htsum_eq, inv_mul_cancel_left₀ hGne]

/-- Reflection functional equation for the Riemann zeta function: for `t ≠ 1` avoiding the
nonpositive integers, `ζ(t) * π^(-t) * 2^(1 - t) * Γ(t) * cos(t * π / 2) = ζ(1 - t)`. -/
theorem riemannZeta_reflection {t : ℂ} (ht : ∀ n : ℕ, t ≠ -n) (ht1 : t ≠ 1) :
    riemannZeta t * (Real.pi : ℂ) ^ (-t) * (2 : ℂ) ^ (1 - t) * Complex.Gamma t *
        Complex.cos (t * Real.pi / 2) =
      riemannZeta (1 - t) := by
  rw [riemannZeta_one_sub ht ht1]
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-t) = (2 : ℂ) ^ (-t) * (Real.pi : ℂ) ^ (-t) := by
    have h := Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le (-t)
    simpa only [Complex.ofReal_ofNat] using h
  have h2pow : (2 : ℂ) ^ (1 - t) = 2 * (2 : ℂ) ^ (-t) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [h2pi, h2pow, mul_comm t (Real.pi : ℂ)]
  ring

/-- The complex Hurwitz zeta Dirichlet series `ζ(t, a) = ∑' n : ℕ, (n + a)^(-t)`. -/
noncomputable def hurwitzZetaSeries (t : ℂ) (a : ℝ) : ℂ :=
  ∑' n : ℕ, (((n : ℝ) + a : ℝ) : ℂ) ^ (-t)

/-- Definitional expansion of `hurwitzZetaSeries`. -/
theorem hurwitzZetaSeries_def (t : ℂ) (a : ℝ) :
    hurwitzZetaSeries t a = ∑' n : ℕ, (((n : ℝ) + a : ℝ) : ℂ) ^ (-t) := rfl

/-- The real Hurwitz zeta Dirichlet series `ζ(s, a) = ∑' n : ℕ, (n + a)^(-s)`. -/
noncomputable def hurwitzZetaReal (s a : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + a) ^ (-s)

/-- Definitional expansion of `hurwitzZetaReal`. -/
theorem hurwitzZetaReal_def (s a : ℝ) :
    hurwitzZetaReal s a = ∑' n : ℕ, ((n : ℝ) + a) ^ (-s) := rfl

/-- For `1 < t.re`, `ζ(t, 1) = ζ(t)`. -/
theorem hurwitzZetaSeries_one {t : ℂ} (ht : 1 < t.re) :
    hurwitzZetaSeries t 1 = riemannZeta t := by
  rw [hurwitzZetaSeries_def, zeta_eq_tsum_one_div_nat_add_one_cpow ht]
  refine tsum_congr fun n ↦ ?_
  rw [one_div, Complex.cpow_neg]
  push_cast
  rfl

/-- For `1 < t.re`, `ζ(t, 1 / 2) = (2 ^ t - 1) * ζ(t)`. -/
theorem hurwitzZetaSeries_one_half {t : ℂ} (ht : 1 < t.re) :
    hurwitzZetaSeries t (1 / 2) = ((2 : ℂ) ^ t - 1) * riemannZeta t := by
  have hodd := riemannZeta_eq_inv_one_sub_two_neg_pow_mul_tsum_odd ht
  have hmul : (1 - (2 : ℂ) ^ (-t)) * riemannZeta t = ∑' n : ℕ, ((2 * n + 1 : ℂ)) ^ (-t) := by
    rw [hodd, mul_inv_cancel_left₀ (one_sub_two_neg_cpow_ne_zero ht)]
  have hscale : hurwitzZetaSeries t (1 / 2) =
      (2 : ℂ) ^ t * ∑' n : ℕ, ((2 * n + 1 : ℂ)) ^ (-t) := by
    rw [hurwitzZetaSeries_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
    have h2 : ((2 * n + 1 : ℂ)) = (((2 : ℝ) : ℂ) * (((n : ℝ) + 1 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    have h2ne : (2 : ℂ) ^ t ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
    rw [h2, Complex.mul_cpow_ofReal_nonneg zero_le_two hpos.le, Complex.ofReal_ofNat,
      ← mul_assoc, Complex.cpow_neg (2 : ℂ) t, mul_inv_cancel₀ h2ne, one_mul]
  rw [hscale, ← hmul, ← mul_assoc, mul_sub, mul_one, Complex.cpow_neg,
    mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero))]

/-- The Lerch transcendent series `Φ(z, t, v) = ∑' n : ℕ, z^n / (v + n)^t`. -/
noncomputable def lerchPhi (z t v : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / (v + n) ^ t

/-- Definitional expansion of `lerchPhi`. -/
theorem lerchPhi_def (z t v : ℂ) :
    lerchPhi z t v = ∑' n : ℕ, z ^ n / (v + n) ^ t := rfl

private lemma summable_lerchPhi_term {n : ℕ} {z v : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 2 ≤ n)) :
    Summable fun k : ℕ ↦ z ^ k / (v + k) ^ (n : ℂ) := by
  rcases hz with hlt | ⟨heq, hn2⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ + 1)
    let C : ℝ := 1 + ∑ j ∈ range N, ‖(v + (j : ℂ))⁻¹‖ ^ n
    refine ((summable_geometric_of_lt_one (norm_nonneg z) hlt).mul_left C).of_norm_bounded
      fun k ↦ ?_
    rw [Complex.cpow_natCast, div_eq_mul_inv, norm_mul, norm_pow, norm_inv, norm_pow,
      ← inv_pow, ← norm_inv, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg z) k)
    by_cases hk : k < N
    · have hle : ‖(v + (k : ℂ))⁻¹‖ ^ n ≤ ∑ j ∈ range N, ‖(v + (j : ℂ))⁻¹‖ ^ n :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ‖(v + (j : ℂ))⁻¹‖ ^ n)
          (fun _ _ ↦ by positivity) (mem_range.mpr hk)
      dsimp [C]; linarith
    · have hnorm : (1 : ℝ) ≤ ‖v + (k : ℂ)‖ := by
        have htri := norm_sub_norm_le (k : ℂ) (-v)
        rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
        have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hk)
        linarith
      have hsum_nn : 0 ≤ ∑ j ∈ range N, ‖(v + (j : ℂ))⁻¹‖ ^ n :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [norm_inv]
      have h1 : (‖v + (k : ℂ)‖⁻¹) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hnorm)
      dsimp [C]; linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖v‖ + 1)
    have hbase : Summable fun k : ℕ ↦ ((2 : ℝ) ^ n) * (1 / ((k : ℝ) ^ n)) :=
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n)).mul_left ((2 : ℝ) ^ n)
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun k : ℕ ↦ ((2 : ℝ) ^ n) * (1 / ((k : ℝ) ^ n))) hbase ?_
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with k hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_max_le_left hk)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_max_le_right hk)
    have hnorm : (k : ℝ) / 2 ≤ ‖v + (k : ℂ)‖ := by
      have htri := norm_sub_norm_le (k : ℂ) (-v)
      rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at htri
      linarith
    rw [Complex.cpow_natCast, norm_div, norm_pow, heq, one_pow, norm_pow, mul_one_div,
      div_le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hnorm) n) (by positivity),
      one_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    linarith

/-- At `z = 1`, for `1 < t.re` and positive real `v > 0`, `Φ(1, t, v) = ζ(t, v)` with convergent
defining series. -/
theorem lerchPhi_one_eq_hurwitzZetaSeries {t : ℂ} (ht : 1 < t.re) {v : ℝ} (hv : 0 < v) :
    lerchPhi 1 t (v : ℂ) = hurwitzZetaSeries t v := by
  have hsum : Summable fun n : ℕ ↦ (1 : ℂ) ^ n / ((v : ℂ) + n) ^ t := by
    have h0 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + v) ^ t.re := by
      have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ t.re := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr ht)
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / v)
      have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM.le
      refine (h1.mul_left ((M : ℝ) ^ t.re)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have h1_le : (1 : ℝ) ≤ (M : ℝ) * v := by
        have := (div_lt_iff₀ hv).mp hM; linarith
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (show 1 ≤ M by
          by_contra h
          have : M = 0 := by omega
          subst this; simp at hM_pos)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine h0.of_norm_bounded fun n ↦ ?_
    rw [one_pow, norm_div, norm_one,
      show (v : ℂ) + (n : ℂ) = (((n : ℝ) + v : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have hhas : HasSum (fun n : ℕ ↦ (((n : ℝ) + v : ℝ) : ℂ) ^ (-t)) (lerchPhi 1 t (v : ℂ)) := by
    refine hsum.hasSum.congr_fun fun n ↦ ?_
    rw [one_pow, one_div, ← Complex.cpow_neg]
    congr 1; push_cast; ring
  exact hhas.tsum_eq.symm

/-- For `1 < t.re`, `Φ(1, t, 1) = ζ(t)`. -/
theorem lerchPhi_one_one {t : ℂ} (ht : 1 < t.re) :
    lerchPhi 1 t 1 = riemannZeta t := by
  simpa using (lerchPhi_one_eq_hurwitzZetaSeries ht zero_lt_one).trans (hurwitzZetaSeries_one ht)

/-- For `1 < t.re`, `Φ(1, t, 1 / 2) = (2 ^ t - 1) * ζ(t)`. -/
theorem lerchPhi_one_one_half {t : ℂ} (ht : 1 < t.re) :
    lerchPhi 1 t (1 / 2) = ((2 : ℂ) ^ t - 1) * riemannZeta t := by
  have h := (lerchPhi_one_eq_hurwitzZetaSeries ht (by norm_num : (0 : ℝ) < 1 / 2)).trans
    (hurwitzZetaSeries_one_half ht)
  simpa using h

/-- At `t = 1`, for `‖z‖ < 1` and `∀ k : ℕ, v + k ≠ 0`, `Φ(z, 1, v) = ₂F₁(1, v; 1 + v; z) / v`. -/
theorem lerchPhi_one_middle_eq_hypergeometric {z v : ℂ} (hz : ‖z‖ < 1)
    (hv : ∀ k : ℕ, v + k ≠ 0) :
    lerchPhi z 1 v = ordinaryHypergeometric 1 v (1 + v) z / v := by
  have hv0 : v ≠ 0 := by simpa using hv 0
  have hsum : Summable fun k : ℕ ↦ z ^ k / (v + k) ^ (1 : ℂ) := by
    simpa only [Nat.cast_one] using summable_lerchPhi_term (n := 1) (v := v) (Or.inl hz)
  have hhas : HasSum (fun k : ℕ ↦ Hypergeometric.generalizedCoeff ![1, v] ![1 + v] z k)
      (lerchPhi z 1 v * v) := by
    refine (hsum.hasSum.mul_right v).congr_fun fun k ↦ ?_
    have hvec1 : (![1, v] : Fin 2 → ℂ) = oneConsConstVec v 1 := by
      funext i; fin_cases i <;> rfl
    have hvec2 : (![1 + v] : Fin 1 → ℂ) = constVec (1 + v) 1 := by
      funext i; fin_cases i; rfl
    rw [hvec1, hvec2, generalizedCoeff_oneConsConstVec 1 v z k hv, pow_one, Complex.cpow_one]
    field_simp [hv0, hv k]
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_def, hhas.tsum_eq, mul_div_cancel_right₀ _ hv0]

/-- For every integer `n : ℕ`, `v : ℂ` avoiding `-ℕ`, and `z : ℂ` in the convergence domain
`‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 2 ≤ n)`,
`Φ(z, n, v) = v^(-n) * _{n+1}F_n(1, \vec{v}_n; \overrightarrow{1+v}_n; z)`. -/
theorem lerchPhi_nat_eq_generalized (n : ℕ) {z v : ℂ} (hz : ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 2 ≤ n))
    (hv : ∀ k : ℕ, v + k ≠ 0) :
    lerchPhi z (n : ℂ) v =
      v ^ (-(n : ℤ)) * Hypergeometric.generalized (oneConsConstVec v n) (constVec (1 + v) n) z := by
  have hv0 : v ≠ 0 := by simpa using hv 0
  have hvn : v ^ n ≠ 0 := pow_ne_zero n hv0
  have hsum := summable_lerchPhi_term (v := v) hz
  have hhas : HasSum
      (Hypergeometric.generalizedCoeff (oneConsConstVec v n) (constVec (1 + v) n) z)
      (v ^ n * lerchPhi z (n : ℂ) v) := by
    refine (hsum.hasSum.mul_left (v ^ n)).congr_fun fun k ↦ ?_
    rw [generalizedCoeff_oneConsConstVec n v z k hv, Complex.cpow_natCast, div_pow]
    have hvkn : (v + (k : ℂ)) ^ n ≠ 0 := pow_ne_zero n (hv k)
    field_simp [hvn, hvkn]
  rw [Hypergeometric.generalized_def, hhas.tsum_eq, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ hvn]

/-- For every integer `2 ≤ n` and positive real `v > 0`, the hypergeometric series representing
`ζ(n, v)` is summable. -/
theorem summable_hurwitzZetaSeries_nat {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v) :
    Summable (Hypergeometric.generalizedCoeff
      (oneConsConstVec (v : ℂ) n) (constVec (1 + (v : ℂ)) n) 1) := by
  have hv' : ∀ k : ℕ, (v : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase : Summable fun k : ℕ ↦ (v ^ n) * (1 / ((k : ℝ) ^ n)) :=
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n)).mul_left (v ^ n)
  refine hbase.of_norm_bounded_eventually_nat ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [generalizedCoeff_oneConsConstVec n (v : ℂ) 1 k hv', one_pow, mul_one, norm_pow, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hv.le,
    show (v : ℂ) + (k : ℂ) = (((v + k : ℝ)) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_one_div]
  refine div_le_div_of_nonneg_left (pow_nonneg hv.le n) (pow_pos hk_pos n) ?_
  exact pow_le_pow_left₀ hk_pos.le (by linarith) n

/-- For every integer `2 ≤ n` and positive real `v > 0`,
`ζ(n, v) = v^(-n) * _{n+1}F_n(1, \vec{v}_n; \overrightarrow{1+v}_n; 1)`. -/
theorem hurwitzZetaSeries_nat_eq_generalized {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v) :
    hurwitzZetaSeries (n : ℂ) v =
      (v : ℂ) ^ (-(n : ℤ)) *
        Hypergeometric.generalized (oneConsConstVec (v : ℂ) n) (constVec (1 + (v : ℂ)) n) 1 := by
  have hv' : ∀ k : ℕ, (v : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hre : 1 < (n : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < n)
  rw [← lerchPhi_one_eq_hurwitzZetaSeries hre hv,
    lerchPhi_nat_eq_generalized n (Or.inr ⟨norm_one, hn⟩) hv']

/-- For `2 ≤ n`, `ζ(n) = (2^n / (2^n - 1)) * _{n+1}F_n(1, \overrightarrow{1/2}_n;
\overrightarrow{3/2}_n; 1)`. -/
theorem riemannZeta_nat_eq_half_generalized {n : ℕ} (hn : 2 ≤ n) :
    riemannZeta (n : ℂ) =
      ((2 : ℂ) ^ n / ((2 : ℂ) ^ n - 1)) *
        Hypergeometric.generalized (oneConsConstVec (1 / 2 : ℂ) n) (constVec (3 / 2 : ℂ) n) 1 := by
  have hre : 1 < (n : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < n)
  have h1 := hurwitzZetaSeries_one_half hre
  have h2 := hurwitzZetaSeries_nat_eq_generalized hn (by norm_num : (0 : ℝ) < 1 / 2)
  rw [h2, Complex.cpow_natCast] at h1
  have hsub : (2 : ℂ) ^ n - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ one_lt_two (by omega)
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre0
    have hcast : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  have hpow_half : (((1 / 2 : ℝ) : ℂ)) ^ (-(n : ℤ)) = (2 : ℂ) ^ n := by
    rw [zpow_neg, zpow_natCast]
    push_cast
    rw [one_div, inv_pow, inv_inv]
  have h32 : (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hpow_half, h32, h12] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hsub, mul_comm]
  exact h1.symm

/-- For `2 ≤ n`, `ζ(n) = _{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; 1)`. -/
theorem riemannZeta_nat_eq_constOne_generalized {n : ℕ} (hn : 2 ≤ n) :
    riemannZeta (n : ℂ) =
      Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) 1 := by
  have hre : 1 < (n : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < n)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Hypergeometric.generalized_def]
  refine tsum_congr fun k ↦ ?_
  rw [generalizedCoeff_constOne_constTwo, one_pow, Complex.cpow_natCast]

/-- Hypergeometric transformation for `2 ≤ n`:
`_{n+1}F_n(1, \overrightarrow{1/2}_n; \overrightarrow{3/2}_n; 1) =
(1 - 2^(-n)) * _{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; 1)`. -/
theorem generalized_oneHalf_eq_one_sub_two_neg_pow_mul {n : ℕ} (hn : 2 ≤ n) :
    Hypergeometric.generalized (oneConsConstVec (1 / 2 : ℂ) n) (constVec (3 / 2 : ℂ) n) 1 =
      (1 - (2 : ℂ) ^ (-(n : ℤ))) *
        Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) 1 := by
  have h1 := riemannZeta_nat_eq_half_generalized hn
  have h2 := riemannZeta_nat_eq_constOne_generalized hn
  rw [h2] at h1
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hsub : (2 : ℂ) ^ n - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ one_lt_two (by omega)
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre0
    have hcast : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      rw [show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  have hcoeff : 1 - (2 : ℂ) ^ (-(n : ℤ)) = ((2 : ℂ) ^ n - 1) / (2 : ℂ) ^ n := by
    rw [zpow_neg, zpow_natCast]
    field_simp [h2n]
  rw [hcoeff, h1, ← mul_assoc]
  field_simp [h2n, hsub]

end ZetaAndLerch

/-! ### 4. Hypergeometric Polylogarithm and Hypergeometric Zeta -/
section HypergeometricPolylog

/-- The hypergeometric polylogarithm `Li_n^F(t) = t * _{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; t)`. -/
noncomputable def polylogHG (n : ℕ) (t : ℂ) : ℂ :=
  t * Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t

/-- Definitional expansion of `polylogHG`. -/
theorem polylogHG_def (n : ℕ) (t : ℂ) :
    polylogHG n t =
      t * Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t := rfl

/-- The hypergeometric zeta series `ζ^F(n) = _{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; 1)`. -/
noncomputable def zetaHG (n : ℕ) : ℂ :=
  Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) 1

/-- Definitional expansion of `zetaHG`. -/
theorem zetaHG_def (n : ℕ) :
    zetaHG n = Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) 1 := rfl

/-- `polylogHG n 0 = 0` for every `n : ℕ`. -/
@[simp, grind =]
theorem polylogHG_zero (n : ℕ) : polylogHG n 0 = 0 := by
  simp [polylogHG_def]

/-- `polylogHG n 1 = zetaHG n` for every `n : ℕ`. -/
@[simp, grind =]
theorem polylogHG_one (n : ℕ) : polylogHG n 1 = zetaHG n := by
  simp [polylogHG_def, zetaHG_def]

/-- For every `n : ℕ` and `t : ℂ`, `polylogHG n t = Complex.polylog n t`. -/
theorem polylogHG_eq_complexPolylog (n : ℕ) (t : ℂ) :
    polylogHG n t = Complex.polylog (n : ℂ) t := by
  rw [polylogHG_def, Hypergeometric.generalized_def, Complex.polylog_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [generalizedCoeff_constOne_constTwo, Complex.cpow_natCast, mul_div_assoc', ← pow_succ']

/-- On the closed unit disc `‖t‖ ≤ 1` when `2 ≤ n`, `polylogHG n t = Complex.polylog n t` and the
defining series converges absolutely. -/
theorem polylogHG_eq_complexPolylog_of_le {n : ℕ} (hn : 2 ≤ n) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    polylogHG n t = Complex.polylog (n : ℂ) t ∧
      Summable (fun k : ℕ ↦ ‖t * Hypergeometric.generalizedCoeff
        (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) t k‖) := by
  refine ⟨polylogHG_eq_complexPolylog n t, ?_⟩
  have hbase : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ n) := by
    have h0 := Real.summable_one_div_nat_pow.mpr (by omega : 1 < n)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [generalizedCoeff_constOne_constTwo, mul_div_assoc', ← pow_succ', norm_div, norm_pow,
    norm_pow, show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by
      simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg t) ht) (by positivity)

/-- For `2 ≤ n`, `zetaHG n = ζ(n)`. -/
theorem zetaHG_eq_riemannZeta {n : ℕ} (hn : 2 ≤ n) :
    zetaHG n = riemannZeta (n : ℂ) := by
  rw [zetaHG_def, riemannZeta_nat_eq_constOne_generalized hn]

/-- Derivative recurrence for `polylogHG`: for `1 ≤ n` and `‖t‖ < 1`,
`(d/dt) Li_n^F(t) = _nF_{n-1}(\vec{1}_n; \vec{2}_{n-1}; t)`. -/
theorem hasDerivAt_polylogHG {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    HasDerivAt (polylogHG n)
      (Hypergeometric.generalized (constVec (1 : ℂ) n) (constVec (2 : ℂ) (n - 1)) t) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let r : ℝ := (‖t‖ + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have ht_mem : t ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith [norm_nonneg t]
  let g : ℕ → ℂ → ℂ := fun k z ↦ z ^ (k + 1) / ((k + 1 : ℂ) ^ (m + 1))
  let g' : ℕ → ℂ → ℂ := fun k z ↦ z ^ k / ((k + 1 : ℂ) ^ m)
  have hu : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr_pos.le hr_lt
  have hg : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have hd : HasDerivAt (fun x : ℂ ↦ x ^ (k + 1) / ((k + 1 : ℂ) ^ (m + 1)))
        (((k + 1 : ℂ) * z ^ k) / ((k + 1 : ℂ) ^ (m + 1))) z := by
      simpa using (hasDerivAt_pow (k + 1) z).div_const ((k + 1 : ℂ) ^ (m + 1))
    refine hd.congr_deriv ?_
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp [g']
    rw [pow_succ', mul_div_mul_left _ _ hk1]
  have hg' : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → ‖g' k z‖ ≤ r ^ k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp [g']
    rw [norm_div, norm_pow, norm_pow,
      show ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1)]
    have hden : (1 : ℝ) ≤ ((k + 1 : ℝ) ^ m) := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
    exact (div_le_self (by positivity) hden).trans (pow_le_pow_left₀ (norm_nonneg z) hz.le k)
  have hg0 : Summable fun k : ℕ ↦ g k 0 := by simp [g]
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 ht_mem
  have hfun : (fun z ↦ ∑' k : ℕ, g k z) = polylogHG (m + 1) := by
    funext z
    rw [polylogHG_eq_complexPolylog, Complex.polylog_def]
    refine tsum_congr fun k ↦ ?_
    dsimp [g]
    rw [Complex.cpow_natCast]
  have hval : (∑' k : ℕ, g' k t) =
      Hypergeometric.generalized (constVec (1 : ℂ) (m + 1)) (constVec (2 : ℂ) m) t := by
    rw [Hypergeometric.generalized_def]
    refine tsum_congr fun k ↦ ?_
    dsimp [g']
    rw [generalizedCoeff_constOne_constTwo]
  rwa [hfun, hval] at hmain

/-- Away from `t = 0` on the open unit disc `‖t‖ < 1`, for `1 ≤ n`,
`deriv (polylogHG n) t = polylogHG (n - 1) t / t`. -/
theorem deriv_polylogHG {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    deriv (polylogHG n) t = polylogHG (n - 1) t / t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [(hasDerivAt_polylogHG (by omega) ht).deriv, Nat.add_sub_cancel, polylogHG_def,
    mul_div_cancel_left₀ _ ht0]

/-- Real integral recurrence on `|t| < 1`:
`∫ s in 0..t, _{n+1}F_n(\vec{1}_{n+1}; \vec{2}_n; s) =
t * _{n+2}F_{n+1}(\vec{1}_{n+2}; \vec{2}_{n+1}; t)`. -/
theorem integral_generalized_constOne_constTwo (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∫ s in (0 : ℝ)..t,
        Hypergeometric.generalized (constVec (1 : ℝ) (n + 1)) (constVec (2 : ℝ) n) s =
      t * Hypergeometric.generalized (constVec (1 : ℝ) (n + 2)) (constVec (2 : ℝ) (n + 1)) t := by
  let F : ℝ → ℝ := fun x ↦
    x * Hypergeometric.generalized (constVec (1 : ℝ) (n + 2)) (constVec (2 : ℝ) (n + 1)) x
  let f : ℝ → ℝ := fun x ↦
    Hypergeometric.generalized (constVec (1 : ℝ) (n + 1)) (constVec (2 : ℝ) n) x
  have hofReal_F (x : ℝ) : (F x : ℂ) = polylogHG (n + 1) (x : ℂ) := by
    dsimp [F]
    rw [polylogHG_def, Hypergeometric.generalized_def, Hypergeometric.generalized_def,
      Complex.ofReal_mul, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [generalizedCoeff_constOne_constTwo, generalizedCoeff_constOne_constTwo]
    push_cast
    rfl
  have hofReal_f (x : ℝ) :
      (f x : ℂ) = Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) x := by
    dsimp [f]
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [generalizedCoeff_constOne_constTwo, generalizedCoeff_constOne_constTwo]
    push_cast
    rfl
  have hderiv_ball : ∀ x : ℝ, |x| < 1 → HasDerivAt F (f x) x := by
    intro x hx
    have hxc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
    have hd := (hasDerivAt_polylogHG (n := n + 1) (by omega) hxc).comp_ofReal
    have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
    refine (hd_re.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · change F y = (polylogHG (n + 1) (y : ℂ)).re
      rw [← hofReal_F y, Complex.ofReal_re]
    · change (Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n)
        (x : ℂ)).re = f x
      rw [← hofReal_f x, Complex.ofReal_re]
  have hsub : ∀ x ∈ Set.uIcc (0 : ℝ) t, |x| < 1 := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [abs_of_nonneg h0]; exact h1.trans_lt (lt_of_le_of_lt (le_abs_self t) ht)
    · rw [abs_of_nonpos h0]; linarith [neg_le_abs t]
  have hcont : ContinuousOn f (Set.uIcc 0 t) := by
    intro x hx
    have hxc : ‖(x : ℂ)‖ < 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hsub x hx
    have hdiff : DifferentiableOn ℂ (polylogHG (n + 1)) (Metric.ball 0 1) := fun w hw ↦
      (hasDerivAt_polylogHG (n := n + 1) (by omega)
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)).differentiableAt
        |>.differentiableWithinAt
    have hana : AnalyticOnNhd ℂ (polylogHG (n + 1)) (Metric.ball 0 1) :=
      hdiff.analyticOnNhd Metric.isOpen_ball
    have hmem : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hxc
    have hcont_d : ContinuousAt (deriv (polylogHG (n + 1))) (x : ℂ) :=
      (hana.deriv (x : ℂ) hmem).continuousAt
    have hev : deriv (polylogHG (n + 1)) =ᶠ[𝓝 (x : ℂ)]
        fun w : ℂ ↦ Hypergeometric.generalized (constVec (1 : ℂ) (n + 1))
          (constVec (2 : ℂ) n) w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      exact (hasDerivAt_polylogHG (n := n + 1) (by omega)
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)).deriv
    have hcont_c : ContinuousAt (fun y : ℝ ↦
        Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) (y : ℂ)) x :=
      (hcont_d.congr hev).comp Complex.continuous_ofReal.continuousAt
    have hcont_r : ContinuousAt f x := by
      have hre := Complex.continuous_re.continuousAt.comp hcont_c
      refine hre.congr (Eventually.of_forall fun y ↦ ?_)
      change (Hypergeometric.generalized (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n)
        (y : ℂ)).re = f y
      rw [← hofReal_f y, Complex.ofReal_re]
    exact hcont_r.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv_ball x (hsub x hx)) (hcont.intervalIntegrable)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

/-- Reflection identity relating `Complex.polylog n 1` and `Complex.polylog n (-1)` for `2 ≤ n`:
`Li_n(1) = Li_n(-1) / (2^(1 - n) - 1)`. -/
theorem complexPolylog_one_eq_neg_one_div {n : ℕ} (hn : 2 ≤ n) :
    Complex.polylog (n : ℂ) 1 =
      Complex.polylog (n : ℂ) (-1) / ((2 : ℂ) ^ (1 - (n : ℂ)) - 1) := by
  have hre : 1 < (n : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < n)
  have h1 : Complex.polylog (n : ℂ) 1 = riemannZeta (n : ℂ) := by
    rw [Complex.polylog_def, zeta_eq_tsum_one_div_nat_add_one_cpow hre]
    refine tsum_congr fun k ↦ by simp
  have hm1 : Complex.polylog (n : ℂ) (-1) = -dirichletEta (n : ℂ) := by
    have hn1 : (n : ℂ) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
    rw [dirichletEta_eq_of_ne_one hn1,
      ← tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hre,
      Complex.polylog_def, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [dirichletEtaTerm_def, pow_succ', neg_one_mul, neg_div]
  have hden : (2 : ℂ) ^ (1 - (n : ℂ)) - 1 ≠ 0 := by
    intro h0
    have h10 : 1 - (2 : ℂ) ^ (1 - (n : ℂ)) = 0 := by linear_combination -h0
    exact one_sub_two_cpow_ne_zero_of_re_ne_one (by linarith) h10
  have hn1 : (n : ℂ) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
  rw [h1, hm1, dirichletEta_eq_of_ne_one hn1,
    show -((1 - (2 : ℂ) ^ (1 - (n : ℂ))) * riemannZeta (n : ℂ)) =
      ((2 : ℂ) ^ (1 - (n : ℂ)) - 1) * riemannZeta (n : ℂ) by ring,
    mul_div_cancel_left₀ _ hden]

/-- Balance excess of `Li_n^F(t)`: `∑_{k=1}^n 2 - ∑_{k=1}^{n+1} 1 = n - 1`. -/
theorem balanceExcess_polylogHG (n : ℕ) :
    Hypergeometric.balanceExcess (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) = (n : ℂ) - 1 := by
  rw [Hypergeometric.balanceExcess_def]
  simp only [constVec_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The hypergeometric polylogarithm `Li_n^F(t)` is `(n - 1)`-balanced. -/
theorem isKBalanced_polylogHG (n : ℕ) :
    Hypergeometric.IsKBalanced ((n : ℂ) - 1) (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) := by
  rw [Hypergeometric.isKBalanced_iff, balanceExcess_polylogHG]

/-- Saalschützian (`1`-balanced) characterization: `Li_n^F(t)` is balanced iff `n = 2`. -/
theorem isBalanced_polylogHG_iff (n : ℕ) :
    Hypergeometric.IsBalanced (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n) ↔ n = 2 := by
  rw [Hypergeometric.isBalanced_iff, balanceExcess_polylogHG]
  constructor
  · intro h
    have h2 : (n : ℂ) = 2 := by linear_combination h
    exact_mod_cast h2
  · rintro rfl; norm_num

/-- Weight-zero polylogarithm value at `-1`: `Li_0(-1) = -1 / 2`. -/
theorem tauCeti_polylog_zero_neg_one : TauCeti.Polylog.polylog 0 (-1) = -1 / 2 := by
  rw [TauCeti.Polylog.polylog_zero_weight]
  norm_num

/-- Agreement of the Riemann zeta value at `0` with `Li_0(-1) = -1 / 2`. -/
theorem riemannZeta_zero_eq_tauCeti_polylog :
    riemannZeta 0 = TauCeti.Polylog.polylog 0 (-1) := by
  rw [riemannZeta_zero, tauCeti_polylog_zero_neg_one]

end HypergeometricPolylog

/-! ### 5. Appendix Special-Function Identities -/
section AppendixSpecialFunctions

/-- Counterexample showing that the preprint's literal harmonic-number display
`H(n) = ∑_{i=1}^n 1 / n` (constant summand `1 / n` instead of `1 / i`) fails at `n = 2`:
`H(2) = 3 / 2 ≠ 1 = ∑_{i=1}^2 1 / 2`. -/
theorem harmonic_two_ne_sum_const_inv :
    (harmonic 2 : ℝ) ≠ ∑ _i ∈ Finset.Icc 1 2, (1 : ℝ) / 2 := by
  norm_num [harmonic, Finset.sum_range_succ, Finset.sum_Icc_succ_top]

/-- Harmonic numbers via the digamma function: `H(n) = ψ(n + 1) + γ`. -/
theorem harmonic_eq_digamma_add_eulerMascheroni (n : ℕ) :
    (harmonic n : ℝ) = Real.digamma (n + 1) + Real.eulerMascheroniConstant := by
  have h1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := Real.digamma_apply_add_nat h1 n
  rw [Real.digamma_one, add_comm (1 : ℝ) (n : ℝ)] at h
  rw [h, harmonic]
  push_cast
  have hsum : ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ = ∑ k ∈ range n, (1 + (k : ℝ))⁻¹ :=
    sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

/-- Gauss paired-series representation of `Real.polygamma 0` on `(0, ∞)`:
`ψ^(0)(x) = (∑' k : ℕ, (1 / (k + 1) - 1 / (k + x))) - γ`. -/
theorem polygamma_zero_eq_tsum_sub_eulerMascheroni {x : ℝ} (hx : 0 < x) :
    Real.polygamma 0 x =
      (∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + x))) - Real.eulerMascheroniConstant := by
  have hnonpole : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := Complex.digamma_eq_gaussSeries hnonpole
  have hre := congrArg Complex.re hc
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re, Complex.re_tsum (Complex.summable_gaussSeries (x : ℂ))] at hre
  rw [Real.polygamma_zero, hre]
  have hterm : (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((x : ℂ) + k)).re) =
      ∑' k : ℕ, (1 / (k + 1 : ℝ) - 1 / (k + x)) := by
    refine tsum_congr fun k ↦ ?_
    have hcast : 1 / ((k : ℂ) + 1) - 1 / ((x : ℂ) + k) =
        ((1 / (k + 1 : ℝ) - 1 / (k + x) : ℝ) : ℂ) := by
      push_cast
      rw [add_comm (x : ℂ) (k : ℂ)]
    rw [hcast, Complex.ofReal_re]
  rw [hterm]
  ring

/-- Infinite-series representation of harmonic numbers:
`H(n) = ∑' k : ℕ, n / ((k + 1)^2 + (k + 1) * n)`. -/
theorem harmonic_eq_tsum_div (n : ℕ) :
    (harmonic n : ℝ) = ∑' k : ℕ, (n : ℝ) / (((k + 1 : ℝ) ^ 2) + (k + 1 : ℝ) * n) := by
  rw [harmonic_eq_digamma_add_eulerMascheroni]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdig := polygamma_zero_eq_tsum_sub_eulerMascheroni hpos
  rw [Real.polygamma_zero] at hdig
  rw [hdig, sub_add_cancel]
  refine tsum_congr fun k ↦ ?_
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkn : (k : ℝ) + ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [div_sub_div _ _ hk1 hkn]
  congr 1 <;> ring

/-- Hypergeometric representation of the digamma function for `x > 0`:
`ψ(x) = ((x - 1) / x) * ₃F₂(1, 1, x; 2, x + 1; 1) - γ`. -/
theorem digamma_eq_generalized_sub_eulerMascheroni {x : ℝ} (hx : 0 < x) :
    Real.digamma x =
      ((x - 1) / x) * Hypergeometric.generalized ![1, 1, x] ![2, x + 1] 1 -
        Real.eulerMascheroniConstant := by
  have hdig := polygamma_zero_eq_tsum_sub_eulerMascheroni hx
  rw [Real.polygamma_zero] at hdig
  rw [hdig, Hypergeometric.generalized_def, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hxne : ∀ m : ℕ, x + (m : ℝ) ≠ 0 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcoeff : Hypergeometric.generalizedCoeff ![1, 1, x] ![2, x + 1] 1 k =
      x / (((k : ℝ) + 1) * (k + x)) := by
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one, ascPochhammer_eval_two]
    have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpoch := ascPochhammer_eval_succ_div x k hxne
    rw [add_comm (1 : ℝ) x] at hpoch
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkx : (k : ℝ) + x ≠ 0 := by positivity
    have hden : (ascPochhammer ℝ k).eval (x + 1) ≠ 0 := by
      simpa only [add_comm] using ascPochhammer_eval_one_add_ne_zero x k hxne
    rw [hfac]
    calc
      ((k ! : ℝ) * (k ! : ℝ) * (ascPochhammer ℝ k).eval x) /
          ((k ! : ℝ) * (((k + 1 : ℝ) * (k ! : ℝ)) * (ascPochhammer ℝ k).eval (x + 1)))
        = ((ascPochhammer ℝ k).eval x / (ascPochhammer ℝ k).eval (x + 1)) / (k + 1 : ℝ) := by
          field_simp [hkf, hk1, hden]
      _ = (x / (x + k)) / (k + 1 : ℝ) := by rw [hpoch]
      _ = x / (((k : ℝ) + 1) * (k + x)) := by field_simp [hk1, hkx]; ring
  rw [hcoeff]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hkx : (k : ℝ) + x ≠ 0 := by positivity
  field_simp [hx.ne', hk1, hkx]
  ring

/-- Hypergeometric representation of harmonic numbers:
`H(n) = (n / (n + 1)) * ₃F₂(1, 1, n + 1; 2, n + 2; 1)`. -/
theorem harmonic_eq_generalized (n : ℕ) :
    (harmonic n : ℝ) =
      ((n : ℝ) / (n + 1)) *
        Hypergeometric.generalized ![1, 1, (n : ℝ) + 1] ![2, (n : ℝ) + 2] 1 := by
  rw [harmonic_eq_digamma_add_eulerMascheroni,
    digamma_eq_generalized_sub_eulerMascheroni (by positivity : (0 : ℝ) < (n : ℝ) + 1),
    sub_add_cancel]
  have hnum : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  have hvec : (![(2 : ℝ), ((n : ℝ) + 1) + 1] : Fin 2 → ℝ) = ![(2 : ℝ), (n : ℝ) + 2] := by
    funext i; fin_cases i <;> simp; ring
  rw [hnum, hvec]

/-- Infinite-series representation of `Real.polygamma n x` for `1 ≤ n` and `x > 0`:
`ψ^(n)(x) = ∑' k : ℕ, - (n! * (-1)^n / (k + x)^(n + 1))`. -/
theorem polygamma_eq_tsum_neg {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.polygamma n x = ∑' k : ℕ, -((n ! : ℝ) * (-1 : ℝ) ^ n / (k + x) ^ (n + 1)) := by
  rw [← (Real.hasSum_polygamma_of_pos hn hx).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ (-1 : ℝ), add_comm x (k : ℝ)]
  ring

/-- Hypergeometric representation of `Real.polygamma n x` for `1 ≤ n` and `x > 0`:
`ψ^(n)(x) = (n! * (-1)^(n + 1) / x^(n + 1)) *
_{n+2}F_{n+1}(1, \vec{x}_{n+1}; \overrightarrow{1+x}_{n+1}; 1)`. -/
theorem polygamma_eq_generalized {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.polygamma n x =
      ((n ! : ℝ) * (-1 : ℝ) ^ (n + 1) / x ^ (n + 1)) *
        Hypergeometric.generalized (oneConsConstVec x (n + 1)) (constVec (1 + x) (n + 1)) 1 := by
  have hxne : ∀ m : ℕ, x + (m : ℝ) ≠ 0 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← (Real.hasSum_polygamma_of_pos hn hx).tsum_eq, Hypergeometric.generalized_def,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [generalizedCoeff_oneConsConstVec (n + 1) x 1 k hxne, one_pow, mul_one, div_pow]
  have hxp : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx.ne'
  have hxkp : (x + (k : ℝ)) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (hxne k)
  field_simp [hxp, hxkp]

/-- Hurwitz zeta representation of `Real.polygamma n x` for `1 ≤ n` and `x > 0`:
`ψ^(n)(x) = (-1)^(n + 1) * n! * ζ(n + 1, x)`. -/
theorem polygamma_eq_mul_hurwitzZetaReal {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Real.polygamma n x = (-1 : ℝ) ^ (n + 1) * (n ! : ℝ) * hurwitzZetaReal (n + 1 : ℝ) x := by
  rw [← (Real.hasSum_polygamma_of_pos hn hx).tsum_eq, hurwitzZetaReal_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpos : (0 : ℝ) < (k : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.rpow_neg hpos.le,
    show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, add_comm x (k : ℝ), div_eq_mul_inv]

/-- Counterexample showing that swapping the arguments in Eq (122), writing
`ζ(x, n + 1)` instead of `ζ(n + 1, x)`, gives a different value at `n = 1, x = 3`:
`ζ(2, 3) ≠ ζ(3, 2)`. -/
theorem hurwitzZetaReal_two_three_ne_three_two :
    hurwitzZetaReal 2 3 ≠ hurwitzZetaReal 3 2 := by
  have hs2 : Summable fun k : ℕ ↦ ((k : ℝ) + 3) ^ (-(2 : ℝ)) := by
    have h0 := (summable_nat_add_iff 3).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine h0.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
    push_cast
    rfl
  have hs3 : Summable fun k : ℕ ↦ ((k : ℝ) + 2) ^ (-(3 : ℝ)) := by
    have h0 := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
    refine h0.congr fun k ↦ ?_
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
    push_cast
    rfl
  have htele : ∀ a : ℕ, 0 < a →
      HasSum (fun k : ℕ ↦ 1 / ((k + a : ℝ) * (k + a + 1 : ℝ))) (1 / (a : ℝ)) := by
    intro a ha
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
    have hsum : ∀ N : ℕ, ∑ k ∈ range N, 1 / ((k + a : ℝ) * (k + a + 1 : ℝ)) =
        1 / (a : ℝ) - 1 / ((N : ℝ) + a) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        have h1 : (N : ℝ) + a ≠ 0 := by positivity
        have h2 : (N : ℝ) + a + 1 ≠ 0 := by positivity
        push_cast
        field_simp [h1, h2]
        ring
    simp_rw [hsum]
    have ht : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + a)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (a : ℝ)
          tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub ht
  have hlow : (1 / 3 : ℝ) ≤ hurwitzZetaReal 2 3 := by
    have htele3 : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 3) * ((k : ℝ) + 3 + 1))) (1 / 3 : ℝ) := by
      simpa using htele 3 (by omega)
    rw [hurwitzZetaReal_def, ← htele3.tsum_eq]
    refine htele3.summable.tsum_le_tsum (fun k ↦ ?_) hs2
    have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hhigh : hurwitzZetaReal 3 2 ≤ 7 / 24 := by
    rw [hurwitzZetaReal_def, hs3.tsum_eq_zero_add]
    have h0 : (((0 : ℕ) : ℝ) + 2) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
    rw [h0]
    have htele2 : HasSum
        (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / (((k : ℝ) + 2) * ((k : ℝ) + 2 + 1))))
        ((1 / 3 : ℝ) * (1 / 2 : ℝ)) := by
      simpa using (htele 2 (by omega)).mul_left (1 / 3 : ℝ)
    have htail : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 2) ^ (-(3 : ℝ))) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) := by
      have hs3_shift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 2) ^ (-(3 : ℝ)) :=
        (summable_nat_add_iff 1).mpr hs3
      rw [← htele2.tsum_eq]
      refine hs3_shift.tsum_le_tsum (fun k ↦ ?_) htele2.summable
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
      rw [Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← one_div, one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : 0 ≤ (k : ℝ) ^ 2 * ((k : ℝ) + 6) := by positivity
      nlinarith
    linarith
  linarith

/-- Finite-sum trigamma identity for positive integers `1 ≤ x`:
`ψ^(1)(x) = π² / 6 - ∑ k ∈ range (x - 1), 1 / (k + 1)^2`. -/
theorem polygamma_one_nat_eq_pi_sq_div_six_sub_sum {x : ℕ} (hx : 1 ≤ x) :
    Real.polygamma 1 (x : ℝ) =
      Real.pi ^ 2 / 6 - ∑ k ∈ range (x - 1), (1 : ℝ) / ((k + 1 : ℝ) ^ 2) := by
  have h := Real.polygamma_add_nat_of_pos (le_refl 1) zero_lt_one (x - 1)
  rw [Real.polygamma_one_one, show (1 : ℝ) + ((x - 1 : ℕ) : ℝ) = (x : ℝ) by
    exact_mod_cast (by omega : 1 + (x - 1) = x)] at h
  rw [h, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_comm (1 : ℝ) (k : ℝ)]
  norm_num
  ring

/-- Hypergeometric representation of the modified Bessel function `I_n(x)`:
`I_n(x) = (x^n / (Γ(n + 1) * 2^n)) * ₀F₁(; n + 1; x^2 / 4)`. -/
theorem besselI_eq_generalized (n : ℕ) (x : ℝ) :
    Real.besselI n x =
      (x ^ n / (Real.Gamma (n + 1) * 2 ^ n)) *
        Hypergeometric.generalized (Fin.elim0 : Fin 0 → ℝ) ![(n : ℝ) + 1] (x ^ 2 / 4) := by
  rw [← (Real.hasSum_besselI_natCast n x).tsum_eq, Hypergeometric.generalized_def,
    ← tsum_mul_left, Real.Gamma_nat_eq_factorial]
  refine tsum_congr fun j ↦ ?_
  have hpoch : (ascPochhammer ℝ j).eval ((n : ℝ) + 1) * (n ! : ℝ) = ((j + n)! : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih,
        show j + 1 + n = (j + n) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hjnf : ((j + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + n))
  have hpoch_eq : (ascPochhammer ℝ j).eval ((n : ℝ) + 1) = ((j + n)! : ℝ) / (n ! : ℝ) :=
    eq_div_of_mul_eq hnf hpoch
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_zero, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_mul]
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [hpoch_eq, div_pow, div_pow, pow_add, pow_add, pow_mul, h4, ← pow_mul, mul_comm 2 j]
  field_simp [hnf, hjf, hjnf]

/-- Hypergeometric representation of the Cauchy principal-value exponential integral `Ei(x)` for
`x > 0`: `Ei(x) = γ + log x + x * ₂F₂(1, 1; 2, 2; x)`. -/
theorem cauchyExpIntegral_eq_generalized {x : ℝ} (hx : 0 < x) :
    Real.cauchyExpIntegral x =
      Real.eulerMascheroniConstant + Real.log x +
        x * Hypergeometric.generalized ![(1 : ℝ), 1] ![2, 2] x := by
  rw [Real.cauchyExpIntegral_of_ne_zero hx.ne', abs_of_pos hx, Real.expIntegralSeries_apply,
    Hypergeometric.generalized_def, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_eval_one,
    ascPochhammer_eval_two]
  have hfac : ((k + 1)! : ℝ) = (k + 1 : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  rw [pow_succ', hfac]
  push_cast
  field_simp [hkf, hk1]

end AppendixSpecialFunctions

end Papers.arxiv_1207_1126

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, and Aynur
   Gursul, "Analytic Continuation of weighted q-Genocchi numbers and polynomials", arXiv:1204.1996
   (v1), https://arxiv.org/abs/1204.1996 (also Commun. Korean Math. Soc. 28 (2013), no. 3,
   457-462, DOI: 10.4134/CKMS.2013.28.3.457). Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Classical Genocchi Polynomials and Classical Genocchi-Zeta Functions

This module formalizes the classical Genocchi polynomial generating function, the Hurwitz-type
Genocchi-Zeta function $\zeta_G(s, x)$, and the classical Genocchi-Zeta function $\zeta_G(s)$
from Section 3 of Araci, Acikgoz, and Gursul (`arXiv:1204.1996v2`, lines 251–292), together with
the $s = 0$ evaluation of Mathlib's `HurwitzZeta.hurwitzZeta` on $(0, 1]$ and compiling
counterexamples witnessing the normalization discrepancies in the unscaled Eq. (3.3) and at $n = 0$.

## Main declarations

- `Papers.arxiv_1204_1996.genocchi_succ_eq_mul_euler`,
  `Papers.arxiv_1204_1996.aeval_genocchi_eq_two_pow_mul_bernoulli_sub`,
  `Papers.arxiv_1204_1996.hasSum_genocchi_generating`: algebraic bridges between
  `Polynomial.genocchi`, `Polynomial.euler`, and `Polynomial.bernoulli`, and the convergent
  exponential generating series $\sum_{n=0}^\infty G_n(x)\frac{t^n}{n!} = \frac{2t}{e^t + 1} e^{xt}$
  on $\|t\| < \pi$.
- `Papers.arxiv_1204_1996.hurwitzZeta_zero_of_mem_Ioo`,
  `Papers.arxiv_1204_1996.hurwitzZeta_zero_of_mem_Ioc`: exact evaluation
  $\zeta(0, a) = \frac{1}{2} - a$ for $a \in (0, 1]$ via Abel summation of `HurwitzZeta.sinZeta`
  and the Fourier sine series limit `Bernoulli.tendsto_lerchFourierSymmSum`.
- `Papers.arxiv_1204_1996.genocchiHurwitzZeta`, `Papers.arxiv_1204_1996.genocchiHurwitzZeta_def`,
  `Papers.arxiv_1204_1996.genocchiHurwitzZeta_eq_of_ne_one`,
  `Papers.arxiv_1204_1996.genocchiHurwitzZeta_one`,
  `Papers.arxiv_1204_1996.differentiable_genocchiHurwitzZeta`,
  `Papers.arxiv_1204_1996.analyticOnNhd_genocchiHurwitzZeta`,
  `Papers.arxiv_1204_1996.hasSum_genocchiHurwitzZeta_of_one_lt_re`,
  `Papers.arxiv_1204_1996.tendsto_sum_genocchiHurwitzZeta_of_re_pos`,
  `Papers.arxiv_1204_1996.genocchiHurwitzZeta_neg_nat`: entire Hurwitz-type Genocchi-Zeta function,
  Dirichlet series for $\mathrm{Re}(s) > 1$, conditional convergence for $\mathrm{Re}(s) > 0$,
  and negative-integer interpolation $\zeta_G(-n, x) = G_{n+1}(x)/(n+1)$ for all $n \in \mathbb{N}$
  and $x \in (0, 1]$.
- `Papers.arxiv_1204_1996.genocchiZeta`, `Papers.arxiv_1204_1996.genocchiZeta_def`,
  `Papers.arxiv_1204_1996.differentiable_genocchiZeta`,
  `Papers.arxiv_1204_1996.analyticOnNhd_genocchiZeta`,
  `Papers.arxiv_1204_1996.hasSum_genocchiZeta_of_one_lt_re`,
  `Papers.arxiv_1204_1996.genocchiZeta_neg_nat`: repaired entire Genocchi-Zeta function
  $\zeta_G(s) = -2\eta(s)$ and its negative-integer interpolation
  $\zeta_G(-n) = G_{n+1}/(n+1)$ for all $n \ge 1$.
- `Papers.arxiv_1204_1996.neg_dirichletEta_hasSum_of_one_lt_re`,
  `Papers.arxiv_1204_1996.neg_dirichletEta_neg_one_ne_genocchi`,
  `Papers.arxiv_1204_1996.genocchiZeta_zero_ne_genocchi`: compiling counterexamples to the unscaled
  Eq. (3.3) and the $n = 0$ interpolation claim.
- `Papers.arxiv_1204_1996.genocchiHurwitzZeta_zero_half`,
  `Papers.arxiv_1204_1996.genocchiHurwitzZeta_neg_one_half`,
  `Papers.arxiv_1204_1996.genocchiZeta_neg_one`,
  `Papers.arxiv_1204_1996.genocchiZeta_neg_three`: concrete special-value checks.

## Source correspondence

- `main.tex` (`arXiv:1204.1996v2`, Section 3, lines 251–292):
  - Eq. (3.1) (lines 253–258): `genocchi_succ_eq_mul_euler`,
    `aeval_genocchi_eq_two_pow_mul_bernoulli_sub`, `hasSum_genocchi_generating`
  - Eq. (3.2) and unnumbered interpolation display (lines 260–274, 288–291):
    `genocchiHurwitzZeta`, `differentiable_genocchiHurwitzZeta`,
    `analyticOnNhd_genocchiHurwitzZeta`, `hasSum_genocchiHurwitzZeta_of_one_lt_re`,
    `tendsto_sum_genocchiHurwitzZeta_of_re_pos`, `genocchiHurwitzZeta_neg_nat`
  - Eq. (3.3) and unnumbered interpolation display (lines 276–286):
    `genocchiZeta`, `differentiable_genocchiZeta`, `analyticOnNhd_genocchiZeta`,
    `hasSum_genocchiZeta_of_one_lt_re`, `genocchiZeta_neg_nat`,
    `neg_dirichletEta_hasSum_of_one_lt_re`, `neg_dirichletEta_neg_one_ne_genocchi`,
    `genocchiZeta_zero_ne_genocchi`

## Formalization Notes

1. In Eq. (3.2) (line 270), the parameter range is stated as $0 \le x < 1$, whereas at $x = 0$
   the $n = 0$ summand $2(-1)^0/(0 + x)^s$ is undefined for $\mathrm{Re}(s) > 0$; the natural
   domain is $x \in (0, 1]$, where every $(n + x)$ is strictly positive.
2. In Eq. (3.3) (line 278), the prefactor $2$ is omitted: the unscaled series
   $\sum_{n=1}^\infty (-1)^n / n^s = -\eta(s)$ evaluates at $s = -1$ to $-1/4 \ne -1/2 = G_2 / 2$
   (`neg_dirichletEta_neg_one_ne_genocchi`). Restoring the factor $2$ gives
   $\zeta_G(s) = -2\eta(s) = 2\sum_{n=1}^\infty (-1)^n / n^s$.
3. Even with the factor $2$ restored, the interpolation $\zeta_G(-n) = G_{n+1}/(n+1)$ holds for
   $n \ge 1$ (`genocchiZeta_neg_nat`), not at $n = 0$, where $\zeta_G(0) = -1 \ne 1 = G_1 / 1$
   (`genocchiZeta_zero_ne_genocchi`), because the sum starts at $n = 1$ rather than $n = 0$.
-/

public section

namespace Papers.arxiv_1204_1996

open Complex Filter Finset PaperLib.DirichletEta Real Set
open scoped Topology Polynomial

section GenocchiEulerBernoulli

/-- Algebraic bridge between the Genocchi and Euler polynomials in $\mathbb{Q}[X]$:
$G_{n+1}(X) = (n + 1) E_n(X)$ for every $n \in \mathbb{N}$. -/
theorem genocchi_succ_eq_mul_euler (n : ℕ) :
    Polynomial.genocchi (n + 1) = ((n + 1 : ℕ) : ℚ[X]) * Polynomial.euler n := by
  have hseries :
      PowerSeries.genocchiPoly (0 : ℚ) =
        PowerSeries.X * PowerSeries.eulerPoly (0 : ℚ) := by
    have hunit : IsUnit (PowerSeries.exp ℚ + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
        one_add_one_eq_two]
      norm_num
    apply hunit.mul_right_injective
    dsimp only
    rw [PowerSeries.genocchiPoly_zero, PowerSeries.exp_add_one_mul_genocchi ℚ, two_smul,
      ← two_mul, mul_left_comm, PowerSeries.exp_add_one_mul_eulerPoly_zero ℚ, mul_comm]
  apply Polynomial.funext
  intro x
  have hpoly :
      PowerSeries.genocchiPoly x = PowerSeries.X * PowerSeries.eulerPoly x := by
    rw [PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp,
      PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp, ← PowerSeries.genocchiPoly_zero,
      hseries, mul_assoc]
  have hc := congr_arg (PowerSeries.coeff (n + 1)) hpoly
  rw [PowerSeries.coeff_genocchiPoly, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerPoly,
    Polynomial.coe_aeval_eq_eval, smul_eq_mul, smul_eq_mul] at hc
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast]
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsucc_ne : ((n + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hc' := congr_arg (((n + 1).factorial : ℚ) * ·) hc
  rw [← mul_assoc, mul_inv_cancel₀ hsucc_ne, one_mul, hfac, mul_assoc,
    ← mul_assoc (n.factorial : ℚ), mul_inv_cancel₀ hn_ne, one_mul] at hc'
  exact hc'

/-- Evaluation of the $n$-th Genocchi polynomial at $x \in \mathbb{C}$ in terms of Bernoulli
polynomials at $(x + 1) / 2$ and $x / 2$:
$G_n(x) = 2^n \bigl(B_n((x + 1)/2) - B_n(x/2)\bigr)$. -/
theorem aeval_genocchi_eq_two_pow_mul_bernoulli_sub (n : ℕ) (x : ℂ) :
    Polynomial.aeval x (Polynomial.genocchi n) =
      (2 : ℂ) ^ n *
        (Polynomial.aeval ((x + 1) / 2) (Polynomial.bernoulli n) -
          Polynomial.aeval (x / 2) (Polynomial.bernoulli n)) := by
  have hdup : ∀ y : ℂ,
      (2 : ℂ) ^ n *
        (Polynomial.aeval (y / 2) (Polynomial.bernoulli n) +
          Polynomial.aeval ((y + 1) / 2) (Polynomial.bernoulli n)) =
        2 * Polynomial.aeval y (Polynomial.bernoulli n) := by
    have hpoly :
        (Polynomial.C ((2 : ℚ) ^ n)) *
            ((Polynomial.bernoulli n).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) +
              (Polynomial.bernoulli n).comp
                (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + 1))) =
          Polynomial.C (2 : ℚ) * Polynomial.bernoulli n := by
      apply Polynomial.funext
      intro q
      apply FaithfulSMul.algebraMap_injective ℚ ℝ
      have hR := bernoulliFun_duplication n (q : ℝ)
      rw [bernoulliFun_eq_aeval, bernoulliFun_eq_aeval, bernoulliFun_eq_aeval] at hR
      simp only [map_mul, map_add, map_pow, map_ofNat, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
        ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
      have h1 : algebraMap ℚ ℝ (1 / 2 : ℚ) * algebraMap ℚ ℝ q = (q : ℝ) / 2 := by
        rw [map_div₀, map_one, map_ofNat]; simp; ring
      have h2 :
          algebraMap ℚ ℝ (1 / 2 : ℚ) * (algebraMap ℚ ℝ q + algebraMap ℚ ℝ 1) =
            ((q : ℝ) + 1) / 2 := by
        rw [map_div₀, map_one, map_ofNat]; simp; ring
      rw [h1, h2]
      exact hR
    intro y
    have hy := congr_arg (Polynomial.aeval y) hpoly
    simp only [map_mul, map_add, map_pow, map_ofNat, Polynomial.aeval_C, Polynomial.aeval_comp,
      Polynomial.aeval_X, Polynomial.aeval_one] at hy
    have h1 : algebraMap ℚ ℂ (1 / 2 : ℚ) * y = y / 2 := by
      rw [map_div₀, map_one, map_ofNat]; ring
    have h2 : algebraMap ℚ ℂ (1 / 2 : ℚ) * (y + 1) = (y + 1) / 2 := by
      rw [map_div₀, map_one, map_ofNat]; ring
    rw [h1, h2] at hy
    simpa [map_pow, map_ofNat] using hy
  cases n with
  | zero => simp
  | succ m =>
    have hge := congr_arg (Polynomial.aeval x) (genocchi_succ_eq_mul_euler m)
    rw [map_mul, map_natCast, Polynomial.aeval_euler] at hge
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcoeff :
        ((m + 1 : ℕ) : ℂ) * algebraMap ℚ ℂ (2 / (m + 1 : ℚ)) = 2 := by
      rw [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div]
      push_cast
      field_simp [hm1]
    have hx2 : algebraMap ℚ ℂ (1 / 2 : ℚ) * x = x / 2 := by
      rw [map_div₀, map_one, map_ofNat]; ring
    rw [← mul_assoc, hcoeff, hx2] at hge
    have hdx := hdup x
    linear_combination hge - hdx

/-- Convergent complex exponential generating series for the classical Genocchi polynomials on the
open disk $\|t\| < \pi$:
$\sum_{n=0}^\infty G_n(x)\frac{t^n}{n!} = \frac{2t}{e^t + 1} e^{x t}$. -/
theorem hasSum_genocchi_generating (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum
      (fun n : ℕ ↦ Polynomial.aeval x (Polynomial.genocchi n) * (t ^ n / (n.factorial : ℂ)))
      ((2 * t / (Complex.exp t + 1)) * Complex.exp (x * t)) := by
  have he := (hasSum_aeval_euler_mul_pow_div_factorial x ht).mul_left t
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Polynomial.genocchi_zero, map_zero, zero_mul, sub_zero]
  have htarget :
      t * eulerGenKernel x t = (2 * t / (Complex.exp t + 1)) * Complex.exp (x * t) := by
    rw [eulerGenKernel_def]
    ring
  rw [← htarget]
  refine he.congr_fun fun n ↦ ?_
  have hge := congr_arg (Polynomial.aeval x) (genocchi_succ_eq_mul_euler n)
  rw [map_mul, map_natCast] at hge
  rw [hge, Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

end GenocchiEulerBernoulli

section HurwitzZetaAtZero

private lemma unitAddCircle_coe_ne_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (a : UnitAddCircle) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith [ha.1]
  have h1 : (k : ℝ) < 1 := by linarith [ha.2]
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < 1 := by exact_mod_cast h1
  omega

private lemma sin_mul_sum_sin_eq (a : ℝ) (N : ℕ) :
    2 * Real.sin (Real.pi * a) * (∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * a * (k : ℝ))) =
      Real.cos (Real.pi * a) - Real.cos ((2 * (N : ℝ) + 1) * Real.pi * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), mul_add, ih]
    have hstep :
        2 * Real.sin (Real.pi * a) * Real.sin (2 * Real.pi * a * ((N + 1 : ℕ) : ℝ)) =
          Real.cos ((2 * (N : ℝ) + 1) * Real.pi * a) -
            Real.cos ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * a) := by
      have h1 : (2 * (N : ℝ) + 1) * Real.pi * a =
          2 * Real.pi * a * ((N + 1 : ℕ) : ℝ) - Real.pi * a := by push_cast; ring
      have h2 : (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * a =
          2 * Real.pi * a * ((N + 1 : ℕ) : ℝ) + Real.pi * a := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    linarith

private lemma abs_sum_sin_le {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * a * (k : ℝ))| ≤ 1 / Real.sin (Real.pi * a) := by
  have hsin_pos : 0 < Real.sin (Real.pi * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) (by nlinarith [Real.pi_pos, ha.2])
  have hid := sin_mul_sum_sin_eq a N
  have h2pos : 0 < 2 * Real.sin (Real.pi * a) := by positivity
  have hnum : |Real.cos (Real.pi * a) - Real.cos ((2 * (N : ℝ) + 1) * Real.pi * a)| ≤ 2 := by
    calc
      |Real.cos (Real.pi * a) - Real.cos ((2 * (N : ℝ) + 1) * Real.pi * a)|
          ≤ |Real.cos (Real.pi * a)| + |Real.cos ((2 * (N : ℝ) + 1) * Real.pi * a)| :=
            abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hprod :
      (2 * Real.sin (Real.pi * a)) *
          |∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * a * (k : ℝ))| ≤ 2 := by
    rw [← abs_of_pos h2pos, ← abs_mul, hid]
    exact hnum
  rw [le_div_iff₀ hsin_pos]
  linarith

private lemma sum_by_parts_Icc (u v : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (N + 1), u k * v k) =
      (∑ k ∈ Finset.Icc 1 (N + 1), u k) * v (N + 1) +
        ∑ n ∈ Finset.range N,
          (∑ k ∈ Finset.Icc 1 (n + 1), u k) * (v (n + 1) - v (n + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N + 1)), ih, Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 (N + 1))]
    ring

private lemma inv_rpow_sub_inv_rpow_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ) := by
  rw [sub_nonneg, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hσ

private lemma inv_rpow_sub_inv_rpow_le {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have ha0 : 0 < a := by linarith
  have hderiv : ∀ x ∈ Set.Icc a (a + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (-σ)) (-σ * x ^ (-σ - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-σ)) (fun x ↦ -σ * x ^ (-σ - 1))
    (by linarith : a < a + 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  rcases hmvt with ⟨c, ⟨hac, _⟩, hc⟩
  have ha2 : ((n + 2 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
  rw [add_sub_cancel_left, div_one] at hc
  rw [ha2]
  have hdiff : a ^ (-σ) - (a + 1) ^ (-σ) = σ * c ^ (-σ - 1) := by linarith
  rw [hdiff]
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hpow1 : c ^ (-σ - 1) ≤ a ^ (-σ - 1) := by
    rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hc0.le, Real.rpow_neg ha0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _)
      (Real.rpow_le_rpow ha0.le hac.le (by linarith))
  have hpow2 : a ^ (-σ - 1) ≤ a ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  have hpow3 : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha0.le, Real.rpow_natCast,
      one_div]
  have hmul : σ * c ^ (-σ - 1) ≤ 2 * (1 / a ^ 2) := by
    have hle : c ^ (-σ - 1) ≤ 1 / a ^ 2 := hpow3 ▸ hpow1.trans hpow2
    have hnn : 0 ≤ c ^ (-σ - 1) := Real.rpow_nonneg hc0.le _
    nlinarith
  linarith [show 2 * (1 / a ^ 2) = 2 / a ^ 2 by ring]

private lemma sinZeta_ofReal_eq_abel_tsum {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ) =
      ((∑' n : ℕ,
        (∑ k ∈ Finset.Icc 1 (n + 1), Real.sin (2 * Real.pi * a * (k : ℝ))) *
          (((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * a * (k : ℝ))
  let C : ℝ := 1 / Real.sin (Real.pi * a)
  have hsin_pos : 0 < Real.sin (Real.pi * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) (by nlinarith [Real.pi_pos, ha.2])
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hsum_abel : Summable (fun n : ℕ ↦
      S (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ))) := by
    have hp : Summable (fun n : ℕ ↦ (C * 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Summable.mul_left _ ?_
      simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_norm_bounded hp fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_rpow_sub_inv_rpow_nonneg (by linarith) n)]
    have h1 := abs_sum_sin_le ha (n + 1)
    have h2 := inv_rpow_sub_inv_rpow_le hσ1.le hσ2 n
    have hle := mul_le_mul h1 h2 (inv_rpow_sub_inv_rpow_nonneg (by linarith) n) hC_nn
    linarith [show C * (2 / ((n + 1 : ℕ) : ℝ) ^ 2) =
      (C * 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
  have hhas : HasSum (fun n : ℕ ↦ Real.sin (2 * Real.pi * a * (n : ℝ)) / (n : ℂ) ^ (σ : ℂ))
      (HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ)) :=
    HurwitzZeta.hasSum_nat_sinZeta a (by simpa using hσ1)
  have htend1 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N + 1),
        Real.sin (2 * Real.pi * a * (k : ℝ)) * ((k : ℝ) ^ (-σ)))
      Filter.atTop
      (𝓝 ((HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ)).re)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hhas.tendsto_sum_nat
    have hre2 := hre.comp (Filter.tendsto_add_atTop_nat 2)
    refine hre2.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.re_sum, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, Complex.ofReal_zero,
      zero_div, Complex.zero_re, zero_add]
    have hIco : Finset.Ico 1 (N + 2) = Finset.Icc 1 (N + 1) := by ext k; simp; omega
    rw [hIco]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hcast :
        (Real.sin (2 * Real.pi * a * (k : ℝ)) : ℂ) / (k : ℂ) ^ (σ : ℂ) =
          (((Real.sin (2 * Real.pi * a * (k : ℝ)) * (k : ℝ) ^ (-σ) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hk_pos.le, ← Complex.ofReal_div,
        Real.rpow_neg hk_pos.le, div_eq_mul_inv]
    rw [hcast, Complex.ofReal_re]
  have hreal_im : (HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ)).im = 0 := by
    have him := (Complex.continuous_im.tendsto _).comp hhas.tendsto_sum_nat
    have him0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop
        (𝓝 (HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ)).im) := by
      refine him.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        ← Complex.ofReal_div, Complex.ofReal_im]
    exact tendsto_nhds_unique him0 tendsto_const_nhds
  have hbd_tend : Filter.Tendsto (fun N : ℕ ↦ S (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-σ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ C * ((N + 1 : ℕ) : ℝ) ^ (-σ)) (fun N ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_mul_of_nonneg_right (abs_sum_sin_le ha (N + 1))
        (Real.rpow_nonneg (by positivity) _)
    · have h1 : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-σ)) Filter.atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using h1.const_mul C
  have htend2 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N + 1),
        Real.sin (2 * Real.pi * a * (k : ℝ)) * ((k : ℝ) ^ (-σ)))
      Filter.atTop
      (𝓝 (∑' n : ℕ, S (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ)))) := by
    have hsum_t := hbd_tend.add hsum_abel.hasSum.tendsto_sum_nat
    rw [zero_add] at hsum_t
    exact hsum_t.congr fun N ↦ (sum_by_parts_Icc
      (fun k ↦ Real.sin (2 * Real.pi * a * (k : ℝ))) (fun k ↦ (k : ℝ) ^ (-σ)) N).symm
  have hre_eq := tendsto_nhds_unique htend1 htend2
  apply Complex.ext
  · simpa [S] using hre_eq
  · simp [hreal_im]

private lemma sinZeta_one_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.sinZeta (a : UnitAddCircle) 1 = (Real.pi : ℂ) * ((1 / 2 : ℂ) - (a : ℂ)) := by
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * a * (k : ℝ))
  let F : ℕ → ℝ → ℝ := fun n σ ↦ S (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (-σ) - ((n + 2 : ℕ) : ℝ) ^ (-σ))
  let C : ℝ := 1 / Real.sin (Real.pi * a)
  have hsin_pos : 0 < Real.sin (Real.pi * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) (by nlinarith [Real.pi_pos, ha.2])
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hmaj : Summable (fun n : ℕ ↦ (C * 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    refine Summable.mul_left _ ?_
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hbound : ∀ (n : ℕ) (σ : ℝ), σ ∈ Set.Icc (1 : ℝ) 2 →
      ‖F n σ‖ ≤ (C * 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n σ hσ
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_rpow_sub_inv_rpow_nonneg (by linarith [hσ.1]) n)]
    have hle := mul_le_mul (abs_sum_sin_le ha (n + 1)) (inv_rpow_sub_inv_rpow_le hσ.1 hσ.2 n)
      (inv_rpow_sub_inv_rpow_nonneg (by linarith [hσ.1]) n) hC_nn
    linarith [show C * (2 / ((n + 1 : ℕ) : ℝ) ^ 2) =
      (C * 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) by ring]
  have hcontF : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc (1 : ℝ) 2) := by
    intro n
    dsimp only [F]
    have h1 : Continuous (fun σ : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
      (continuous_const.rpow continuous_neg (fun _ ↦ Or.inl (by positivity)))
    have h2 : Continuous (fun σ : ℝ ↦ ((n + 2 : ℕ) : ℝ) ^ (-σ)) :=
      (continuous_const.rpow continuous_neg (fun _ ↦ Or.inl (by positivity)))
    exact (continuous_const.mul (h1.sub h2)).continuousOn
  have hcont_tsum : ContinuousOn (fun σ : ℝ ↦ ∑' n : ℕ, F n σ) (Set.Icc (1 : ℝ) 2) :=
    continuousOn_tsum hcontF hmaj hbound
  have hsin_cont : Continuous (fun σ : ℝ ↦ HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ)) :=
    (HurwitzZeta.differentiableAt_sinZeta (a : UnitAddCircle)).continuous.comp
      Complex.continuous_ofReal
  have htend_lhs :
      Filter.Tendsto (fun σ : ℝ ↦ HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ))
        (𝓝[Set.Ioo (1 : ℝ) 2] 1) (𝓝 (HurwitzZeta.sinZeta (a : UnitAddCircle) 1)) := by
    have h1 := (hsin_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (1 : ℝ) 2))
    rwa [Complex.ofReal_one] at h1
  have htend_rhs :
      Filter.Tendsto (fun σ : ℝ ↦ ((∑' n : ℕ, F n σ : ℝ) : ℂ))
        (𝓝[Set.Ioo (1 : ℝ) 2] 1) (𝓝 ((∑' n : ℕ, F n 1 : ℝ) : ℂ)) := by
    have h1 := (hcont_tsum 1 ⟨le_rfl, one_le_two⟩).mono Set.Ioo_subset_Icc_self
    exact (Complex.continuous_ofReal.tendsto _).comp h1
  have heq_on : Set.EqOn
      (fun σ : ℝ ↦ HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ))
      (fun σ : ℝ ↦ ((∑' n : ℕ, F n σ : ℝ) : ℂ))
      (Set.Ioo (1 : ℝ) 2) :=
    fun σ hσ ↦ sinZeta_ofReal_eq_abel_tsum ha hσ.1 hσ.2.le
  have hne : Filter.NeBot (𝓝[Set.Ioo (1 : ℝ) 2] (1 : ℝ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact ⟨le_rfl, one_le_two⟩
  have hsin1 : HurwitzZeta.sinZeta (a : UnitAddCircle) 1 = ((∑' n : ℕ, F n 1 : ℝ) : ℂ) :=
    tendsto_nhds_unique (htend_lhs.congr' (eventuallyEq_nhdsWithin_of_eqOn heq_on)) htend_rhs
  have hsum_F1 : Summable (fun n : ℕ ↦ F n 1) :=
    Summable.of_norm_bounded hmaj (fun n ↦ hbound n 1 ⟨le_rfl, one_le_two⟩)
  have hbd1 : Filter.Tendsto (fun N : ℕ ↦ S (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-1 : ℝ))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ C * ((N + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) (fun N ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_mul_of_nonneg_right (abs_sum_sin_le ha (N + 1))
        (Real.rpow_nonneg (by positivity) _)
    · have h1 : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) Filter.atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop zero_lt_one).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using h1.const_mul C
  have htend_s1 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N + 1), Real.sin (2 * Real.pi * a * (k : ℝ)) / (k : ℝ))
      Filter.atTop (𝓝 (∑' n : ℕ, F n 1)) := by
    have hsum_t := hbd1.add hsum_F1.hasSum.tendsto_sum_nat
    rw [zero_add] at hsum_t
    refine hsum_t.congr fun N ↦ ?_
    have hbp := sum_by_parts_Icc (fun k ↦ Real.sin (2 * Real.pi * a * (k : ℝ)))
      (fun k ↦ (k : ℝ) ^ (-1 : ℝ)) N
    dsimp only [F, S]
    rw [← hbp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hfr : Int.fract a = a := Int.fract_eq_self.mpr ⟨ha.1.le, ha.2⟩
  have hlerch := Bernoulli.tendsto_lerchFourierSymmSum a
  rw [Real.periodicBernoulli_of_fract_ne_zero 1 (by rw [hfr]; exact ha.1.ne'), hfr,
    bernoulliFun_one] at hlerch
  have hlerch_re := (Complex.continuous_re.tendsto _).comp
    (hlerch.comp (Filter.tendsto_add_atTop_nat 1))
  simp only [Complex.ofReal_re] at hlerch_re
  have hlerch_sin : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N + 1), Real.sin (2 * Real.pi * a * (k : ℝ)) / (k : ℝ))
      Filter.atTop (𝓝 (Real.pi * (1 / 2 - a))) := by
    have hmul := hlerch_re.const_mul (-Real.pi)
    have hlim : -Real.pi * (a - 1 / 2) = Real.pi * (1 / 2 - a) := by ring
    rw [hlim] at hmul
    refine hmul.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Bernoulli.lerchFourierSymmSum_eq_sin_sum, Complex.ofReal_re, mul_neg, neg_mul, neg_neg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * Real.pi * (k : ℝ) * a = 2 * Real.pi * a * (k : ℝ) by ring]
    field_simp [Real.pi_ne_zero]
  have htsum_eq : ∑' n : ℕ, F n 1 = Real.pi * (1 / 2 - a) :=
    tendsto_nhds_unique htend_s1 hlerch_sin
  rw [hsin1, htsum_eq]
  push_cast
  ring

/-- Exact evaluation of the Hurwitz zeta function at $s = 0$ on the open unit interval:
for every $a \in (0, 1)$, $\zeta(0, a) = \frac{1}{2} - a$. -/
theorem hurwitzZeta_zero_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 0 = (1 / 2 : ℂ) - (a : ℂ) := by
  rw [HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZetaEven_apply_zero,
    ite_eq_right (unitAddCircle_coe_ne_zero_of_mem_Ioo ha), zero_add]
  have h1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hodd := HurwitzZeta.hurwitzZetaOdd_one_sub (a : UnitAddCircle) h1
  rw [sub_self, Complex.cpow_neg_one, Complex.Gamma_one, mul_one, mul_one,
    show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, mul_one,
    sinZeta_one_of_mem_Ioo ha] at hodd
  rw [hodd]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Exact evaluation of the Hurwitz zeta function at $s = 0$ on $(0, 1]$:
for every $a \in (0, 1]$, $\zeta(0, a) = \frac{1}{2} - a$. -/
theorem hurwitzZeta_zero_of_mem_Ioc {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) 0 = (1 / 2 : ℂ) - (a : ℂ) := by
  rcases ha.2.eq_or_lt with rfl | hlt
  · have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
    rw [h1, HurwitzZeta.hurwitzZeta_zero, riemannZeta_zero]
    norm_num
  · exact hurwitzZeta_zero_of_mem_Ioo ⟨ha.1, hlt⟩

end HurwitzZetaAtZero

section GenocchiHurwitzZeta

private lemma half_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    x / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma half_add_one_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (x + 1) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma genocchiHurwitzPaired_term_bound {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s‖ ≤
      2 * ‖s‖ / (2 * (k : ℝ) + x) ^ (s.re + 1) := by
  set a : ℝ := 2 * (k : ℝ) + x
  have ha0 : 0 < a := by dsimp [a]; linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  have ha1 : (2 * (k : ℝ) + 1 + x : ℝ) = a + 1 := by dsimp [a]; ring
  rw [ha1]
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hf_deriv : ∀ t ∈ Set.Icc a (a + 1),
      HasDerivAt f (-s * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hns : -s ≠ 0 := neg_ne_zero.mpr (fun h ↦ by simp [h] at hs)
    exact hasDerivAt_ofReal_cpow_const ht0.ne' hns
  have hnorm_deriv : ∀ t ∈ Set.Icc a (a + 1),
      ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ / a ^ (s.re + 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre, Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (norm_nonneg s) (Real.rpow_pos_of_pos ha0 _) ?_
    exact Real.rpow_le_rpow ha0.le ht.1 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t ↦ -s * (t : ℂ) ^ (-s - 1))
    (fun t ht ↦ (hf_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ hnorm_deriv t ht)
    (convex_Icc a (a + 1))
    (Set.left_mem_Icc.mpr (by linarith))
    (Set.right_mem_Icc.mpr (by linarith))
  rw [show ‖(a + 1) - a‖ = 1 by norm_num, mul_one] at hmv
  have hrew :
      2 / (a : ℂ) ^ s - 2 / ((a + 1 : ℝ) : ℂ) ^ s = 2 * (f a - f (a + 1)) := by
    dsimp only [f]
    rw [Complex.cpow_neg, Complex.cpow_neg]
    ring
  rw [hrew, norm_mul, Complex.norm_ofNat, norm_sub_rev]
  calc
    2 * ‖f (a + 1) - f a‖ ≤ 2 * (‖s‖ / a ^ (s.re + 1)) := by gcongr
    _ = 2 * ‖s‖ / a ^ (s.re + 1) := by ring

private lemma summable_genocchiHurwitzPaired_majorant {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (M : ℝ) :
    Summable (fun k : ℕ ↦ 2 * M / (2 * (k : ℝ) + x) ^ (σ₀ + 1)) := by
  have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (σ₀ + 1)) := by
    simpa [one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ₀ + 1))
  have hC : Summable (fun k : ℕ ↦ (2 * |M| / x ^ (σ₀ + 1)) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1))) :=
    hp.mul_left _
  refine Summable.of_norm_bounded hC fun k ↦ ?_
  have hxk_pos : 0 < 2 * (k : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (Real.rpow_pos_of_pos hxk_pos _)]
  have hge : x * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) + x := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [hx.1, hx.2]
  have hx0 : 0 < x := hx.1
  have hpow : x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1) ≤ (2 * (k : ℝ) + x) ^ (σ₀ + 1) := by
    rw [← Real.mul_rpow hx0.le (by positivity)]
    exact Real.rpow_le_rpow (mul_nonneg hx0.le (by positivity)) hge (by linarith)
  have hpos_prod : 0 < x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1) :=
    mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (by positivity) _)
  calc
    2 * |M| / (2 * (k : ℝ) + x) ^ (σ₀ + 1)
        ≤ 2 * |M| / (x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1)) :=
          div_le_div_of_nonneg_left (by positivity) hpos_prod hpow
    _ = 2 * |M| / x ^ (σ₀ + 1) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1)) := by ring

private lemma summable_genocchiHurwitzPaired_of_re_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦
      2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s) :=
  Summable.of_norm_bounded (summable_genocchiHurwitzPaired_majorant hx hs ‖s‖)
    (fun k ↦ genocchiHurwitzPaired_term_bound hx hs k)

private lemma differentiableOn_genocchiHurwitzPaired {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' k : ℕ,
        (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  let σ₀ : ℝ := s₀.re / 2
  let M : ℝ := ‖s₀‖ + 1
  let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ ‖s‖ < M}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs₀V : s₀ ∈ V := ⟨by dsimp [σ₀]; linarith, by dsimp [M]; linarith⟩
  have hdiff_term : ∀ k : ℕ, DifferentiableOn ℂ
      (fun s : ℂ ↦
        2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s) V := by
    intro k
    have h1 : ((2 * (k : ℝ) + x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
    have h2 : ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])
    have hd1 : Differentiable ℂ (fun s : ℂ ↦ 2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s) := by
      simp_rw [Complex.cpow_def_of_ne_zero h1]
      exact (differentiable_const _).div ((differentiable_id.const_mul _).cexp)
        (fun _ ↦ Complex.exp_ne_zero _)
    have hd2 : Differentiable ℂ (fun s : ℂ ↦ 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s) := by
      simp_rw [Complex.cpow_def_of_ne_zero h2]
      exact (differentiable_const _).div ((differentiable_id.const_mul _).cexp)
        (fun _ ↦ Complex.exp_ne_zero _)
    exact (hd1.sub hd2).differentiableOn
  have hbound : ∀ (k : ℕ) (s : ℂ), s ∈ V →
      ‖2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s‖ ≤
        max (2 * M / x ^ (σ₀ + 1)) (2 * M / x ^ (M + 1)) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1)) := by
    intro k s hs
    have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
    have hs_pos : 0 < s.re := hσ₀_pos.trans hs.1
    have hstep := genocchiHurwitzPaired_term_bound hx hs_pos k
    have hxk_pos : 0 < 2 * (k : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hre_le : s.re ≤ M := (Complex.re_le_norm s).trans hs.2.le
    refine hstep.trans ?_
    have hnum : 2 * ‖s‖ ≤ 2 * M := by linarith [hs.2]
    have h1 : 2 * ‖s‖ / (2 * (k : ℝ) + x) ^ (s.re + 1) ≤
        2 * M / (2 * (k : ℝ) + x) ^ (s.re + 1) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hxk_pos _).le
    refine h1.trans ?_
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    rcases le_or_gt 1 (2 * (k : ℝ) + x) with hge1 | hlt1
    · have hpow1 : (2 * (k : ℝ) + x) ^ (σ₀ + 1) ≤ (2 * (k : ℝ) + x) ^ (s.re + 1) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hs.1])
      have hge_x : x * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) + x := by
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [hx.1, hx.2]
      have hx0 : 0 < x := hx.1
      have hpow2 : x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1) ≤ (2 * (k : ℝ) + x) ^ (σ₀ + 1) := by
        rw [← Real.mul_rpow hx0.le (by positivity)]
        exact Real.rpow_le_rpow (mul_nonneg hx0.le (by positivity)) hge_x (by linarith)
      have hpos_prod : 0 < x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1) :=
        mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (by positivity) _)
      have hdiv : 2 * M / (2 * (k : ℝ) + x) ^ (s.re + 1) ≤
          2 * M / x ^ (σ₀ + 1) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1)) := by
        calc
          2 * M / (2 * (k : ℝ) + x) ^ (s.re + 1)
              ≤ 2 * M / (x ^ (σ₀ + 1) * ((k : ℝ) + 1) ^ (σ₀ + 1)) :=
                div_le_div_of_nonneg_left (by positivity) hpos_prod (hpow2.trans hpow1)
          _ = 2 * M / x ^ (σ₀ + 1) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1)) := by ring
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hk0 : k = 0 := by
        by_contra hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        linarith [hx.1]
      subst hk0
      simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow, div_one, mul_one]
      have hx0 : 0 < x := hx.1
      have hpow : x ^ (M + 1) ≤ x ^ (s.re + 1) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx.2 (by linarith)
      have hdiv : 2 * M / x ^ (s.re + 1) ≤ 2 * M / x ^ (M + 1) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx0 _) hpow
      exact hdiv.trans (le_max_right _ _)
  have hmaj : Summable (fun k : ℕ ↦
      max (2 * M / x ^ (σ₀ + 1)) (2 * M / x ^ (M + 1)) * (1 / ((k : ℝ) + 1) ^ (σ₀ + 1))) := by
    refine Summable.mul_left _ ?_
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by dsimp [σ₀]; linarith : 1 < σ₀ + 1))
  have hdiffV := differentiableOn_tsum_of_summable_norm hmaj hdiff_term hV_open hbound
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma two_cpow_mul_hurwitz_sub_eq_paired_of_one_lt_re {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    (2 : ℂ) ^ (1 - s) *
        (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s) =
      ∑' k : ℕ,
        (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s) := by
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (Ioc_subset_Icc_self (half_mem_Ioc hx)) hs
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (Ioc_subset_Icc_self (half_add_one_mem_Ioc hx)) hs
  have hsub := (h1.sub h2).mul_left ((2 : ℂ) ^ (1 - s))
  have hterm : ∀ k : ℕ,
      (2 : ℂ) ^ (1 - s) *
          (1 / ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s -
            1 / ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s) =
        2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s := by
    intro k
    have h2s : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg,
        div_eq_mul_inv]
    have h2pos : (0 : ℝ) ≤ 2 := zero_le_two
    have ha_pos : (0 : ℝ) ≤ (k : ℝ) + x / 2 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hb_pos : (0 : ℝ) ≤ (k : ℝ) + (x + 1) / 2 := by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hmul1 : (2 : ℂ) ^ s * ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s =
        ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s := by
      have hcast1 : ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) = (((k : ℝ) + x / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast1, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg h2pos ha_pos,
        ← Complex.ofReal_mul]
      congr 2; ring
    have hmul2 : (2 : ℂ) ^ s * ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s =
        ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s := by
      have hcast2 : ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) = (((k : ℝ) + (x + 1) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast2, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg h2pos hb_pos,
        ← Complex.ofReal_mul]
      congr 2; ring
    rw [h2s, mul_sub, div_mul_div_comm, div_mul_div_comm, mul_one, hmul1, hmul2]
  exact ((hsub.congr_fun fun k ↦ (hterm k).symm).tsum_eq).symm

/-- The classical Hurwitz-type Genocchi-Zeta function $\zeta_G(s, x)$ for $s \in \mathbb{C}$ and
$x \in \mathbb{R}$, analytically continued across $s = 1$ from
$2^{1 - s}\bigl(\zeta(s, x/2) - \zeta(s, (x+1)/2)\bigr)$ by the convergent paired series at
$s = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def genocchiHurwitzZeta (s : ℂ) (x : ℝ) : ℂ :=
  Function.update
    (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z) *
      (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
        HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z))
    1
    (∑' k : ℕ, (2 / ((2 * k + x : ℝ) : ℂ) - 2 / ((2 * k + 1 + x : ℝ) : ℂ)))
    s

/-- Definitional `Function.update` formula for `genocchiHurwitzZeta`. -/
theorem genocchiHurwitzZeta_def (s : ℂ) (x : ℝ) :
    genocchiHurwitzZeta s x =
      Function.update
        (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z) *
          (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
            HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z))
        1
        (∑' k : ℕ, (2 / ((2 * k + x : ℝ) : ℂ) - 2 / ((2 * k + 1 + x : ℝ) : ℂ)))
        s := by
  rfl

/-- For $s \ne 1$, `genocchiHurwitzZeta s x` equals
$2^{1 - s}\bigl(\zeta(s, x / 2) - \zeta(s, (x + 1) / 2)\bigr)$. -/
theorem genocchiHurwitzZeta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) (x : ℝ) :
    genocchiHurwitzZeta s x =
      (2 : ℂ) ^ (1 - s) *
        (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s) := by
  simp [genocchiHurwitzZeta, hs]

/-- At $s = 1$, `genocchiHurwitzZeta 1 x` equals the paired alternating series
$\sum_{k=0}^\infty \bigl(\frac{2}{2k + x} - \frac{2}{2k + 1 + x}\bigr)$. -/
@[simp, grind =]
theorem genocchiHurwitzZeta_one (x : ℝ) :
    genocchiHurwitzZeta 1 x =
      ∑' k : ℕ, (2 / ((2 * k + x : ℝ) : ℂ) - 2 / ((2 * k + 1 + x : ℝ) : ℂ)) := by
  simp [genocchiHurwitzZeta]

private lemma genocchiHurwitzZeta_eq_paired_of_re_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) :
    genocchiHurwitzZeta s x =
      ∑' k : ℕ,
        (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ s) := by
  let g : ℂ → ℂ := fun z ↦ (2 : ℂ) ^ (1 - z) *
    (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
      HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z)
  let h : ℂ → ℂ := fun z ↦ ∑' k : ℕ,
    (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ z - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ z)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.mul ?_ (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _)
    intro z
    exact ((differentiableAt_id.const_sub (1 : ℂ)).const_cpow (.inl two_ne_zero))
  have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} :=
    hg_diff.differentiableOn.analyticOnNhd hopen
  have hh_an : AnalyticOnNhd ℂ h {z : ℂ | 0 < z.re} :=
    (differentiableOn_genocchiHurwitzPaired hx).analyticOnNhd hopen
  have hev : g =ᶠ[𝓝 (2 : ℂ)] h := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact two_cpow_mul_hurwitz_sub_eq_paired_of_one_lt_re hx hz
  have heq : g s = h s :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hh_an (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [genocchiHurwitzZeta_one]
    refine tsum_congr fun k ↦ ?_
    simp [Complex.cpow_one]
  · rw [genocchiHurwitzZeta_eq_of_ne_one hs1]
    exact heq

/-- For every $x \in (0, 1]$, the Hurwitz-type Genocchi-Zeta function $s \mapsto \zeta_G(s, x)$
is entire (complex differentiable on all of $\mathbb{C}$). -/
theorem differentiable_genocchiHurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    Differentiable ℂ (fun s ↦ genocchiHurwitzZeta s x) := by
  let g : ℂ → ℂ := fun z ↦ (2 : ℂ) ^ (1 - z) *
    (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) z -
      HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) z)
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.mul ?_ (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _)
    intro z
    exact ((differentiableAt_id.const_sub (1 : ℂ)).const_cpow (.inl two_ne_zero))
  have hEq : (fun s ↦ genocchiHurwitzZeta s x) = g := by
    ext s
    rcases eq_or_ne s 1 with rfl | hs1
    · have h1 := genocchiHurwitzZeta_eq_paired_of_re_pos hx (s := 1) (by simp)
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} :=
        hg_diff.differentiableOn.analyticOnNhd hopen
      have hh_an : AnalyticOnNhd ℂ
          (fun z ↦ ∑' k : ℕ,
            (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ z - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ z))
          {z : ℂ | 0 < z.re} :=
        (differentiableOn_genocchiHurwitzPaired hx).analyticOnNhd hopen
      have hev : g =ᶠ[𝓝 (2 : ℂ)]
          (fun z ↦ ∑' k : ℕ,
            (2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ z - 2 / ((2 * (k : ℝ) + 1 + x : ℝ) : ℂ) ^ z)) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
        exact two_cpow_mul_hurwitz_sub_eq_paired_of_one_lt_re hx hz
      have hval := hg_an.eqOn_of_preconnected_of_eventuallyEq hh_an
        (convex_halfSpace_re_gt 0).isPreconnected
        (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})
      exact h1.trans hval.symm
    · exact genocchiHurwitzZeta_eq_of_ne_one hs1 x
  rw [hEq]
  exact hg_diff

/-- For every $x \in (0, 1]$, the Hurwitz-type Genocchi-Zeta function $s \mapsto \zeta_G(s, x)$
is complex analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_genocchiHurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (fun s ↦ genocchiHurwitzZeta s x) Set.univ :=
  (differentiable_genocchiHurwitzZeta hx).differentiableOn.analyticOnNhd isOpen_univ

/-- On the half-plane $\mathrm{Re}(s) > 1$ and for every $x \in (0, 1]$, the alternating
Hurwitz-type Genocchi-Zeta Dirichlet series converges unconditionally to
`genocchiHurwitzZeta s x`:
$\sum_{n=0}^\infty \frac{2(-1)^n}{(n + x)^s} = \zeta_G(s, x)$. -/
theorem hasSum_genocchiHurwitzZeta_of_one_lt_re {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 2 * (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s) (genocchiHurwitzZeta s x) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have h1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (Ioc_subset_Icc_self (half_mem_Ioc hx)) hs
  have h2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (Ioc_subset_Icc_self (half_add_one_mem_Ioc hx)) hs
  have heven : HasSum (fun k : ℕ ↦ 2 * (-1 : ℂ) ^ (2 * k) / (((2 * k : ℕ) + x : ℝ) : ℂ) ^ s)
      ((2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s) := by
    refine (h1.mul_left ((2 : ℂ) ^ (1 - s))).congr_fun fun k ↦ ?_
    have h2s : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg,
        div_eq_mul_inv]
    have ha_pos : (0 : ℝ) ≤ (k : ℝ) + x / 2 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hmul : (2 : ℂ) ^ s * ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) ^ s =
        (((2 * k : ℕ) + x : ℝ) : ℂ) ^ s := by
      have hcast : ((k : ℂ) + ((x / 2 : ℝ) : ℂ)) = (((k : ℝ) + x / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg zero_le_two ha_pos,
        ← Complex.ofReal_mul]
      congr 2; push_cast; ring
    rw [h2s, div_mul_div_comm, mul_one, hmul, pow_mul, neg_one_sq, one_pow, mul_one]
  have hodd :
      HasSum (fun k : ℕ ↦ 2 * (-1 : ℂ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) + x : ℝ) : ℂ) ^ s)
        (-((2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s)) := by
    refine ((h2.mul_left ((2 : ℂ) ^ (1 - s))).neg).congr_fun fun k ↦ ?_
    have h2s : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg,
        div_eq_mul_inv]
    have hb_pos : (0 : ℝ) ≤ (k : ℝ) + (x + 1) / 2 := by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hmul : (2 : ℂ) ^ s * ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) ^ s =
        (((2 * k + 1 : ℕ) + x : ℝ) : ℂ) ^ s := by
      have hcast : ((k : ℂ) + (((x + 1) / 2 : ℝ) : ℂ)) = (((k : ℝ) + (x + 1) / 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg zero_le_two hb_pos,
        ← Complex.ofReal_mul]
      congr 2; push_cast; ring
    rw [h2s, div_mul_div_comm, mul_one, hmul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
      mul_neg_one, neg_div]
  have hval :
      (2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s +
          -((2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s) =
        genocchiHurwitzZeta s x := by
    rw [genocchiHurwitzZeta_eq_of_ne_one hs1]
    ring
  rw [← hval]
  exact HasSum.even_add_odd heven hodd

/-- On the right half-plane $\mathrm{Re}(s) > 0$ and for every $x \in (0, 1]$, the partial sums
of the alternating Hurwitz-type Genocchi-Zeta Dirichlet series converge to
`genocchiHurwitzZeta s x`. -/
theorem tendsto_sum_genocchiHurwitzZeta_of_re_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 2 * (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s)
      Filter.atTop (𝓝 (genocchiHurwitzZeta s x)) := by
  have hpaired := (summable_genocchiHurwitzPaired_of_re_pos hx hs).hasSum.tendsto_sum_nat
  rw [← genocchiHurwitzZeta_eq_paired_of_re_pos hx hs] at hpaired
  have hterm_zero : Filter.Tendsto
      (fun k : ℕ ↦ 2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ 2 / (2 * (k : ℝ) + x) ^ s.re) (fun k ↦ ?_) ?_
    · have hpos : 0 < 2 * (k : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      rw [norm_div, Complex.norm_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    · have hlin : Filter.Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + x) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ x
          (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)
      have hpow : Filter.Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + x) ^ s.re) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hs).comp hlin
      exact tendsto_const_nhds.div_atTop hpow
  have heven_sum : ∀ k : ℕ,
      (∑ n ∈ Finset.range (2 * k), 2 * (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s) =
        ∑ j ∈ Finset.range k,
          (2 / ((2 * (j : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (j : ℝ) + 1 + x : ℝ) : ℂ) ^ s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      have h0 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h0, one_mul]
      rw [h0, h1, mul_one, mul_neg_one, neg_div]
      push_cast
      ring
  have hodd_sum : ∀ k : ℕ,
      (∑ n ∈ Finset.range (2 * k + 1), 2 * (-1 : ℂ) ^ n / ((n + x : ℝ) : ℂ) ^ s) =
        (∑ j ∈ Finset.range k,
          (2 / ((2 * (j : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (j : ℝ) + 1 + x : ℝ) : ℂ) ^ s)) +
        2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s := by
    intro k
    rw [Finset.sum_range_succ, heven_sum k]
    have h0 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [h0, mul_one]
    push_cast
    rfl
  rw [Metric.tendsto_atTop] at hpaired hterm_zero ⊢
  intro ε hε
  rcases hpaired (ε / 2) (half_pos hε) with ⟨K₁, hK₁⟩
  rcases hterm_zero (ε / 2) (half_pos hε) with ⟨K₂, hK₂⟩
  refine ⟨2 * max K₁ K₂, fun N hN ↦ ?_⟩
  have hdiv : max K₁ K₂ ≤ N / 2 := by omega
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have hk : K₁ ≤ k := (le_max_left K₁ K₂).trans (by omega)
    rw [heven_sum k]
    exact (hK₁ k hk).trans (half_lt_self hε)
  · have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans (by omega)
    have hk2 : K₂ ≤ k := (le_max_right K₁ K₂).trans (by omega)
    rw [hodd_sum k, dist_eq_norm, add_sub_right_comm]
    calc
      ‖(∑ j ∈ Finset.range k,
          (2 / ((2 * (j : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (j : ℝ) + 1 + x : ℝ) : ℂ) ^ s) -
          genocchiHurwitzZeta s x) + 2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s‖
          ≤ ‖∑ j ∈ Finset.range k,
              (2 / ((2 * (j : ℝ) + x : ℝ) : ℂ) ^ s - 2 / ((2 * (j : ℝ) + 1 + x : ℝ) : ℂ) ^ s) -
              genocchiHurwitzZeta s x‖ +
            ‖2 / ((2 * (k : ℝ) + x : ℝ) : ℂ) ^ s‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
            have h1 := hK₁ k hk1
            have h2 := hK₂ k hk2
            rw [dist_eq_norm] at h1
            rw [dist_zero_right] at h2
            linarith
      _ = ε := add_halves ε

/-- Negative-integer interpolation for the Hurwitz-type Genocchi-Zeta function: for every
$n \in \mathbb{N}$ (including $n = 0$) and every $x \in (0, 1]$,
$\zeta_G(-n, x) = \frac{G_{n+1}(x)}{n + 1}$. -/
theorem genocchiHurwitzZeta_neg_nat (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    genocchiHurwitzZeta (-(n : ℂ)) x =
      Polynomial.aeval (x : ℂ) (Polynomial.genocchi (n + 1)) / ((n + 1 : ℕ) : ℂ) := by
  have hne : -(n : ℂ) ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (2 : ℂ) ^ (1 - -(n : ℂ)) = (2 : ℂ) ^ (n + 1) := by
    rw [sub_neg_eq_add, add_comm, ← Nat.cast_add_one, Complex.cpow_natCast]
  rw [genocchiHurwitzZeta_eq_of_ne_one hne, hpow, aeval_genocchi_eq_two_pow_mul_bernoulli_sub]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_add, pow_one, Nat.cast_one, div_one]
    rw [hurwitzZeta_zero_of_mem_Ioc (half_mem_Ioc hx),
      hurwitzZeta_zero_of_mem_Ioc (half_add_one_mem_Ioc hx)]
    have hb1 : ∀ z : ℂ, Polynomial.aeval z (Polynomial.bernoulli 1) = z - 1 / 2 := fun z ↦ by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli_one]
      ring
    rw [hb1, hb1]
    push_cast
    ring
  · rw [HurwitzZeta.hurwitzZeta_neg_nat hn (Ioc_subset_Icc_self (half_mem_Ioc hx)),
      HurwitzZeta.hurwitzZeta_neg_nat hn (Ioc_subset_Icc_self (half_add_one_mem_Ioc hx))]
    have heval : ∀ r : ℝ,
        ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval (r : ℂ) =
          Polynomial.aeval (r : ℂ) (Polynomial.bernoulli (n + 1)) := fun r ↦ by
      rw [Polynomial.eval_map_algebraMap]
    rw [heval, heval]
    push_cast
    ring

end GenocchiHurwitzZeta

section ClassicalGenocchiZeta

/-- The repaired classical Genocchi-Zeta function $\zeta_G(s) = -2\eta(s)$, analytically
continuing $2\sum_{n=1}^\infty (-1)^n / n^s$ to an entire function on $\mathbb{C}$. -/
@[nolint defsWithUnderscore]
noncomputable def genocchiZeta (s : ℂ) : ℂ := -2 * dirichletEta s

/-- Definitional formula for `genocchiZeta` in terms of `dirichletEta`. -/
theorem genocchiZeta_def (s : ℂ) : genocchiZeta s = -2 * dirichletEta s := by rfl

/-- The classical Genocchi-Zeta function `genocchiZeta` is entire on $\mathbb{C}$. -/
theorem differentiable_genocchiZeta : Differentiable ℂ genocchiZeta :=
  (differentiable_dirichletEta).const_mul (-2)

/-- The classical Genocchi-Zeta function `genocchiZeta` is complex analytic on all of
$\mathbb{C}$. -/
theorem analyticOnNhd_genocchiZeta : AnalyticOnNhd ℂ genocchiZeta Set.univ :=
  differentiable_genocchiZeta.differentiableOn.analyticOnNhd isOpen_univ

/-- On the half-plane $\mathrm{Re}(s) > 1$, the alternating Dirichlet series
$\sum_{n=1}^\infty \frac{2(-1)^n}{n^s}$ (reindexed over `ℕ` as $n \mapsto n + 1$) converges
unconditionally to `genocchiZeta s`. -/
theorem hasSum_genocchiZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 2 * (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (genocchiZeta s) := by
  have h1 := hasSum_genocchiHurwitzZeta_of_one_lt_re (x := 1) ⟨zero_lt_one, le_rfl⟩ hs
  have hval : -genocchiHurwitzZeta s 1 = genocchiZeta s := by
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [genocchiHurwitzZeta_eq_of_ne_one hs1, genocchiZeta_def, dirichletEta_eq_of_ne_one hs1]
    have hhalf_eq :
        HurwitzZeta.hurwitzZeta (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) s =
          ((2 : ℂ) ^ s - 1) * riemannZeta s := by
      have hsub1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
        (a := 1 / 2) ⟨by norm_num, by norm_num⟩ hs
      have hzeta : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ s) (riemannZeta s) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
        have hs' : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
          simpa using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
        exact hs'.hasSum.congr_fun fun n ↦ by push_cast; rfl
      have hmul : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s)
          ((2 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) s) := by
        refine (hsub1.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun k ↦ ?_
        have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
        have hmul2 : (2 : ℂ) ^ s * ((k : ℂ) + ((1 / 2 : ℝ) : ℂ)) ^ s =
            ((2 * k + 1 : ℕ) : ℂ) ^ s := by
          have hcast : ((k : ℂ) + ((1 / 2 : ℝ) : ℂ)) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg zero_le_two hpos,
            ← Complex.ofReal_mul]
          congr 2; push_cast; ring
        rw [Complex.cpow_neg, inv_mul_eq_div, div_div, mul_comm _ ((2 : ℂ) ^ s), hmul2]
      have heven : HasSum (fun k : ℕ ↦ 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s)
          ((2 : ℂ) ^ (-s) * riemannZeta s) := by
        refine (hzeta.mul_left ((2 : ℂ) ^ (-s))).congr_fun fun k ↦ ?_
        have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        have hmul2 : (2 : ℂ) ^ s * ((k + 1 : ℕ) : ℂ) ^ s = ((2 * k + 2 : ℕ) : ℂ) ^ s := by
          have hcast : ((k + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, ← Complex.ofReal_ofNat, ← Complex.mul_cpow_ofReal_nonneg zero_le_two hpos,
            ← Complex.ofReal_mul]
          congr 2; push_cast; ring
        rw [Complex.cpow_neg, inv_mul_eq_div, div_div, mul_comm _ ((2 : ℂ) ^ s), hmul2]
      have hsplit : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ s)
          ((2 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (((1 : ℝ) / 2 : ℝ) : UnitAddCircle) s +
            (2 : ℂ) ^ (-s) * riemannZeta s) := by
        refine HasSum.even_add_odd ?_ ?_
        · exact hmul
        · exact heven
      have heq := hzeta.unique hsplit
      have h2s_ne : (2 : ℂ) ^ s ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
      have h2ns : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
        rw [Complex.cpow_neg, mul_inv_cancel₀ h2s_ne]
      have hmul' := congr_arg ((2 : ℂ) ^ s * ·) heq
      rw [mul_add, ← mul_assoc, ← mul_assoc, h2ns, one_mul, one_mul] at hmul'
      linear_combination -hmul'
    have h1_eq : (((1 + 1 : ℝ) / 2 : ℝ) : UnitAddCircle) = 0 := by norm_num
    rw [hhalf_eq, h1_eq, HurwitzZeta.hurwitzZeta_zero]
    have h2pow : (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ s = 2 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, sub_add_cancel, Complex.cpow_one]
    have h2mul :
        -((2 : ℂ) ^ (1 - s) * (((2 : ℂ) ^ s - 1) * riemannZeta s - riemannZeta s)) =
          (2 * (2 : ℂ) ^ (1 - s) - (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ s) * riemannZeta s := by ring
    rw [h2mul, h2pow]
    ring
  rw [← hval]
  refine h1.neg.congr_fun fun n ↦ ?_
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, pow_succ]
  ring

/-- Negative-integer interpolation for the repaired classical Genocchi-Zeta function: for every
$n \ge 1$, $\zeta_G(-n) = \frac{G_{n+1}}{n + 1}$. -/
theorem genocchiZeta_neg_nat {n : ℕ} (hn : 1 ≤ n) :
    genocchiZeta (-(n : ℂ)) = (genocchiNumber (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) := by
  rw [genocchiZeta_def, dirichletEta_neg_nat_eq_bernoulli, genocchiNumber_eq_mul_bernoulli,
    bernoulli_eq_bernoulli'_of_ne_one (by omega : n + 1 ≠ 1)]
  push_cast
  ring

/-- On $\mathrm{Re}(s) > 1$, $-\eta(s)$ is the sum of the unscaled alternating Dirichlet series
$\sum_{n=1}^\infty \frac{(-1)^n}{n^s}$. -/
theorem neg_dirichletEta_hasSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (-dirichletEta s) := by
  have h := (hasSum_genocchiZeta_of_one_lt_re hs).mul_left (1 / 2 : ℂ)
  rw [genocchiZeta_def] at h
  have hval : (1 / 2 : ℂ) * (-2 * dirichletEta s) = -dirichletEta s := by ring
  rw [hval] at h
  refine h.congr_fun fun n ↦ ?_
  ring

/-- Counterexample to the unscaled negative-integer interpolation at $n = 1$:
$-\eta(-1) = -1 / 4 \ne -1 / 2 = G_2 / 2$. -/
theorem neg_dirichletEta_neg_one_ne_genocchi :
    -dirichletEta (-1) ≠ (genocchiNumber 2 : ℂ) / 2 := by
  rw [neg_dirichletEta_neg_one, genocchiNumber_two]
  norm_num

/-- Counterexample to the $n = 0$ interpolation claim even for the rescaled function
$\zeta_G(s) = -2\eta(s)$: $\zeta_G(0) = -1 \ne 1 = G_1 / 1$. -/
theorem genocchiZeta_zero_ne_genocchi :
    genocchiZeta 0 ≠ (genocchiNumber 1 : ℂ) / 1 := by
  rw [genocchiZeta_def, dirichletEta_zero, genocchiNumber_one]
  norm_num

/-- Concrete special-value evaluation $\zeta_G(0, 1 / 2) = 1$. -/
theorem genocchiHurwitzZeta_zero_half : genocchiHurwitzZeta 0 (1 / 2 : ℝ) = 1 := by
  have h := genocchiHurwitzZeta_neg_nat 0 (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_zero, neg_zero, zero_add, Polynomial.genocchi_one, map_one, Nat.cast_one,
    div_one] at h
  exact h

/-- Concrete special-value evaluation $\zeta_G(-1, 1 / 2) = 0$. -/
theorem genocchiHurwitzZeta_neg_one_half : genocchiHurwitzZeta (-1) (1 / 2 : ℝ) = 0 := by
  have h := genocchiHurwitzZeta_neg_nat 1 (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_one, one_add_one_eq_two, Polynomial.genocchi_two, map_sub, map_mul,
    map_ofNat, Polynomial.aeval_X, map_one] at h
  rw [h]
  norm_num

/-- Concrete special-value evaluation $\zeta_G(-1) = -1 / 2$. -/
theorem genocchiZeta_neg_one : genocchiZeta (-1) = -1 / 2 := by
  have h := genocchiZeta_neg_nat (n := 1) le_rfl
  simp only [Nat.cast_one, one_add_one_eq_two, genocchiNumber_two, Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- Concrete special-value evaluation $\zeta_G(-3) = 1 / 4$. -/
theorem genocchiZeta_neg_three : genocchiZeta (-3) = 1 / 4 := by
  have h := genocchiZeta_neg_nat (n := 3) (by decide)
  rw [show (-(3 : ℕ) : ℂ) = -3 by norm_num, show (3 + 1 : ℕ) = 4 by rfl,
    genocchiNumber_four] at h
  rw [h]
  norm_num

end ClassicalGenocchiZeta

end Papers.arxiv_1204_1996

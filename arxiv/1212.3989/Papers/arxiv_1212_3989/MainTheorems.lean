module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Jolany, M. R. Darafsheh, R. Eizadi
   Alikelaye, "Generalizations of Poly-Bernoulli numbers and polynomials", arXiv:1212.3989,
   https://arxiv.org/abs/1212.3989. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1212_3989.GeneratingSeries
public import Papers.arxiv_1212_3989.PolyBernoulliPrelim

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Recurrence, Derivative, Integral, and Euler-Bridge Identities (Section 2)

This module formalizes all main theorems and corollaries from Section 2 of Hassan Jolany,
M. R. Darafsheh, and R. Eizadi Alikelaye, *Generalizations of poly-Bernoulli numbers and
polynomials* (`arXiv:1212.3989`), together with verified counterexamples on positive real
parameters for the three printed statement typos in Section 2:

* **Theorem 1** (`thm1_genPolyBernoulliNum_eq_polyBernoulliFun`, `thm1_genPolyBernoulliNum_eq_sum`,
  `thm1_genPolyBernoulliFun_eq_sum`, `thm1_genPolyBernoulliFun_add_one`,
  `thm1_polyBernoulliFun_eq_genPolyBernoulliNum`, `thm1_genPolyBernoulliFun_eq_polyBernoulliFun`):
  reduction of $B_n^{(k)}(a, b)$ and $B_n^{(k)}(x, a, b, c)$ to $B_n^{(k)}(t)$, single-sum
  binomial expansions, parameter translation $B_n^{(k)}(x + 1, a, b, c) =
  B_n^{(k)}(x, ac, b/c, c)$, and specialization $B_n^{(k)}(t) = B_n^{(k)}(e^{t+1}, e^{-t})$;
* **Theorem 2** (`thm2_genPolyBernoulliFun_add`, `thm2_genPolyBernoulliFun_add_symm`,
  `thm2_hasSum_genPolyBernoulliFun_add`, `thm2_tsum_genPolyBernoulliFun_add`): symmetric Appell
  addition formulas for $B_n^{(k)}(x + y, a, b, c)$;
* **Theorem 3** (`thm3_genPolyBernoulliFun_eq_sum`, `thm3_genPolyBernoulliFun_eq_double_sum`):
  single-sum and double-sum expansions of $B_n^{(k)}(x, a, b, c)$;
* **Theorem 4** (`hasDerivAt_genPolyBernoulliFun`, `deriv_genPolyBernoulliFun`,
  `thm4_iteratedDeriv_genPolyBernoulliFun_descFactorial`, `thm4_iteratedDeriv_genPolyBernoulliFun`,
  `thm4_integral_genPolyBernoulliFun`): higher $x$-derivatives and definite integrals of
  $B_n^{(k)}(x, a, b, c)$;
* **Theorem 5** (`thm5_genPolyBernoulliFun_add_eq_sum`) and **Corollary 1**
  (`cor1_bernoulliFun_eq_sum`): convolution identity expressing $B_n^{(k_1)}(x + y, 1, b, b)$ in
  terms of $B_k^{(k_1)}(y, 1, b, b) + B_k^{(k_1)}(y + 1, 1, b, b)$ and $E_{n-k}(x, 1, b, b)$,
  and its specialization to classical Bernoulli and Euler polynomials.

## Main declarations

* `Papers.arxiv_1212_3989.thm1_genPolyBernoulliNum_eq_polyBernoulliFun`: Equation `(11)`.
* `Papers.arxiv_1212_3989.thm1_genPolyBernoulliNum_eq_sum`: Repaired Equation `(12)`.
* `Papers.arxiv_1212_3989.thm1_genPolyBernoulliFun_eq_sum`: Equation `(13)`.
* `Papers.arxiv_1212_3989.thm1_genPolyBernoulliFun_add_one`: Equation `(14)`.
* `Papers.arxiv_1212_3989.thm1_polyBernoulliFun_eq_genPolyBernoulliNum`: Equation `(15)`.
* `Papers.arxiv_1212_3989.thm1_genPolyBernoulliFun_eq_polyBernoulliFun`: Equation `(16)`.
* `Papers.arxiv_1212_3989.thm2_genPolyBernoulliFun_add`,
  `Papers.arxiv_1212_3989.thm2_genPolyBernoulliFun_add_symm`,
  `Papers.arxiv_1212_3989.thm2_tsum_genPolyBernoulliFun_add`: Theorem 2, Equation `(17)`.
* `Papers.arxiv_1212_3989.thm3_genPolyBernoulliFun_eq_sum`: Equation `(18)`.
* `Papers.arxiv_1212_3989.thm3_genPolyBernoulliFun_eq_double_sum`: Repaired Equation `(19)`.
* `Papers.arxiv_1212_3989.thm4_iteratedDeriv_genPolyBernoulliFun`,
  `Papers.arxiv_1212_3989.thm4_integral_genPolyBernoulliFun`: Theorem 4, Equations `(20)`--`(21)`.
* `Papers.arxiv_1212_3989.thm5_genPolyBernoulliFun_add_eq_sum`: Repaired Theorem 5.
* `Papers.arxiv_1212_3989.cor1_bernoulliFun_eq_sum`: Corollary 1.
* `Papers.arxiv_1212_3989.erratum1_printed_eq12_false`,
  `Papers.arxiv_1212_3989.erratum2_printed_eq19_false`,
  `Papers.arxiv_1212_3989.erratum3_printed_thm5_false`: compiling counterexamples on positive
  real parameters for the three printed statement discrepancies in Section 2.

## Source correspondence

* `main.tex` (`arXiv:1212.3989`), Section 2:
  * Theorem 1, Equations `(11)`--`(16)` (lines 220--249):
    `thm1_genPolyBernoulliNum_eq_polyBernoulliFun`, `thm1_genPolyBernoulliNum_eq_sum`,
    `thm1_genPolyBernoulliFun_eq_sum`, `thm1_genPolyBernoulliFun_add_one`,
    `thm1_polyBernoulliFun_eq_genPolyBernoulliNum`, `thm1_genPolyBernoulliFun_eq_polyBernoulliFun`.
  * Theorem 2, Equation `(17)` (lines 353--371): `thm2_genPolyBernoulliFun_add`,
    `thm2_genPolyBernoulliFun_add_symm`, `thm2_hasSum_genPolyBernoulliFun_add`,
    `thm2_tsum_genPolyBernoulliFun_add`.
  * Theorem 3, Equations `(18)`--`(19)` (lines 399--421): `thm3_genPolyBernoulliFun_eq_sum`,
    `thm3_genPolyBernoulliFun_eq_double_sum`.
  * Theorem 4, Equations `(20)`--`(21)` (lines 445--458):
    `thm4_iteratedDeriv_genPolyBernoulliFun_descFactorial`,
    `thm4_iteratedDeriv_genPolyBernoulliFun`, `thm4_integral_genPolyBernoulliFun`.
  * Theorem 5 (lines 468--475): `thm5_genPolyBernoulliFun_add_eq_sum`.
  * Corollary 1 (lines 544--550): `cor1_bernoulliFun_eq_sum`.

## Formalization Notes

1. In Theorem 1, Equation `(12)` (lines 227--233), the printed sum runs over $1 \le i \le j$ and
   writes $B_j^{(k)}$ inside the summand, whereas the paper's own proof (lines 284--288)
   establishes the sum over $0 \le i \le j$ with $B_i^{(k)}$ (disproved as printed at
   $(k, j, a, b) = (1, 1, e, e^2)$ in `erratum1_printed_eq12_false` and proved as repaired in
   `thm1_genPolyBernoulliNum_eq_sum`).
2. In Theorem 3, Equation `(19)` (lines 411--420), the final factor is printed as $x^{n-k}$
   (using the poly-Bernoulli order $k$) instead of $x^{n-l}$ (using the outer summation index $l$;
   disproved as printed at $(k, n, x, a, b, c) = (1, 2, 2, e, e^2, e)$ in
   `erratum2_printed_eq19_false` and proved as repaired in
   `thm3_genPolyBernoulliFun_eq_double_sum`).
3. In Theorem 5 (lines 468--475, and line 542), the bracketed factor inside the sum is printed as
   $[B_n^{(k_1)}(y, 1, b, b) + B_n^{(k_1)}(y + 1, 1, b, b)]$ instead of
   $[B_k^{(k_1)}(y, 1, b, b) + B_k^{(k_1)}(y + 1, 1, b, b)]$ as derived in lines 511--536 of the
   paper's own proof and used in Corollary 1 (disproved as printed at $(k_1, n, x, y, b) =
   (1, 1, 0, 0, e)$ in `erratum3_printed_thm5_false` and proved as repaired in
   `thm5_genPolyBernoulliFun_add_eq_sum`).
-/

public section

namespace Papers.arxiv_1212_3989

open Finset Nat PowerSeries
open scoped Polynomial Real

/-! ### Private Algebraic and Power-Series Helpers -/

private lemma log_add_log_ne_zero_main {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1) :
    Real.log a + Real.log b ≠ 0 := by
  rw [← Real.log_mul ha.ne' hb.ne']
  exact Real.log_ne_zero_of_pos_of_ne_one (mul_pos ha hb) hab1

private lemma map_rescale_main {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (g : PowerSeries R) :
    PowerSeries.map f (PowerSeries.rescale a g) =
      PowerSeries.rescale (f a) (PowerSeries.map f g) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]

private lemma coeff_rescale_exp_mul (α : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (PowerSeries.rescale α (PowerSeries.exp ℝ) * F) =
      ∑ l ∈ range (n + 1),
        (n.choose l : ℝ) * α ^ (n - l) * ((l.factorial : ℝ) * PowerSeries.coeff l F) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  simp only [Nat.succ_sub_one, Nat.sub_sub_self hln]
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast]
  have hrat : (((1 / ((n - l).factorial : ℚ) : ℚ) : ℝ)) = 1 / ((n - l).factorial : ℝ) := by
    push_cast; rfl
  rw [hrat]
  have hnat : n.choose l * l.factorial * (n - l).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hln
  have hq : ((n.choose l : ℕ) : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hnat
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  rw [← hq]
  field_simp [hl0, hnl0]

private lemma map_eval_genPolyBernoulliSeries (k : ℤ) (x a b c : ℝ) :
    PowerSeries.map (Polynomial.evalRingHom x) (genPolyBernoulliSeries k a b c) =
      PowerSeries.rescale (x * Real.log c - Real.log b) (PowerSeries.exp ℝ) *
        PowerSeries.rescale (Real.log a + Real.log b)
          ((PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℝ)) := by
  rw [genPolyBernoulliSeries_def, map_mul, map_rescale_main, map_rescale_main]
  have hexp : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.exp ℝ[X]) =
      PowerSeries.exp ℝ := by
    ext m; simp [PowerSeries.coeff_exp]
  have hevx : (Polynomial.evalRingHom x)
      (Polynomial.C (Real.log c) * Polynomial.X - Polynomial.C (Real.log b)) =
      x * Real.log c - Real.log b := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_comm x (Real.log c)]
  have hevab : (Polynomial.evalRingHom x) (Polynomial.C (Real.log a + Real.log b)) =
      Real.log a + Real.log b := by
    simp
  have hmap : PowerSeries.map (Polynomial.evalRingHom x)
      ((PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℝ[X])) =
      (PowerSeries.intPolyBernoulliSeries k).map (algebraMap ℚ ℝ) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact DFunLike.congr_fun
      (Subsingleton.elim ((Polynomial.evalRingHom x).comp (algebraMap ℚ ℝ[X])) (algebraMap ℚ ℝ)) _
  rw [hexp, hevx, hevab, hmap]

private lemma map_eval_genPolyBernoulliSeries_add (k : ℤ) (x y a b c : ℝ) :
    PowerSeries.map (Polynomial.evalRingHom (x + y)) (genPolyBernoulliSeries k a b c) =
      PowerSeries.rescale (y * Real.log c) (PowerSeries.exp ℝ) *
        PowerSeries.map (Polynomial.evalRingHom x) (genPolyBernoulliSeries k a b c) := by
  rw [map_eval_genPolyBernoulliSeries k (x + y) a b c,
    map_eval_genPolyBernoulliSeries k x a b c]
  have hadd : (x + y) * Real.log c - Real.log b =
      y * Real.log c + (x * Real.log c - Real.log b) := by
    ring
  rw [hadd, ← PowerSeries.exp_mul_exp_eq_exp_add, mul_assoc]

private lemma genEulerFun_one_same_add_one (m : ℕ) (x b : ℝ) :
    genEulerFun m (x + 1) 1 b b =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (Real.log b) ^ (m - j) * genEulerFun j x 1 b b := by
  have hser : PowerSeries.map (Polynomial.evalRingHom (x + 1)) (genEulerSeries 1 b b) =
      PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) *
        PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries 1 b b) := by
    have hu : IsUnit (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) + 1) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, one_add_one_eq_two]
      exact (by norm_num : IsUnit (2 : ℝ))
    apply hu.mul_right_injective
    have h1 := congrArg (PowerSeries.map (Polynomial.evalRingHom (x + 1)))
      (exp_add_one_mul_genEulerSeries 1 b b)
    have h2 := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
      (exp_add_one_mul_genEulerSeries 1 b b)
    simp only [map_mul, map_add, map_one, map_ofNat, map_rescale_main,
      Real.log_one, sub_zero] at h1 h2
    have hev1 : (Polynomial.evalRingHom (x + 1)) (Polynomial.C (Real.log b)) = Real.log b :=
      Polynomial.eval_C
    have hev0 : (Polynomial.evalRingHom x) (Polynomial.C (Real.log b)) = Real.log b :=
      Polynomial.eval_C
    have hevx1 : (Polynomial.evalRingHom (x + 1))
        (Polynomial.C (Real.log b) * Polynomial.X - Polynomial.C 0) =
        Real.log b + (x * Real.log b) := by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero]
      ring
    have hevx0 : (Polynomial.evalRingHom x)
        (Polynomial.C (Real.log b) * Polynomial.X - Polynomial.C 0) =
        x * Real.log b := by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_zero]
      ring
    have hmap1 : PowerSeries.map (Polynomial.evalRingHom (x + 1)) (PowerSeries.exp ℝ[X]) =
        PowerSeries.exp ℝ := by
      ext j; simp [PowerSeries.coeff_exp]
    have hmap0 : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.exp ℝ[X]) =
        PowerSeries.exp ℝ := by
      ext j; simp [PowerSeries.coeff_exp]
    rw [hev1, hevx1, hmap1, ← PowerSeries.exp_mul_exp_eq_exp_add] at h1
    rw [hev0, hevx0, hmap0] at h2
    dsimp only at h1 h2 ⊢
    calc (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) + 1) *
          PowerSeries.map (Polynomial.evalRingHom (x + 1)) (genEulerSeries 1 b b)
        = 2 * (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) *
            PowerSeries.rescale (x * Real.log b) (PowerSeries.exp ℝ)) := h1
      _ = PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) *
            (2 * PowerSeries.rescale (x * Real.log b) (PowerSeries.exp ℝ)) := by ring
      _ = PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) *
            ((PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) + 1) *
              PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries 1 b b)) := by rw [← h2]
      _ = (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) + 1) *
            (PowerSeries.rescale (Real.log b) (PowerSeries.exp ℝ) *
              PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries 1 b b)) := by ring
  have hc := coeff_rescale_exp_mul (Real.log b)
    (PowerSeries.map (Polynomial.evalRingHom x) (genEulerSeries 1 b b)) m
  rw [← hser] at hc
  have hlhs : (m.factorial : ℝ) *
      PowerSeries.coeff m (PowerSeries.map (Polynomial.evalRingHom (x + 1))
        (genEulerSeries 1 b b)) = genEulerFun m (x + 1) 1 b b := by
    rw [PowerSeries.coeff_map, genEulerFun_def, genEulerPoly_def, Polynomial.eval_smul,
      smul_eq_mul]
    rfl
  rw [hlhs] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_map, genEulerFun_def, genEulerPoly_def, Polynomial.eval_smul, smul_eq_mul]
  rfl

/-! ### Theorem 1: Reductions and Parameter Shifts (Equations `(11)`--`(16)`) -/

/-- Theorem 1, Equation `(11)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and positive
$a, b \in \mathbb{R}$ with $ab \ne 1$,
$B_n^{(k)}(a, b) = B_n^{(k)}\left(\frac{-\ln b}{\ln a + \ln b}\right) (\ln a + \ln b)^n$. -/
theorem thm1_genPolyBernoulliNum_eq_polyBernoulliFun
    (k : ℤ) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1) :
    genPolyBernoulliNum k n a b =
      polyBernoulliFun k n (-Real.log b / (Real.log a + Real.log b)) *
        (Real.log a + Real.log b) ^ n := by
  have hlog : Real.log a + Real.log b ≠ 0 := log_add_log_ne_zero_main ha hb hab1
  rw [genPolyBernoulliNum_eq_sum, polyBernoulliFun_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow : (Real.log a + Real.log b) ^ n =
      (Real.log a + Real.log b) ^ m * (Real.log a + Real.log b) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hp_ne : (Real.log a + Real.log b) ^ (n - m) ≠ 0 := pow_ne_zero (n - m) hlog
  rw [div_pow, hpow]
  field_simp [hp_ne]

/-- Theorem 1, Equation `(12)` (repaired): for every $k \in \mathbb{Z}$, $j \in \mathbb{N}$, and
$a, b \in \mathbb{R}$,
$B_j^{(k)}(a, b) = \sum_{i=0}^j (-1)^{j-i} (\ln a + \ln b)^i (\ln b)^{j-i} \binom{j}{i}
B_i^{(k)}$. -/
theorem thm1_genPolyBernoulliNum_eq_sum (k : ℤ) (j : ℕ) (a b : ℝ) :
    genPolyBernoulliNum k j a b =
      ∑ i ∈ range (j + 1),
        (-1 : ℝ) ^ (j - i) * (Real.log a + Real.log b) ^ i * (Real.log b) ^ (j - i) *
          (j.choose i : ℝ) * (Bernoulli.intPolyBernoulli k i : ℝ) := by
  rw [genPolyBernoulliNum_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_eq_neg_one_mul (Real.log b), mul_pow]
  ring

/-- Theorem 1, Equation `(14)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
$x \in \mathbb{R}$, and positive $a, b, c \in \mathbb{R}$,
$B_n^{(k)}(x + 1, a, b, c) = B_n^{(k)}(x, ac, b / c, c)$. -/
theorem thm1_genPolyBernoulliFun_add_one
    (k : ℤ) (n : ℕ) (x : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    genPolyBernoulliFun k n (x + 1) a b c = genPolyBernoulliFun k n x (a * c) (b / c) c := by
  rw [genPolyBernoulliFun_eq_sum, genPolyBernoulliFun_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Real.log_mul ha.ne' hc.ne', Real.log_div hb.ne' hc.ne']
  ring

/-- Theorem 1, Equation `(15)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$t \in \mathbb{R}$,
$B_n^{(k)}(t) = B_n^{(k)}(e^{t+1}, e^{-t})$. -/
theorem thm1_polyBernoulliFun_eq_genPolyBernoulliNum (k : ℤ) (n : ℕ) (t : ℝ) :
    polyBernoulliFun k n t = genPolyBernoulliNum k n (Real.exp (t + 1)) (Real.exp (-t)) := by
  rw [polyBernoulliFun_eq_sum, genPolyBernoulliNum_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Real.log_exp, Real.log_exp]
  have h1 : t + 1 + -t = 1 := by ring
  rw [h1, one_pow, mul_one, neg_neg]

/-- Theorem 1, Equation `(16)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
$x, c \in \mathbb{R}$, and positive $a, b \in \mathbb{R}$ with $ab \ne 1$,
$B_n^{(k)}(x, a, b, c) =
(\ln a + \ln b)^n B_n^{(k)}\left(\frac{-\ln b + x \ln c}{\ln a + \ln b}\right)$. -/
theorem thm1_genPolyBernoulliFun_eq_polyBernoulliFun
    (k : ℤ) (n : ℕ) (x : ℝ) {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1) :
    genPolyBernoulliFun k n x a b c =
      (Real.log a + Real.log b) ^ n *
        polyBernoulliFun k n ((-Real.log b + x * Real.log c) / (Real.log a + Real.log b)) := by
  have hlog : Real.log a + Real.log b ≠ 0 := log_add_log_ne_zero_main ha hb hab1
  rw [genPolyBernoulliFun_eq_sum, polyBernoulliFun_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hpow : (Real.log a + Real.log b) ^ n =
      (Real.log a + Real.log b) ^ m * (Real.log a + Real.log b) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hp_ne : (Real.log a + Real.log b) ^ (n - m) ≠ 0 := pow_ne_zero (n - m) hlog
  rw [div_pow, hpow]
  field_simp [hp_ne]
  ring

/-! ### Theorem 2: Appell Addition Formulas (Equation `(17)`) and Equation `(13)` -/

/-- Theorem 2, Equation `(17)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$x, y, a, b, c \in \mathbb{R}$,
$B_n^{(k)}(x + y, a, b, c) =
\sum_{l=0}^n \binom{n}{l} (\ln c)^{n-l} B_l^{(k)}(x, a, b, c) y^{n-l}$. -/
theorem thm2_genPolyBernoulliFun_add (k : ℤ) (n : ℕ) (x y a b c : ℝ) :
    genPolyBernoulliFun k n (x + y) a b c =
      ∑ l ∈ range (n + 1),
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) * genPolyBernoulliFun k l x a b c *
          y ^ (n - l) := by
  have hc := coeff_rescale_exp_mul (y * Real.log c)
    (PowerSeries.map (Polynomial.evalRingHom x) (genPolyBernoulliSeries k a b c)) n
  rw [← map_eval_genPolyBernoulliSeries_add k x y a b c] at hc
  have hlhs : (n.factorial : ℝ) *
      PowerSeries.coeff n (PowerSeries.map (Polynomial.evalRingHom (x + y))
        (genPolyBernoulliSeries k a b c)) = genPolyBernoulliFun k n (x + y) a b c := by
    rw [PowerSeries.coeff_map, genPolyBernoulliFun_def, genPolyBernoulliPoly_def,
      Polynomial.eval_smul, smul_eq_mul]
    rfl
  rw [hlhs] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_map, mul_pow]
  have hterm : (l.factorial : ℝ) *
      (Polynomial.evalRingHom x) ((genPolyBernoulliSeries k a b c).coeff l) =
      genPolyBernoulliFun k l x a b c := by
    rw [genPolyBernoulliFun_def, genPolyBernoulliPoly_def, Polynomial.eval_smul, smul_eq_mul]
    rfl
  rw [hterm]
  ring

/-- Theorem 2, Equation `(17)` (symmetric form): for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
and $x, y, a, b, c \in \mathbb{R}$,
$B_n^{(k)}(x + y, a, b, c) =
\sum_{l=0}^n \binom{n}{l} (\ln c)^{n-l} B_l^{(k)}(y, a, b, c) x^{n-l}$. -/
theorem thm2_genPolyBernoulliFun_add_symm (k : ℤ) (n : ℕ) (x y a b c : ℝ) :
    genPolyBernoulliFun k n (x + y) a b c =
      ∑ l ∈ range (n + 1),
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) * genPolyBernoulliFun k l y a b c *
          x ^ (n - l) := by
  rw [add_comm x y]
  exact thm2_genPolyBernoulliFun_add k n y x a b c

/-- Theorem 2, Equation `(17)` (infinite series `HasSum` form, using $\binom{n}{l} = 0$ for
$l > n$): for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and $x, y, a, b, c \in \mathbb{R}$,
$\sum_{l=0}^{\infty} \binom{n}{l} (\ln c)^{n-l} B_l^{(k)}(x, a, b, c) y^{n-l} =
B_n^{(k)}(x + y, a, b, c)$. -/
theorem thm2_hasSum_genPolyBernoulliFun_add (k : ℤ) (n : ℕ) (x y a b c : ℝ) :
    HasSum
      (fun l : ℕ ↦
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) * genPolyBernoulliFun k l x a b c *
          y ^ (n - l))
      (genPolyBernoulliFun k n (x + y) a b c) := by
  rw [thm2_genPolyBernoulliFun_add]
  refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
  have hgt : n < l := by simpa [mem_range, Nat.lt_succ_iff] using hl
  simp [Nat.choose_eq_zero_of_lt hgt]

/-- Theorem 2, Equation `(17)` (`tsum` form): for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
and $x, y, a, b, c \in \mathbb{R}$,
$\sum_{l=0}^{\infty} \binom{n}{l} (\ln c)^{n-l} B_l^{(k)}(x, a, b, c) y^{n-l} =
B_n^{(k)}(x + y, a, b, c)$. -/
theorem thm2_tsum_genPolyBernoulliFun_add (k : ℤ) (n : ℕ) (x y a b c : ℝ) :
    (∑' l : ℕ,
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) * genPolyBernoulliFun k l x a b c *
          y ^ (n - l)) =
      genPolyBernoulliFun k n (x + y) a b c :=
  (thm2_hasSum_genPolyBernoulliFun_add k n x y a b c).tsum_eq

/-- Theorem 1, Equation `(13)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$x, a, b, c \in \mathbb{R}$,
$B_n^{(k)}(x, a, b, c) = \sum_{l=0}^n \binom{n}{l} (\ln c)^{n-l} B_l^{(k)}(a, b) x^{n-l}$. -/
theorem thm1_genPolyBernoulliFun_eq_sum (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyBernoulliFun k n x a b c =
      ∑ l ∈ range (n + 1),
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) * genPolyBernoulliNum k l a b * x ^ (n - l) := by
  have h := thm2_genPolyBernoulliFun_add k n 0 x a b c
  simpa using h

/-! ### Theorem 3: Single and Double Binomial Expansions (Equations `(18)`--`(19)`) -/

/-- Theorem 3, Equation `(18)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
$x, c \in \mathbb{R}$, and positive $a, b \in \mathbb{R}$ with $ab \ne 1$,
$B_n^{(k)}(x, a, b, c) = \sum_{l=0}^n \binom{n}{l} (\ln c)^{n-l}
B_l^{(k)}\left(\frac{-\ln b}{\ln a + \ln b}\right) (\ln a + \ln b)^l x^{n-l}$. -/
theorem thm3_genPolyBernoulliFun_eq_sum
    (k : ℤ) (n : ℕ) (x : ℝ) {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) (hab1 : a * b ≠ 1) :
    genPolyBernoulliFun k n x a b c =
      ∑ l ∈ range (n + 1),
        (n.choose l : ℝ) * (Real.log c) ^ (n - l) *
          polyBernoulliFun k l (-Real.log b / (Real.log a + Real.log b)) *
          (Real.log a + Real.log b) ^ l * x ^ (n - l) := by
  rw [thm1_genPolyBernoulliFun_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thm1_genPolyBernoulliNum_eq_polyBernoulliFun k l ha hb hab1]
  ring

/-- Theorem 3, Equation `(19)` (repaired): for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$x, a, b, c \in \mathbb{R}$,
$B_n^{(k)}(x, a, b, c) = \sum_{l=0}^n \sum_{j=0}^l (-1)^{l-j} \binom{n}{l} \binom{l}{j}
(\ln c)^{n-l} (\ln b)^{l-j} (\ln a + \ln b)^j B_j^{(k)} x^{n-l}$. -/
theorem thm3_genPolyBernoulliFun_eq_double_sum (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    genPolyBernoulliFun k n x a b c =
      ∑ l ∈ range (n + 1), ∑ j ∈ range (l + 1),
        (-1 : ℝ) ^ (l - j) * (n.choose l : ℝ) * (l.choose j : ℝ) *
          (Real.log c) ^ (n - l) * (Real.log b) ^ (l - j) *
          (Real.log a + Real.log b) ^ j * (Bernoulli.intPolyBernoulli k j : ℝ) *
          x ^ (n - l) := by
  rw [thm1_genPolyBernoulliFun_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thm1_genPolyBernoulliNum_eq_sum k l a b, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Theorem 4: Higher $x$-Derivatives and Definite Integrals (Equations `(20)`--`(21)`) -/

/-- First $x$-derivative of $B_n^{(k)}(x, a, b, c)$:
$\frac{\partial}{\partial x} B_n^{(k)}(x, a, b, c) =
n (\ln c) B_{n-1}^{(k)}(x, a, b, c)$ for all $n \in \mathbb{N}$. -/
theorem hasDerivAt_genPolyBernoulliFun (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    HasDerivAt (fun u : ℝ ↦ genPolyBernoulliFun k n u a b c)
      ((n : ℝ) * Real.log c * genPolyBernoulliFun k (n - 1) x a b c) x := by
  cases n with
  | zero =>
    simp only [genPolyBernoulliFun_zero_right, CharP.cast_eq_zero, zero_mul]
    exact hasDerivAt_const x (1 : ℝ)
  | succ m =>
    have hsum : (fun u : ℝ ↦ genPolyBernoulliFun k (m + 1) u a b c) =
        fun u : ℝ ↦ ∑ j ∈ range (m + 2),
          (((m + 1).choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
            (Real.log a + Real.log b) ^ j) *
            (u * Real.log c - Real.log b) ^ (m + 1 - j) := by
      ext u
      rw [genPolyBernoulliFun_eq_sum]
    rw [hsum]
    have hd_term : ∀ j ∈ range (m + 2),
        HasDerivAt
          (fun u : ℝ ↦
            (((m + 1).choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
              (Real.log a + Real.log b) ^ j) *
              (u * Real.log c - Real.log b) ^ (m + 1 - j))
          (if j = m + 1 then 0 else
            (((m + 1 : ℕ) : ℝ) * Real.log c) *
              ((m.choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
                (Real.log a + Real.log b) ^ j * (x * Real.log c - Real.log b) ^ (m - j)))
          x := by
      intro j hj
      have hjm1 : j ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases htop : j = m + 1
      · subst htop
        simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
        exact hasDerivAt_const x _
      · have hjm : j ≤ m := by omega
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        have hlin : HasDerivAt (fun u : ℝ ↦ u * Real.log c - Real.log b) (Real.log c) x := by
          simpa using ((hasDerivAt_id x).mul_const (Real.log c)).sub_const (Real.log b)
        have hpow := (hlin.pow (m + 1 - j)).const_mul
          (((m + 1).choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
            (Real.log a + Real.log b) ^ j)
        refine hpow.congr_deriv ?_
        rw [hsub, Nat.add_sub_cancel]
        simp only [htop, ↓reduceIte]
        have hnat : (m + 1) * m.choose j = (m - j + 1) * (m + 1).choose j := by
          rw [Nat.add_one_mul_choose_eq, Nat.choose_succ_right_eq (m + 1) j]
          have hsub1 : m + 1 - j = m - j + 1 := by omega
          rw [hsub1, mul_comm]
        have hq : ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) =
            ((m - j + 1 : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ) := by
          exact_mod_cast hnat
        calc (((m + 1).choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
              (Real.log a + Real.log b) ^ j) *
              ((((m - j + 1 : ℕ) : ℝ) * (x * Real.log c - Real.log b) ^ (m - j)) *
                Real.log c)
            = (((m - j + 1 : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ)) *
                (Bernoulli.intPolyBernoulli k j : ℝ) * (Real.log a + Real.log b) ^ j *
                (x * Real.log c - Real.log b) ^ (m - j) * Real.log c := by ring
          _ = (((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ)) *
                (Bernoulli.intPolyBernoulli k j : ℝ) * (Real.log a + Real.log b) ^ j *
                (x * Real.log c - Real.log b) ^ (m - j) * Real.log c := by rw [hq]
          _ = ((m + 1 : ℕ) : ℝ) * Real.log c *
                ((m.choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
                  (Real.log a + Real.log b) ^ j *
                  (x * Real.log c - Real.log b) ^ (m - j)) := by ring
    have hsum_deriv := HasDerivAt.fun_sum hd_term
    refine hsum_deriv.congr_deriv ?_
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, add_zero]
    have heq_sum :
        (∑ j ∈ range (m + 1),
          if j = m + 1 then 0 else
            (((m + 1 : ℕ) : ℝ) * Real.log c) *
              ((m.choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
                (Real.log a + Real.log b) ^ j * (x * Real.log c - Real.log b) ^ (m - j))) =
        ∑ j ∈ range (m + 1),
          (((m + 1 : ℕ) : ℝ) * Real.log c) *
            ((m.choose j : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) *
              (Real.log a + Real.log b) ^ j * (x * Real.log c - Real.log b) ^ (m - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ m + 1 := by
        have := mem_range.mp hj
        omega
      simp only [hne, ↓reduceIte]
    rw [heq_sum, ← Finset.mul_sum, ← genPolyBernoulliFun_eq_sum]
    simp

/-- Derivative function identity for `genPolyBernoulliFun`:
$\frac{d}{dx} B_n^{(k)}(x, a, b, c) = n (\ln c) B_{n-1}^{(k)}(x, a, b, c)$. -/
theorem deriv_genPolyBernoulliFun (k : ℤ) (n : ℕ) (x a b c : ℝ) :
    deriv (fun u : ℝ ↦ genPolyBernoulliFun k n u a b c) x =
      (n : ℝ) * Real.log c * genPolyBernoulliFun k (n - 1) x a b c :=
  (hasDerivAt_genPolyBernoulliFun k n x a b c).deriv

/-- Theorem 4, Equation `(20)` (unconditional falling-factorial form for all $l, n \in \mathbb{N}$):
$\frac{\partial^l B_n^{(k)}(x, a, b, c)}{\partial x^l} =
n^{\underline{l}} (\ln c)^l B_{n-l}^{(k)}(x, a, b, c)$. -/
theorem thm4_iteratedDeriv_genPolyBernoulliFun_descFactorial
    (k : ℤ) (l n : ℕ) (x a b c : ℝ) :
    iteratedDeriv l (fun u : ℝ ↦ genPolyBernoulliFun k n u a b c) x =
      (n.descFactorial l : ℝ) * (Real.log c) ^ l * genPolyBernoulliFun k (n - l) x a b c := by
  induction l generalizing n x with
  | zero =>
    simp
  | succ l ih =>
    rw [iteratedDeriv_succ']
    have hderiv : (deriv fun u : ℝ ↦ genPolyBernoulliFun k n u a b c) =
        fun u : ℝ ↦ (n : ℝ) * Real.log c * genPolyBernoulliFun k (n - 1) u a b c := by
      ext u
      exact deriv_genPolyBernoulliFun k n u a b c
    rw [hderiv, iteratedDeriv_const_mul_field, ih (n - 1) x]
    have hdesc : (n : ℝ) * ((n - 1).descFactorial l : ℝ) = (n.descFactorial (l + 1) : ℝ) := by
      cases n with
      | zero =>
        simp
      | succ m =>
        have hnat : (m + 1) * m.descFactorial l = (m + 1).descFactorial (l + 1) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
            Nat.factorial_succ, mul_left_comm, Nat.add_one_mul_choose_eq]
          ring
        rw [Nat.add_sub_cancel]
        exact_mod_cast hnat
    have hsub : n - 1 - l = n - (l + 1) := by omega
    have hpow_succ : Real.log c * (Real.log c) ^ l = (Real.log c) ^ (l + 1) := by ring
    rw [hsub]
    calc (n : ℝ) * Real.log c *
          (((n - 1).descFactorial l : ℝ) * (Real.log c) ^ l *
            genPolyBernoulliFun k (n - (l + 1)) x a b c)
        = ((n : ℝ) * ((n - 1).descFactorial l : ℝ)) * (Real.log c * (Real.log c) ^ l) *
            genPolyBernoulliFun k (n - (l + 1)) x a b c := by ring
      _ = (n.descFactorial (l + 1) : ℝ) * (Real.log c) ^ (l + 1) *
            genPolyBernoulliFun k (n - (l + 1)) x a b c := by rw [hdesc, hpow_succ]

/-- Theorem 4, Equation `(20)` (factorial-quotient form for $l \le n$): for $k \in \mathbb{Z}$,
$l, n \in \mathbb{N}$ with $l \le n$, and $x, a, b, c \in \mathbb{R}$,
$\frac{\partial^l B_n^{(k)}(x, a, b, c)}{\partial x^l} =
\frac{n!}{(n - l)!} (\ln c)^l B_{n-l}^{(k)}(x, a, b, c)$. -/
theorem thm4_iteratedDeriv_genPolyBernoulliFun
    (k : ℤ) {l n : ℕ} (hl : l ≤ n) (x a b c : ℝ) :
    iteratedDeriv l (fun u : ℝ ↦ genPolyBernoulliFun k n u a b c) x =
      ((n.factorial : ℝ) / ((n - l).factorial : ℝ)) * (Real.log c) ^ l *
        genPolyBernoulliFun k (n - l) x a b c := by
  rw [thm4_iteratedDeriv_genPolyBernoulliFun_descFactorial]
  have hnat : (n - l).factorial * n.descFactorial l = n.factorial :=
    Nat.factorial_mul_descFactorial hl
  have hq : ((n - l).factorial : ℝ) * (n.descFactorial l : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hnat
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  have hdesc_eq : (n.descFactorial l : ℝ) = (n.factorial : ℝ) / ((n - l).factorial : ℝ) := by
    rw [← hq, mul_comm ((n - l).factorial : ℝ), mul_div_cancel_right₀ _ hnl0]
  rw [hdesc_eq]

/-- Theorem 4, Equation `(21)`: for every $k \in \mathbb{Z}$, $n \in \mathbb{N}$,
$\alpha, \beta, a, b \in \mathbb{R}$, and $c > 0$ with $c \ne 1$,
$\int_{\alpha}^{\beta} B_n^{(k)}(x, a, b, c) \, dx =
\frac{1}{(n + 1)\ln c}
\bigl[B_{n+1}^{(k)}(\beta, a, b, c) - B_{n+1}^{(k)}(\alpha, a, b, c)\bigr]$. -/
theorem thm4_integral_genPolyBernoulliFun
    (k : ℤ) (n : ℕ) (α β a b : ℝ) {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    (∫ x : ℝ in α..β, genPolyBernoulliFun k n x a b c) =
      (1 / (((n + 1 : ℕ) : ℝ) * Real.log c)) *
        (genPolyBernoulliFun k (n + 1) β a b c - genPolyBernoulliFun k (n + 1) α a b c) := by
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
  have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hden : (((n + 1 : ℕ) : ℝ) * Real.log c) ≠ 0 := mul_ne_zero hn1 hlog
  have hftc : (∫ x : ℝ in α..β, genPolyBernoulliFun k n x a b c) =
      (genPolyBernoulliFun k (n + 1) β a b c / (((n + 1 : ℕ) : ℝ) * Real.log c)) -
        (genPolyBernoulliFun k (n + 1) α a b c / (((n + 1 : ℕ) : ℝ) * Real.log c)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦
        genPolyBernoulliFun k (n + 1) u a b c / (((n + 1 : ℕ) : ℝ) * Real.log c))
      ?_ ?_
    · intro u _
      have hd := (hasDerivAt_genPolyBernoulliFun k (n + 1) u a b c).div_const
        (((n + 1 : ℕ) : ℝ) * Real.log c)
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      exact mul_div_cancel_left₀ _ hden
    · refine Continuous.intervalIntegrable ?_ α β
      simpa [genPolyBernoulliFun_def] using (genPolyBernoulliPoly k n a b c).continuous
  rw [hftc]
  ring

/-! ### Theorem 5 and Corollary 1: Relation to Generalized Euler Polynomials -/

/-- Theorem 5 (repaired): for every $k_1 \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$x, y, b \in \mathbb{R}$,
$B_n^{(k_1)}(x + y, 1, b, b) = \frac{1}{2} \sum_{k=0}^n \binom{n}{k}
\bigl[B_k^{(k_1)}(y, 1, b, b) + B_k^{(k_1)}(y + 1, 1, b, b)\bigr] E_{n-k}(x, 1, b, b)$. -/
theorem thm5_genPolyBernoulliFun_add_eq_sum (k₁ : ℤ) (n : ℕ) (x y b : ℝ) :
    genPolyBernoulliFun k₁ n (x + y) 1 b b =
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) *
          (genPolyBernoulliFun k₁ k y 1 b b + genPolyBernoulliFun k₁ k (y + 1) 1 b b) *
          genEulerFun (n - k) x 1 b b := by
  have h1 : genPolyBernoulliFun k₁ n (x + y) 1 b b =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (Real.log b) ^ (n - k) * genPolyBernoulliFun k₁ k y 1 b b *
          x ^ (n - k) := by
    have h := thm2_genPolyBernoulliFun_add k₁ n y x 1 b b
    rwa [add_comm y x] at h
  have h2 : 2 * genPolyBernoulliFun k₁ n (x + y) 1 b b =
      (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b * genEulerFun (n - k) x 1 b b) +
      (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
          genEulerFun (n - k) (x + 1) 1 b b) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he := genEulerFun_one_same_add_one_add (n - k) x b
    calc 2 * ((n.choose k : ℝ) * (Real.log b) ^ (n - k) * genPolyBernoulliFun k₁ k y 1 b b *
          x ^ (n - k))
        = (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
            (2 * x ^ (n - k) * (Real.log b) ^ (n - k)) := by ring
      _ = (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
            (genEulerFun (n - k) (x + 1) 1 b b + genEulerFun (n - k) x 1 b b) := by rw [he]
      _ = (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b * genEulerFun (n - k) x 1 b b +
            (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
              genEulerFun (n - k) (x + 1) 1 b b := by ring
  have hsecond :
      (∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
          genEulerFun (n - k) (x + 1) 1 b b) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * genPolyBernoulliFun k₁ k (y + 1) 1 b b *
          genEulerFun (n - k) x 1 b b := by
    have hexpand :
        (∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * genPolyBernoulliFun k₁ k y 1 b b *
            genEulerFun (n - k) (x + 1) 1 b b) =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
          (n.choose k : ℝ) * ((n - k).choose j : ℝ) * (Real.log b) ^ (n - k - j) *
            genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [genEulerFun_one_same_add_one (n - k) x b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hswap :
        (∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
          (n.choose k : ℝ) * ((n - k).choose j : ℝ) * (Real.log b) ^ (n - k - j) *
            genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b) =
        ∑ j ∈ range (n + 1),
          (n.choose j : ℝ) *
            (∑ k ∈ range (n - j + 1),
              ((n - j).choose k : ℝ) * (Real.log b) ^ (n - j - k) *
                genPolyBernoulliFun k₁ k y 1 b b) *
            genEulerFun j x 1 b b := by
      let T : ℕ → ℕ → ℝ := fun k j ↦
        (n.choose k : ℝ) * ((n - k).choose j : ℝ) * (Real.log b) ^ (n - k - j) *
          genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b
      have hT0 : ∀ k j : ℕ, n - k < j → T k j = 0 := by
        intro k j hlt
        simp [T, Nat.choose_eq_zero_of_lt hlt]
      have hs1 :
          (∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), T k j) =
          ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), T k j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
        rw [mem_range, not_lt] at hj_not
        exact hT0 k j (by omega)
      have hs2 :
          (∑ j ∈ range (n + 1), ∑ k ∈ range (n - j + 1), T k j) =
          ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), T k j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hk_not ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [mem_range, not_lt] at hk_not
        exact hT0 k j (by omega)
      rw [hs1, Finset.sum_comm, ← hs2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ n - j := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hch : n.choose k * (n - k).choose j = n.choose j * (n - j).choose k := by
        have h1 : n.choose (j + k) * (j + k).choose j = n.choose j * (n - j).choose k := by
          have h := Nat.choose_mul (n := n) (by omega : j ≤ j + k)
          rwa [Nat.add_sub_cancel_left] at h
        have h2 : n.choose (k + j) * (k + j).choose k = n.choose k * (n - k).choose j := by
          have h := Nat.choose_mul (n := n) (by omega : k ≤ k + j)
          rwa [Nat.add_sub_cancel_left] at h
        have h3 : (j + k).choose j = (j + k).choose k := by
          have h := (Nat.choose_symm (by omega : j ≤ j + k)).symm
          rwa [Nat.add_sub_cancel_left] at h
        rw [← h1, ← h2, add_comm k j, h3]
      have hchR : (n.choose k : ℝ) * ((n - k).choose j : ℝ) =
          (n.choose j : ℝ) * ((n - j).choose k : ℝ) := by
        exact_mod_cast hch
      have hsub : n - k - j = n - j - k := by omega
      dsimp only [T]
      rw [hsub]
      calc (n.choose k : ℝ) * ((n - k).choose j : ℝ) * (Real.log b) ^ (n - j - k) *
            genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b
          = ((n.choose k : ℝ) * ((n - k).choose j : ℝ)) * (Real.log b) ^ (n - j - k) *
              genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b := by ring
        _ = ((n.choose j : ℝ) * ((n - j).choose k : ℝ)) * (Real.log b) ^ (n - j - k) *
              genPolyBernoulliFun k₁ k y 1 b b * genEulerFun j x 1 b b := by rw [hchR]
        _ = (n.choose j : ℝ) * (((n - j).choose k : ℝ) * (Real.log b) ^ (n - j - k) *
              genPolyBernoulliFun k₁ k y 1 b b) * genEulerFun j x 1 b b := by ring
    have hinner :
        (∑ j ∈ range (n + 1),
          (n.choose j : ℝ) *
            (∑ k ∈ range (n - j + 1),
              ((n - j).choose k : ℝ) * (Real.log b) ^ (n - j - k) *
                genPolyBernoulliFun k₁ k y 1 b b) *
            genEulerFun j x 1 b b) =
        ∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * genPolyBernoulliFun k₁ (n - j) (y + 1) 1 b b *
            genEulerFun j x 1 b b := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hadd_y := thm2_genPolyBernoulliFun_add k₁ (n - j) y 1 1 b b
      simp only [one_pow, mul_one] at hadd_y
      rw [hadd_y]
    rw [hexpand, hswap, hinner, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [Nat.succ_sub_one, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  rw [hsecond] at h2
  have hcombine : 2 * genPolyBernoulliFun k₁ n (x + y) 1 b b =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) *
          (genPolyBernoulliFun k₁ k y 1 b b + genPolyBernoulliFun k₁ k (y + 1) 1 b b) *
          genEulerFun (n - k) x 1 b b := by
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- Corollary 1: for every $n \in \mathbb{N}$ and $x \in \mathbb{R}$,
$B_n(x) = \sum_{\substack{k=0 \\ k \ne 1}}^n \binom{n}{k} B_k E_{n-k}(x)$. -/
theorem cor1_bernoulliFun_eq_sum (n : ℕ) (x : ℝ) :
    bernoulliFun n x =
      ∑ k ∈ (range (n + 1)).filter (· ≠ 1),
        (n.choose k : ℝ) * (bernoulli k : ℝ) * eulerFun (n - k) x := by
  have h := thm5_genPolyBernoulliFun_add_eq_sum 1 n x 0 (Real.exp 1)
  rw [add_zero, zero_add, genPolyBernoulliFun_one_one_exp_exp] at h
  rw [h, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [genPolyBernoulliFun_one_one_exp_exp, genPolyBernoulliFun_one_one_exp_exp,
    genEulerFun_one_exp_exp]
  by_cases hk : k = 1
  · subst hk
    have hb0 : bernoulliFun 1 0 = (-1 / 2 : ℝ) := by
      rw [bernoulliFun_eval_zero, bernoulli_one]
      norm_num
    have hb1 : bernoulliFun 1 1 = (1 / 2 : ℝ) := by
      rw [bernoulliFun_eval_one, hb0]
      norm_num
    rw [hb0, hb1]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    ring
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot,
      bernoulliFun_endpoints_eq_of_ne_one hk, bernoulliFun_eval_zero]
    ring

/-! ### Verified Counterexamples for Printed Section 2 Errata -/

private lemma real_intPolyBernoulli_one_zero : (Bernoulli.intPolyBernoulli 1 0 : ℝ) = 1 := by
  simp

private lemma real_intPolyBernoulli_one_one :
    (Bernoulli.intPolyBernoulli 1 1 : ℝ) = 1 / 2 := by
  rw [← polyBernoulliFun_zero_point 1 1, polyBernoulliFun_one_left, zero_add,
    bernoulliFun_eval_one, bernoulliFun_eval_zero, bernoulli_one]
  norm_num

private lemma real_intPolyBernoulli_one_two :
    (Bernoulli.intPolyBernoulli 1 2 : ℝ) = 1 / 6 := by
  rw [← polyBernoulliFun_zero_point 1 2, polyBernoulliFun_one_left, zero_add,
    bernoulliFun_endpoints_eq_of_ne_one (by decide), bernoulliFun_eval_zero, bernoulli_two]
  norm_num

/-- Compiling counterexample showing that Theorem 1, Equation `(12)` as printed in
`main.tex` (lines 227--233, starting the sum at $i = 1$ with
$B_j^{(k)}$ in the summand instead of starting at $i = 0$ with $B_i^{(k)}$) is false at
$(k, j, a, b) = (1, 1, e, e^2)$, which satisfies $0 < a < b$ and $ab \ne 1$. -/
theorem erratum1_printed_eq12_false :
    ∃ (k : ℤ) (j : ℕ) (a b : ℝ),
      0 < a ∧ a < b ∧ a * b ≠ 1 ∧
        genPolyBernoulliNum k j a b ≠
          ∑ i ∈ Finset.Icc 1 j,
            (-1 : ℝ) ^ (j - i) * (Real.log a + Real.log b) ^ i * (Real.log b) ^ (j - i) *
              (j.choose i : ℝ) * (Bernoulli.intPolyBernoulli k j : ℝ) := by
  refine ⟨1, 1, Real.exp 1, Real.exp 2, Real.exp_pos 1, Real.exp_lt_exp.mpr (by norm_num), ?_, ?_⟩
  · rw [← Real.exp_add]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
  · have hb0 : (Bernoulli.intPolyBernoulli 1 0 : ℝ) = 1 := real_intPolyBernoulli_one_zero
    have hb1 : (Bernoulli.intPolyBernoulli 1 1 : ℝ) = 1 / 2 := real_intPolyBernoulli_one_one
    have hlhs : genPolyBernoulliNum 1 1 (Real.exp 1) (Real.exp 2) = -1 / 2 := by
      rw [genPolyBernoulliNum_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Real.log_exp, hb1]
      norm_num
    have hrhs :
        (∑ i ∈ Finset.Icc 1 1,
          (-1 : ℝ) ^ (1 - i) * (Real.log (Real.exp 1) + Real.log (Real.exp 2)) ^ i *
            (Real.log (Real.exp 2)) ^ (1 - i) * (Nat.choose 1 i : ℝ) *
            (Bernoulli.intPolyBernoulli 1 1 : ℝ)) = 3 / 2 := by
      rw [Finset.Icc_self, Finset.sum_singleton]
      simp [Real.log_exp, hb1]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Compiling counterexample showing that Theorem 3, Equation `(19)` as printed in
`main.tex` (lines 411--420, writing $x^{n - k}$ instead of
$x^{n - l}$) is false at $(k, n, x, a, b, c) = (1, 2, 2, e, e^2, e)$, which satisfies
$0 < a < b$, $ab \ne 1$, $c > 0$, and $1 = k \le n = 2$. -/
theorem erratum2_printed_eq19_false :
    ∃ (k : ℤ) (n : ℕ) (x a b c : ℝ),
      0 < a ∧ a < b ∧ a * b ≠ 1 ∧ 0 < c ∧
        genPolyBernoulliFun k n x a b c ≠
          ∑ l ∈ range (n + 1), ∑ j ∈ range (l + 1),
            (-1 : ℝ) ^ (l - j) * (n.choose l : ℝ) * (l.choose j : ℝ) *
              (Real.log c) ^ (n - l) * (Real.log b) ^ (l - j) *
              (Real.log a + Real.log b) ^ j * (Bernoulli.intPolyBernoulli k j : ℝ) *
              x ^ (n - k.toNat) := by
  refine ⟨1, 2, 2, Real.exp 1, Real.exp 2, Real.exp 1,
    Real.exp_pos 1, Real.exp_lt_exp.mpr (by norm_num), ?_, Real.exp_pos 1, ?_⟩
  · rw [← Real.exp_add]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))
  · have hb0 : (Bernoulli.intPolyBernoulli 1 0 : ℝ) = 1 := real_intPolyBernoulli_one_zero
    have hb1 : (Bernoulli.intPolyBernoulli 1 1 : ℝ) = 1 / 2 := real_intPolyBernoulli_one_one
    have hb2 : (Bernoulli.intPolyBernoulli 1 2 : ℝ) = 1 / 6 := real_intPolyBernoulli_one_two
    have hlhs : genPolyBernoulliFun 1 2 2 (Real.exp 1) (Real.exp 2) (Real.exp 1) = 3 / 2 := by
      rw [genPolyBernoulliFun_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [Real.log_exp, hb1, hb2]
      norm_num
    have hrhs :
        (∑ l ∈ range (2 + 1), ∑ j ∈ range (l + 1),
          (-1 : ℝ) ^ (l - j) * (Nat.choose 2 l : ℝ) * (Nat.choose l j : ℝ) *
            (Real.log (Real.exp 1)) ^ (2 - l) * (Real.log (Real.exp 2)) ^ (l - j) *
            (Real.log (Real.exp 1) + Real.log (Real.exp 2)) ^ j *
            (Bernoulli.intPolyBernoulli 1 j : ℝ) * (2 : ℝ) ^ (2 - (1 : ℤ).toNat)) = -1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Finset.sum_range_succ]
      simp [Real.log_exp, hb1, hb2]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Compiling counterexample showing that Theorem 5 as printed in
`main.tex` (lines 468--475 and line 542, writing
$[B_n^{(k_1)}(y, 1, b, b) + B_n^{(k_1)}(y + 1, 1, b, b)]$ instead of
$[B_k^{(k_1)}(y, 1, b, b) + B_k^{(k_1)}(y + 1, 1, b, b)]$) is false at
$(k_1, n, x, y, b) = (1, 1, 0, 0, e)$, which satisfies $b > 0$. -/
theorem erratum3_printed_thm5_false :
    ∃ (k₁ : ℤ) (n : ℕ) (x y b : ℝ),
      0 < b ∧
        genPolyBernoulliFun k₁ n (x + y) 1 b b ≠
          (1 / 2 : ℝ) * ∑ k ∈ range (n + 1),
            (n.choose k : ℝ) *
              (genPolyBernoulliFun k₁ n y 1 b b + genPolyBernoulliFun k₁ n (y + 1) 1 b b) *
              genEulerFun (n - k) x 1 b b := by
  refine ⟨1, 1, 0, 0, Real.exp 1, Real.exp_pos 1, ?_⟩
  have hb0 : bernoulliFun 1 0 = (-1 / 2 : ℝ) := by
    rw [bernoulliFun_eval_zero, bernoulli_one]
    norm_num
  have hb1 : bernoulliFun 1 1 = (1 / 2 : ℝ) := by
    rw [bernoulliFun_eval_one, hb0]
    norm_num
  simp only [add_zero, zero_add, genPolyBernoulliFun_one_one_exp_exp, hb0, hb1]
  norm_num

end Papers.arxiv_1212_3989

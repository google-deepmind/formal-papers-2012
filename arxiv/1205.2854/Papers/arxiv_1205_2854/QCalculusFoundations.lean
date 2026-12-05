module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, "A new family of q-analogue of Genocchi numbers
and polynomials of higher order", arXiv:1205.2854 (v1), https://arxiv.org/abs/1205.2854.
Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.ClassicalLimit
public import PaperLib.Analysis.QCalculus.QGamma
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Jackson $q$-Exponentials, Noncommutative $q$-Addition Law, and $q$-Gamma Integral Representations

This module develops the foundational $q$-calculus infrastructure for the formalization of
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, *"A new family of $q$-analogue of Genocchi numbers
and polynomials of higher order"* (`arXiv:1205.2854v1`), covering Section 1 (Eqs. (1)–(8)) and
the $q$-Gamma / $q$-Mellin integral representations of Section 2 (Eqs. (14)–(17)):

1. **Jackson $q$-exponentials $e_q(z)$ and $E_q(z)$**:
   `qExp`, `qExp₂`, the $q$-integer and $q$-factorial base-inversion identities `qInt_inv` and
   `qFactorial_inv`, the duality $e_{q^{-1}}(z) = E_q(z)$ (`qExp_inv_eq_qExp₂`), sharp absolute
   convergence on $\lVert (1 - q) z \rVert < 1$ for $e_q(z)$ and on all of $\mathbb{C}$ for
   $E_q(z)$, Euler infinite-product evaluations $e_q(z) = 1 / ((1 - q) z; q)_\infty$ and
   $E_q(z) = (-(1 - q) z; q)_\infty$, reciprocal cancellation $e_q(z) E_q(-z) = 1$, $q$-derivative
   eigenfunction rules $D_q e_q(z) = e_q(z)$ and $D_q(x \mapsto e_q(c x)) = c e_q(c x)$, classical
   limits $e_q(z), E_q(z) \to e^z$ as $q \to 1^-$, and a compiling counterexample
   `not_summable_qExp_term_neg_half` at $(q, z) = (-1/2, 3/4)$ showing that the condition
   $\lvert z \rvert < 1$ stated in Section 1 is insufficient without $\lvert (1 - q) z \rvert < 1$.
2. **Noncommutative $q$-binomial theorem and $q$-exponential addition law**:
   Schützenberger's noncommutative $q$-binomial expansion `add_pow_of_qComm` for $q$-commuting
   elements $y x = q \cdot (x y)$ in an algebra over any commutative semiring, the Banach-algebra
   $q$-exponential `qExpAlg`, the Cauchy-product addition law $e_q(x + y) = e_q(x) e_q(y)$
   (`qExpAlg_add_of_qComm`), and a genuine noncommutative $2 \times 2$ complex matrix witness
   `exists_noncomm_matrix_qComm_qExpAlg_add` at $q = 1/2$.
3. **Iterated $q$-derivatives of monomials and Jackson $q$-integrals of powers**:
   `iterate_qDeriv_pow`, `iterate_qDeriv_pow_self` ($D_q^n(x^n) = [n]_q!$), polynomial Jackson
   integration `jacksonIntegral_pow` ($\int_0^x \xi^n\,d_q\xi = x^{n+1}/[n+1]_q$), and complex-power
   Jackson integration on $[0, 1]_q$ (`jacksonIntegral_cpow`, $\int_0^1 t^{z-1}\,d_q t = 1/[z]_q$).
4. **Improper Jackson $q$-integrals, $q$-Mellin transform, and $q$-Gamma integral formulas**:
   `jacksonIntegralInf` on $[0, \infty)_q$, `jacksonIntegralFromOne` on $[1, \infty)_q$, `qMellin`,
   lattice splitting `jacksonIntegralInf_eq_add` and scaling `qMellin_comp_zpow_mul`, the finite-top
   Jackson integral representation $\Gamma_q(s) = \int_0^{1/(1 - q)} t^{s-1} E_q(-q t)\,d_q t$
   (`qGamma_eq_jacksonIntegral`), the lattice-alignment equivalence
   $\log(1 - q)/\log q = k \iff 1 - q = q^k$ (`one_sub_eq_zpow_iff_log_div_log_eq`), finite
   truncation of the upper tail $\int_1^\infty t^{s-1} E_q(-q t)\,d_q t$ when $1 - q = q^k$
   (`jacksonIntegralFromOne_qExp₂_eq_finset_sum`), and the improper $q$-Mellin representation
   $\Gamma_q(s) = M_q(t \mapsto E_q(-q t))(s)$ (`qGamma_eq_jacksonIntegralInf`).

## Main declarations

* `Papers.arxiv_1205_2854.qExp`, `Papers.arxiv_1205_2854.qExp₂`, `Papers.arxiv_1205_2854.qInt_inv`,
  `Papers.arxiv_1205_2854.qFactorial_inv`, `Papers.arxiv_1205_2854.qExp_inv_eq_qExp₂`.
* `Papers.arxiv_1205_2854.summable_norm_qExp_term`, `Papers.arxiv_1205_2854.hasSum_qExp`,
  `Papers.arxiv_1205_2854.qExp_eq_inv_qPochhammerInf`,
  `Papers.arxiv_1205_2854.not_summable_qExp_term_neg_half`,
  `Papers.arxiv_1205_2854.summable_norm_qExp₂_term`, `Papers.arxiv_1205_2854.hasSum_qExp₂`,
  `Papers.arxiv_1205_2854.qExp₂_eq_qPochhammerInf`, `Papers.arxiv_1205_2854.qExp_mul_qExp₂_neg`.
* `Papers.arxiv_1205_2854.qDeriv_qExp`, `Papers.arxiv_1205_2854.qDeriv_qExp_mul`,
  `Papers.arxiv_1205_2854.tendsto_qExp_nhdsLT_one`,
  `Papers.arxiv_1205_2854.tendsto_qExp₂_nhdsLT_one`.
* `Papers.arxiv_1205_2854.add_pow_of_qComm`, `Papers.arxiv_1205_2854.qExpAlg`,
  `Papers.arxiv_1205_2854.summable_norm_qExpAlg_term`,
  `Papers.arxiv_1205_2854.qExpAlg_add_of_qComm`,
  `Papers.arxiv_1205_2854.exists_noncomm_matrix_qComm_qExpAlg_add`.
* `Papers.arxiv_1205_2854.iterate_qDeriv_pow`, `Papers.arxiv_1205_2854.iterate_qDeriv_pow_self`,
  `Papers.arxiv_1205_2854.jacksonIntegral_pow`, `Papers.arxiv_1205_2854.jacksonIntegral_cpow`.
* `Papers.arxiv_1205_2854.jacksonIntegralInf`, `Papers.arxiv_1205_2854.jacksonIntegralFromOne`,
  `Papers.arxiv_1205_2854.qMellin`, `Papers.arxiv_1205_2854.jacksonIntegralInf_eq_add`,
  `Papers.arxiv_1205_2854.qMellin_comp_zpow_mul`,
  `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegral`,
  `Papers.arxiv_1205_2854.one_sub_eq_zpow_iff_log_div_log_eq`,
  `Papers.arxiv_1205_2854.jacksonIntegralFromOne_qExp₂_eq_finset_sum`,
  `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralInf`,
  `Papers.arxiv_1205_2854.exists_q_log_one_sub_div_log_eq_two`.

## Source correspondence

* `arXiv:1205.2854v1`, Section 1 (Introduction):
  - Eq. (1) and unlabelled iterated monomial derivative (lines 91--106):
    reuses `QCalculus.qDeriv`, `QCalculus.qDeriv_pow`; proves
    `Papers.arxiv_1205_2854.iterate_qDeriv_pow`, `Papers.arxiv_1205_2854.iterate_qDeriv_pow_self`.
  - Eq. (2) (lines 109--119): `Papers.arxiv_1205_2854.qExp`, `Papers.arxiv_1205_2854.qExp₂`,
    `Papers.arxiv_1205_2854.summable_norm_qExp_term`, `Papers.arxiv_1205_2854.hasSum_qExp`,
    `Papers.arxiv_1205_2854.qExp_eq_inv_qPochhammerInf`,
    `Papers.arxiv_1205_2854.summable_norm_qExp₂_term`, `Papers.arxiv_1205_2854.hasSum_qExp₂`,
    `Papers.arxiv_1205_2854.qExp₂_eq_qPochhammerInf`, `Papers.arxiv_1205_2854.qExp_mul_qExp₂_neg`,
    `Papers.arxiv_1205_2854.qDeriv_qExp`, `Papers.arxiv_1205_2854.qDeriv_qExp_mul`,
    `Papers.arxiv_1205_2854.tendsto_qExp_nhdsLT_one`,
    `Papers.arxiv_1205_2854.tendsto_qExp₂_nhdsLT_one`.
  - Eq. (3) and $[l]_{1/q}! = q^{-\binom{l}{2}} [l]_q!$ (lines 121--127):
    `Papers.arxiv_1205_2854.qInt_inv`, `Papers.arxiv_1205_2854.qFactorial_inv`,
    `Papers.arxiv_1205_2854.qExp_inv_eq_qExp₂`.
  - Eq. (4) (lines 129--133): `Papers.arxiv_1205_2854.add_pow_of_qComm`,
    `Papers.arxiv_1205_2854.qExpAlg`, `Papers.arxiv_1205_2854.qExpAlg_add_of_qComm`,
    `Papers.arxiv_1205_2854.exists_noncomm_matrix_qComm_qExpAlg_add`.
  - Eqs. (5) and (6) (lines 135--147): reuses `QCalculus.jacksonIntegral`; proves
    `Papers.arxiv_1205_2854.jacksonIntegral_pow`, `Papers.arxiv_1205_2854.jacksonIntegral_cpow`.
  - Eqs. (7) and (8) (lines 149--161): provided directly by `QCalculus.qDeriv_jacksonIntegral` and
    `QCalculus.qDeriv_mul'`.
* `arXiv:1205.2854v1`, Section 2 ($q$-Gamma and $q$-Mellin preliminaries, lines 365--409, 620--637):
  - Eq. (14) (lines 365--378): reuses `QCalculus.qGamma`, `QCalculus.qGamma_one`,
    `QCalculus.qGamma_add_one`, `QCalculus.tendsto_qGamma`.
  - Eq. (15) (lines 380--384): `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegral`.
  - Eqs. (16) and (17) (lines 386--406): `Papers.arxiv_1205_2854.jacksonIntegralInf`,
    `Papers.arxiv_1205_2854.jacksonIntegralFromOne`, `Papers.arxiv_1205_2854.qMellin`,
    `Papers.arxiv_1205_2854.jacksonIntegralInf_eq_add`,
    `Papers.arxiv_1205_2854.qMellin_comp_zpow_mul`,
    `Papers.arxiv_1205_2854.one_sub_eq_zpow_iff_log_div_log_eq`,
    `Papers.arxiv_1205_2854.jacksonIntegralFromOne_qExp₂_eq_finset_sum`,
    `Papers.arxiv_1205_2854.qGamma_eq_jacksonIntegralInf`,
    `Papers.arxiv_1205_2854.exists_q_log_one_sub_div_log_eq_two`.

## Implementation notes

* In `arXiv:1205.2854v1`, Section 1, line 114 (Eq. (2)), the text states the series definition of
  $e_q(z) = \sum_{l=0}^\infty z^l / [l]_q!$ under $\lvert q \rvert < 1$ and $\lvert z \rvert < 1$.
  Because $[l]_q! = (q; q)_l / (1 - q)^l$, the sharp convergence disk of $e_q(z)$ is
  $\lvert (1 - q) z \rvert < 1$ (i.e. $\lvert z \rvert < 1 / \lvert 1 - q \rvert$), which is
  strictly smaller than the unit disk when $\mathrm{Re}(q) < 0$. In particular, for $q = -1/2$
  ($\lvert q \rvert = 1/2 < 1$) and $z = 3/4$ ($\lvert z \rvert = 3/4 < 1$), one has
  $\lvert (1 - q) z \rvert = 9/8 > 1$ and the series diverges
  (`Papers.arxiv_1205_2854.not_summable_qExp_term_neg_half`). All convergent $e_q(z)$ statements
  use the exact condition $\lVert (1 - q) * z \rVert < 1$, while $E_q(z)$ converges for all
  $z \in \mathbb{C}$.
-/

public section

namespace Papers.arxiv_1205_2854

open Filter Finset
open scoped Topology

/-! ### 1. Jackson $q$-exponential functions $e_q(z)$ and $E_q(z)$ -/

section QExponentialDefs

/-- Jackson's first $q$-exponential series $e_q(z) = \sum_{l=0}^\infty \frac{z^l}{[l]_q!}$ for
$q, z \in \mathbb{C}$. -/
@[expose] noncomputable def qExp (q z : ℂ) : ℂ := ∑' l : ℕ, z ^ l / QAnalogue.qFactorial q l

/-- Defining series formula for `Papers.arxiv_1205_2854.qExp`. -/
theorem qExp_def (q z : ℂ) : qExp q z = ∑' l : ℕ, z ^ l / QAnalogue.qFactorial q l := rfl

/-- Evaluation $e_q(0) = 1$ for every $q \in \mathbb{C}$. -/
@[simp, grind =]
theorem qExp_zero (q : ℂ) : qExp q 0 = 1 := by
  rw [qExp_def, tsum_eq_single 0]
  · simp
  · intro l hl; rw [zero_pow hl, zero_div]

/-- Jackson's second $q$-exponential series
$E_q(z) = \sum_{l=0}^\infty q^{\binom{l}{2}} \frac{z^l}{[l]_q!}$ for $q, z \in \mathbb{C}$. -/
@[expose] noncomputable def qExp₂ (q z : ℂ) : ℂ :=
  ∑' l : ℕ, q ^ l.choose 2 * z ^ l / QAnalogue.qFactorial q l

/-- Defining series formula for `Papers.arxiv_1205_2854.qExp₂`. -/
theorem qExp₂_def (q z : ℂ) :
    qExp₂ q z = ∑' l : ℕ, q ^ l.choose 2 * z ^ l / QAnalogue.qFactorial q l := rfl

/-- Evaluation $E_q(0) = 1$ for every $q \in \mathbb{C}$. -/
@[simp, grind =]
theorem qExp₂_zero (q : ℂ) : qExp₂ q 0 = 1 := by
  rw [qExp₂_def, tsum_eq_single 0]
  · simp
  · intro l hl; rw [zero_pow hl, mul_zero, zero_div]

end QExponentialDefs

section QFactorialInversion

/-- Base-inversion identity $[n]_{q^{-1}} = (q^{n - 1})^{-1} [n]_q$ over any field `K` for
$q \ne 0$ and $n \in \mathbb{N}$. -/
theorem qInt_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    QAnalogue.qInt q⁻¹ n = (q ^ (n - 1))⁻¹ * QAnalogue.qInt q n := by
  rcases n with _ | n
  · simp
  · rw [Nat.succ_sub_one, QAnalogue.qInt_def, QAnalogue.qInt_def, mul_sum,
      ← sum_range_reflect _ (n + 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsplit : q ^ n = q ^ (n + 1 - 1 - i) * q ^ i := by
      rw [← pow_add, show n + 1 - 1 - i + i = n by omega]
    rw [inv_pow, hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hq), mul_one]

/-- Base-inversion identity $[l]_{q^{-1}}! = (q^{\binom{l}{2}})^{-1} [l]_q!$ over any field `K`
for $q \ne 0$ and $l \in \mathbb{N}$. -/
theorem qFactorial_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (l : ℕ) :
    QAnalogue.qFactorial q⁻¹ l = (q ^ l.choose 2)⁻¹ * QAnalogue.qFactorial q l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hch : (l + 1).choose 2 = l.choose 2 + l := by
      rw [Nat.choose_succ_succ' l 1, Nat.choose_one_right, add_comm]
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, ih, qInt_inv hq (l + 1),
      Nat.succ_sub_one, hch, pow_add, mul_inv]
    ring

/-- Base-inversion duality $e_{q^{-1}}(z) = E_q(z)$ for all $q \ne 0$ and $z \in \mathbb{C}$. -/
theorem qExp_inv_eq_qExp₂ {q : ℂ} (hq : q ≠ 0) (z : ℂ) : qExp q⁻¹ z = qExp₂ q z := by
  rw [qExp_def, qExp₂_def]
  refine tsum_congr fun l ↦ ?_
  rw [qFactorial_inv hq l, div_mul_eq_div_div_swap, div_inv_eq_mul]; ring

end QFactorialInversion

section QExponentialAnalytic

private lemma qExp_term_eq_qPochhammer {K : Type*} [Field K] {q : K} (hq : q ≠ 1) (z : K) (l : ℕ) :
    z ^ l / QAnalogue.qFactorial q l = ((1 - q) * z) ^ l / TauCeti.qPochhammer q q l := by
  have h1q : (1 - q) ^ l ≠ 0 := pow_ne_zero l (sub_ne_zero.mpr hq.symm)
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_pow,
    mul_div_mul_left _ _ h1q]

private lemma qExp₂_term_eq_euler {K : Type*} [Field K] {q : K} (hq : q ≠ 1) (z : K) (l : ℕ) :
    q ^ l.choose 2 * z ^ l / QAnalogue.qFactorial q l =
      (-1 : K) ^ l * q ^ l.choose 2 * (-(1 - q) * z) ^ l / TauCeti.qPochhammer q q l := by
  have h1q : (1 - q) ^ l ≠ 0 := pow_ne_zero l (sub_ne_zero.mpr hq.symm)
  have hneg : (-1 : K) ^ l * (-(1 - q) * z) ^ l = (1 - q) ^ l * z ^ l := by
    calc (-1 : K) ^ l * (-(1 - q) * z) ^ l
        = (-1 * (-(1 - q) * z)) ^ l := (mul_pow _ _ l).symm
      _ = ((1 - q) * z) ^ l := by congr 1; ring
      _ = (1 - q) ^ l * z ^ l := mul_pow _ _ l
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    ← mul_div_mul_left (q ^ l.choose 2 * z ^ l) (QAnalogue.qFactorial q l) h1q]
  congr 1
  calc (1 - q) ^ l * (q ^ l.choose 2 * z ^ l)
      = q ^ l.choose 2 * ((1 - q) ^ l * z ^ l) := by ring
    _ = (-1 : K) ^ l * q ^ l.choose 2 * (-(1 - q) * z) ^ l := by rw [← hneg]; ring

/-- Absolute summability of Jackson's first $q$-exponential series $e_q(z)$ when
$\lVert q \rVert < 1$ and $\lVert (1 - q) z \rVert < 1$. -/
theorem summable_norm_qExp_term {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    Summable fun l : ℕ ↦ ‖z ^ l / QAnalogue.qFactorial q l‖ := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  refine (QCalculus.summable_norm_qBinomial_term (0 : ℂ) hq hz).congr fun l ↦ ?_
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, ← qExp_term_eq_qPochhammer hq1 z l]

/-- Euler product `HasSum` evaluation for $e_q(z)$: for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$,
$\sum_{l=0}^\infty \frac{z^l}{[l]_q!} = \frac{1}{((1 - q) z; q)_\infty}$. -/
theorem hasSum_qExp {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    HasSum (fun l : ℕ ↦ z ^ l / QAnalogue.qFactorial q l)
      (1 / TauCeti.qPochhammerInf ((1 - q) * z) q) := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  exact (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hz).congr_fun fun l ↦
    qExp_term_eq_qPochhammer hq1 z l

/-- Closed-form infinite $q$-Pochhammer product representation
$e_q(z) = \frac{1}{((1 - q) z; q)_\infty}$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem qExp_eq_inv_qPochhammerInf {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    qExp q z = 1 / TauCeti.qPochhammerInf ((1 - q) * z) q :=
  (hasSum_qExp hq hz).tsum_eq

/-- Sharpness counterexample to the unscaled disk condition $\lvert z \rvert < 1$: at
$q = -1/2$ ($\lVert q \rVert = 1/2 < 1$) and $z = 3/4$ ($\lVert z \rVert = 3/4 < 1$), one has
$\lVert (1 - q) z \rVert = 9/8 \ge 1$ and the defining series of $e_q(z)$ is not summable. -/
theorem not_summable_qExp_term_neg_half :
    ¬ Summable fun l : ℕ ↦ (3 / 4 : ℂ) ^ l / QAnalogue.qFactorial (-1 / 2 : ℂ) l := by
  intro hs
  have hq : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq1 : (-1 / 2 : ℂ) ≠ 1 := by norm_num
  have hz : (1 : ℝ) ≤ ‖(1 - (-1 / 2 : ℂ)) * (3 / 4 : ℂ)‖ := by norm_num
  have hdiv := QCalculus.not_summable_qBinomial_of_one_le_norm (a := (0 : ℂ)) hq hz (by simp)
  refine hdiv (hs.congr fun l ↦ ?_)
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, ← qExp_term_eq_qPochhammer hq1]

/-- Absolute summability of Jackson's second $q$-exponential series $E_q(z)$ for
$\lVert q \rVert < 1$ and every $z \in \mathbb{C}$. -/
theorem summable_norm_qExp₂_term {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun l : ℕ ↦ ‖q ^ l.choose 2 * z ^ l / QAnalogue.qFactorial q l‖ := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  refine (QCalculus.summable_norm_euler_qPochhammerInf hq (-(1 - q) * z)).congr fun l ↦ ?_
  rw [← qExp₂_term_eq_euler hq1 z l]

/-- Euler product `HasSum` evaluation for $E_q(z)$: for $\lVert q \rVert < 1$ and every
$z \in \mathbb{C}$,
$\sum_{l=0}^\infty q^{\binom{l}{2}} \frac{z^l}{[l]_q!} = (-(1 - q) z; q)_\infty$. -/
theorem hasSum_qExp₂ {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun l : ℕ ↦ q ^ l.choose 2 * z ^ l / QAnalogue.qFactorial q l)
      (TauCeti.qPochhammerInf (-(1 - q) * z) q) := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  exact (QCalculus.hasSum_euler_qPochhammerInf hq (-(1 - q) * z)).congr_fun fun l ↦
    qExp₂_term_eq_euler hq1 z l

/-- Closed-form infinite $q$-Pochhammer product representation
$E_q(z) = (-(1 - q) z; q)_\infty$ for $\lVert q \rVert < 1$ and all $z \in \mathbb{C}$. -/
theorem qExp₂_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    qExp₂ q z = TauCeti.qPochhammerInf (-(1 - q) * z) q :=
  (hasSum_qExp₂ hq z).tsum_eq

/-- Reciprocal identity $e_q(z) E_q(-z) = 1$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem qExp_mul_qExp₂_neg {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    qExp q z * qExp₂ q (-z) = 1 := by
  rw [qExp_eq_inv_qPochhammerInf hq hz, qExp₂_eq_qPochhammerInf hq (-z),
    show -(1 - q) * -z = (1 - q) * z by ring]
  exact one_div_mul_cancel (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz)

private lemma hasDerivAt_qExp_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (qExp q) 1 0 := by
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h1q_pos : 0 < ‖1 - q‖ := norm_pos_iff.mpr h1q_ne
  let r : ℝ := (2 * ‖1 - q‖)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_mul : ‖(1 - q) * (r : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le]; dsimp only [r]
    field_simp [h1q_pos.ne']; norm_num
  have hM : Summable fun l : ℕ ↦ ‖(r : ℂ) ^ (l + 2) / QAnalogue.qFactorial q (l + 2)‖ :=
    (summable_norm_qExp_term hq hr_mul).comp_injective (add_left_injective 2)
  have hM' : Summable fun l : ℕ ↦ r ^ l / ‖QAnalogue.qFactorial q (l + 2)‖ := by
    refine (hM.mul_left (r ^ 2)⁻¹).congr fun l ↦ ?_
    change (r ^ 2)⁻¹ * ‖(r : ℂ) ^ (l + 2) / QAnalogue.qFactorial q (l + 2)‖ =
      r ^ l / ‖QAnalogue.qFactorial q (l + 2)‖
    rw [norm_div, norm_pow, Complex.norm_of_nonneg hr_pos.le, pow_add]; field_simp [hr_pos.ne']
  set S : ℝ := ∑' l : ℕ, r ^ l / ‖QAnalogue.qFactorial q (l + 2)‖
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim_zero : Tendsto (fun z : ℂ ↦ ‖z‖ * S) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    simpa using hnorm.mul_const S
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos),
    self_mem_nhdsWithin] with z hz_ball hz_ne
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  have hz_ne' : z ≠ 0 := hz_ne
  have hz_conv : ‖(1 - q) * z‖ < 1 := by
    rw [norm_mul]
    have h1 : ‖1 - q‖ * ‖z‖ < ‖1 - q‖ * r := mul_lt_mul_of_pos_left hz_ball h1q_pos
    have h2 : ‖1 - q‖ * r = 1 / 2 := by dsimp only [r]; field_simp [h1q_pos.ne']
    linarith
  have hs := (summable_norm_qExp_term hq hz_conv).of_norm
  have hs1 := (summable_nat_add_iff 1).mpr hs
  have hexpand : qExp q z = 1 + z + z ^ 2 * ∑' l : ℕ, z ^ l / QAnalogue.qFactorial q (l + 2) := by
    rw [qExp_def, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp only [pow_zero, QAnalogue.qFactorial_zero, div_one, zero_add, pow_one,
      QAnalogue.qFactorial_one_right, ← add_assoc]
    congr 1; rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [show l + 1 + 1 = l + 2 by omega, pow_add z l 2]; ring
  have hslope : slope (qExp q) 0 z - 1 =
      z * ∑' l : ℕ, z ^ l / QAnalogue.qFactorial q (l + 2) := by
    rw [slope_def_field, qExp_zero, sub_zero, hexpand]
    set T : ℂ := ∑' l : ℕ, z ^ l / QAnalogue.qFactorial q (l + 2)
    field_simp [hz_ne']; ring
  rw [hslope, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have hterm_le : ∀ l : ℕ,
      ‖z ^ l / QAnalogue.qFactorial q (l + 2)‖ ≤ r ^ l / ‖QAnalogue.qFactorial q (l + 2)‖ :=
    fun l ↦ by
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_ball.le l)
        (norm_nonneg _)
  have hsum_z : Summable fun l : ℕ ↦ ‖z ^ l / QAnalogue.qFactorial q (l + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hM'
  exact (norm_tsum_le_tsum_norm hsum_z).trans (hsum_z.tsum_le_tsum hterm_le hM')

/-- Eigenfunction identity $D_q(e_q)(z) = e_q(z)$ for $\lVert q \rVert < 1$ and
$\lVert (1 - q) z \rVert < 1$. -/
theorem qDeriv_qExp {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖(1 - q) * z‖ < 1) :
    QCalculus.qDeriv q (qExp q) z = qExp q z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [QCalculus.qDeriv_zero, qExp_zero, (hasDerivAt_qExp_zero hq).deriv]
  · have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have hqz : ‖(1 - q) * (q * z)‖ < 1 := by
      rw [show (1 - q) * (q * z) = q * ((1 - q) * z) by ring, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt hz
    have hp_ne : TauCeti.qPochhammerInf ((1 - q) * z) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
    have hpq_ne : TauCeti.qPochhammerInf ((1 - q) * (q * z)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqz
    have hshift : TauCeti.qPochhammerInf ((1 - q) * z) q =
        (1 - (1 - q) * z) * TauCeti.qPochhammerInf ((1 - q) * (q * z)) q := by
      simpa only [show (1 - q) * z * q = (1 - q) * (q * z) by ring] using
        TauCeti.qPochhammerInf_eq_mul_shift hq ((1 - q) * z)
    rw [QCalculus.qDeriv_of_ne_zero hz0, qExp_eq_inv_qPochhammerInf hq hz,
      qExp_eq_inv_qPochhammerInf hq hqz, hshift]
    have hfac_ne : 1 - (1 - q) * z ≠ 0 := left_ne_zero_of_mul (hshift ▸ hp_ne)
    field_simp [h1q_ne, hz0, hfac_ne, hpq_ne]; ring

/-- Scaled eigenfunction identity $D_q(x \mapsto e_q(c x))(z) = c e_q(c z)$ for
$\lVert q \rVert < 1$ and $\lVert (1 - q) c z \rVert < 1$. -/
theorem qDeriv_qExp_mul {q : ℂ} (hq : ‖q‖ < 1) (c : ℂ) {z : ℂ}
    (hz : ‖(1 - q) * (c * z)‖ < 1) :
    QCalculus.qDeriv q (fun x ↦ qExp q (c * x)) z = c * qExp q (c * z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [QCalculus.qDeriv_zero, mul_zero, qExp_zero, mul_one]
    have hcomp : HasDerivAt (fun x : ℂ ↦ qExp q (c * x)) (1 * c) 0 := by
      have hlin : HasDerivAt (fun x : ℂ ↦ c * x) c 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
      exact HasDerivAt.comp (0 : ℂ) (by simpa using hasDerivAt_qExp_zero hq) hlin
    rw [one_mul] at hcomp
    exact hcomp.deriv
  · rw [QCalculus.qDeriv_comp_mul_left q c (qExp q) hz0, qDeriv_qExp hq hz]

/-- Classical $q \uparrow 1$ limit $e_q(z) \to e^z$ along `𝓝[<] (1 : ℝ)` for every
$z \in \mathbb{C}$. -/
theorem tendsto_qExp_nhdsLT_one (z : ℂ) :
    Tendsto (fun q : ℝ ↦ qExp (q : ℂ) z) (𝓝[<] 1) (𝓝 (Complex.exp z)) := by
  have h1q : Tendsto (fun q : ℝ ↦ (1 - q) * ‖z‖) (𝓝[<] 1) (𝓝 (0 : ℝ)) := by
    have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hsub : Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    simpa only [zero_mul] using hsub.mul_const ‖z‖
  refine (QCalculus.tendsto_inv_qPochhammerInf_mul_one_sub_nhdsLT_one z).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    h1q.eventually (gt_mem_nhds zero_lt_one)] with q hq hz_small
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  have hz_norm : ‖(1 - (q : ℂ)) * z‖ < 1 := by
    rw [norm_mul, show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (sub_pos.mpr hq.2).le]
    exact hz_small
  rw [qExp_eq_inv_qPochhammerInf hq_norm hz_norm, one_div, mul_comm z (1 - (q : ℂ))]

/-- Classical $q \uparrow 1$ limit $E_q(z) \to e^z$ along `𝓝[<] (1 : ℝ)` for every
$z \in \mathbb{C}$. -/
theorem tendsto_qExp₂_nhdsLT_one (z : ℂ) :
    Tendsto (fun q : ℝ ↦ qExp₂ (q : ℂ) z) (𝓝[<] 1) (𝓝 (Complex.exp z)) := by
  have hbase := QCalculus.tendsto_qPochhammerInf_mul_one_sub_nhdsLT_one (-z)
  rw [neg_neg] at hbase
  refine hbase.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  rw [qExp₂_eq_qPochhammerInf hq_norm z, show -(1 - (q : ℂ)) * z = -z * (1 - (q : ℂ)) by ring]

end QExponentialAnalytic

/-! ### 2. Noncommutative $q$-binomial theorem and $q$-exponential addition law -/

section NoncommQBinomial

private lemma mul_pow_of_qComm {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    {q : K} {x y : A} (hxy : y * x = q • (x * y)) :
    ∀ m : ℕ, y ^ m * x = (q ^ m) • (x * y ^ m)
  | 0 => by simp
  | m + 1 => by
    calc y ^ (m + 1) * x
        = y * (y ^ m * x) := by rw [pow_succ', mul_assoc]
      _ = y * ((q ^ m) • (x * y ^ m)) := by rw [mul_pow_of_qComm hxy m]
      _ = (q ^ m) • ((y * x) * y ^ m) := by rw [mul_smul_comm, mul_assoc]
      _ = (q ^ m) • ((q • (x * y)) * y ^ m) := by rw [hxy]
      _ = (q ^ (m + 1)) • (x * y ^ (m + 1)) := by
            rw [smul_mul_assoc, smul_smul, ← pow_succ, mul_assoc, ← pow_succ']

/-- Schützenberger's noncommutative $q$-binomial theorem: for $q$-commuting elements
$y x = q \cdot (x y)$ in any algebra `A` over a commutative semiring `K`,
$(x + y)^n = \sum_{k=0}^n \binom{n}{k}_q \cdot (x^k y^{n - k})$. -/
theorem add_pow_of_qComm {K A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    {q : K} {x y : A} (hxy : y * x = q • (x * y)) (n : ℕ) :
    (x + y) ^ n =
      ∑ k ∈ range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, sum_mul, add_comm x y]
    have hy_sum :
        (∑ k ∈ range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k)) * y) =
          ∑ k ∈ range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n + 1 - k)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [smul_mul_assoc, mul_assoc, ← pow_succ, show n - k + 1 = n + 1 - k by omega]
    have hx_sum :
        (∑ k ∈ range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k)) * x) =
          ∑ k ∈ range (n + 1),
            (q ^ (n - k) * QAnalogue.qBinom q n k) • (x ^ (k + 1) * y ^ (n - k)) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, mul_assoc (x ^ k), mul_pow_of_qComm hxy (n - k), mul_smul_comm,
        ← mul_assoc (x ^ k), ← pow_succ, smul_smul, mul_comm (QAnalogue.qBinom q n k)]
    have hsplit_rhs :
        (∑ k ∈ range (n + 1 + 1), QAnalogue.qBinom q (n + 1) k • (x ^ k * y ^ (n + 1 - k))) =
          y ^ (n + 1) +
            (∑ k ∈ range (n + 1),
              QAnalogue.qBinom q n (k + 1) • (x ^ (k + 1) * y ^ (n - k))) +
            (∑ k ∈ range (n + 1),
              (q ^ (n - k) * QAnalogue.qBinom q n k) • (x ^ (k + 1) * y ^ (n - k))) := by
      rw [sum_range_succ' _ (n + 1)]
      simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, one_smul]
      rw [add_comm _ (y ^ (n + 1)), add_assoc]
      congr 1
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [QAnalogue.qBinom_succ_succ', add_smul, show n + 1 - (k + 1) = n - k by omega]
    have hy_shift :
        (∑ k ∈ range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n + 1 - k))) =
          y ^ (n + 1) +
            ∑ k ∈ range (n + 1),
              QAnalogue.qBinom q n (k + 1) • (x ^ (k + 1) * y ^ (n - k)) := by
      rw [sum_range_succ' _ n]
      simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, one_smul]
      rw [sum_range_succ (fun k ↦ QAnalogue.qBinom q n (k + 1) • (x ^ (k + 1) * y ^ (n - k))) n,
        QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), zero_smul, add_zero, add_comm]
      congr 1
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    rw [sum_congr rfl fun k _ ↦ mul_add _ y x, sum_add_distrib, hy_sum, hx_sum, hy_shift,
      hsplit_rhs]

end NoncommQBinomial

section QExpAlgebra

/-- The Banach-algebra $q$-exponential series
$e_q(x) = \sum_{l=0}^\infty ([l]_q!)^{-1} \cdot x^l$ in a normed $\mathbb{C}$-algebra `A`. -/
@[expose] noncomputable def qExpAlg {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (q : ℂ) (x : A) : A :=
  ∑' l : ℕ, (QAnalogue.qFactorial q l)⁻¹ • x ^ l

/-- Defining series formula for `Papers.arxiv_1205_2854.qExpAlg`. -/
theorem qExpAlg_def {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (q : ℂ) (x : A) :
    qExpAlg q x = ∑' l : ℕ, (QAnalogue.qFactorial q l)⁻¹ • x ^ l := rfl

/-- Evaluation $e_q(0) = 1$ in any normed $\mathbb{C}$-algebra `A`. -/
@[simp, grind =]
theorem qExpAlg_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (q : ℂ) :
    qExpAlg q (0 : A) = 1 := by
  rw [qExpAlg_def, tsum_eq_single 0]
  · simp
  · intro l hl; rw [zero_pow hl, smul_zero]

/-- Agreement of `Papers.arxiv_1205_2854.qExpAlg` on $\mathbb{C}$ with
`Papers.arxiv_1205_2854.qExp`. -/
theorem qExpAlg_complex (q z : ℂ) : qExpAlg q z = qExp q z := by
  rw [qExpAlg_def, qExp_def]
  refine tsum_congr fun l ↦ ?_
  rw [smul_eq_mul, div_eq_inv_mul]

/-- Absolute summability of the Banach-algebra $q$-exponential series $e_q(x)$ for
$\lVert q \rVert < 1$ and $\lVert 1 - q \rVert \cdot \lVert x \rVert < 1$. -/
theorem summable_norm_qExpAlg_term {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {q : ℂ} (hq : ‖q‖ < 1) {x : A} (hx : ‖1 - q‖ * ‖x‖ < 1) :
    Summable fun l : ℕ ↦ ‖(QAnalogue.qFactorial q l)⁻¹ • x ^ l‖ := by
  have hz : ‖(1 - q) * (‖x‖ : ℂ)‖ < 1 := by
    rwa [norm_mul, Complex.norm_of_nonneg (norm_nonneg x)]
  have hmaj := (summable_nat_add_iff 1).mpr (summable_norm_qExp_term hq hz)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj
  rw [norm_smul, norm_inv, norm_div, norm_pow (‖x‖ : ℂ) (l + 1),
    Complex.norm_of_nonneg (norm_nonneg x), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos l))
    (inv_nonneg.mpr (norm_nonneg _))

/-- Noncommutative $q$-exponential addition law $e_q(x + y) = e_q(x) e_q(y)$ in a complete normed
$\mathbb{C}$-algebra `A` for $\lVert q \rVert < 1$, $q$-commuting elements $y x = q \cdot (x y)$,
$\lVert 1 - q \rVert \cdot \lVert x \rVert < 1$, and
$\lVert 1 - q \rVert \cdot \lVert y \rVert < 1$. -/
theorem qExpAlg_add_of_qComm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {q : ℂ} (hq : ‖q‖ < 1) {x y : A} (hxy : y * x = q • (x * y))
    (hx : ‖1 - q‖ * ‖x‖ < 1) (hy : ‖1 - q‖ * ‖y‖ < 1) :
    qExpAlg q (x + y) = qExpAlg q x * qExpAlg q y := by
  have hsx := summable_norm_qExpAlg_term hq hx
  have hsy := summable_norm_qExpAlg_term hq hy
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hsx hsy
  have hdiag : ∀ n : ℕ,
      (QAnalogue.qFactorial q n)⁻¹ • (x + y) ^ n =
        ∑ k ∈ range (n + 1),
          ((QAnalogue.qFactorial q k)⁻¹ • x ^ k) *
            ((QAnalogue.qFactorial q (n - k))⁻¹ • y ^ (n - k)) := fun n ↦ by
    rw [add_pow_of_qComm hxy n, smul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfk : QAnalogue.qFactorial q k ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq k
    have hfnk : QAnalogue.qFactorial q (n - k) ≠ 0 :=
      QCalculus.qFactorial_ne_zero_of_norm_lt_one hq (n - k)
    have hfn : QAnalogue.qFactorial q n ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq n
    have hbin : (QAnalogue.qFactorial q n)⁻¹ * QAnalogue.qBinom q n k =
        (QAnalogue.qFactorial q k)⁻¹ * (QAnalogue.qFactorial q (n - k))⁻¹ := by
      have hprod := QAnalogue.qBinom_mul_qFactorial q hk_le
      field_simp [hfk, hfnk, hfn]
      linear_combination hprod
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hbin, mul_smul]
  rw [qExpAlg_def, qExpAlg_def, qExpAlg_def]
  exact (hcauchy.congr_fun hdiag).tsum_eq

section MatrixWitness

open scoped Matrix.Norms.Operator

/-- Concrete noncommutative $2 \times 2$ complex matrix witness for the $q$-commuting addition law
at $q = 1 / 2$: there exist $x, y \in M_2(\mathbb{C})$ (equipped with the $L^\infty$ operator
norm) satisfying $y x = (1 / 2) \cdot (x y)$, $x y \ne y x$,
$\lVert 1 - 1 / 2 \rVert \cdot \lVert x \rVert < 1$,
$\lVert 1 - 1 / 2 \rVert \cdot \lVert y \rVert < 1$, and
$e_{1/2}(x + y) = e_{1/2}(x) e_{1/2}(y)$. -/
theorem exists_noncomm_matrix_qComm_qExpAlg_add :
    ∃ x y : Matrix (Fin 2) (Fin 2) ℂ,
      y * x = (1 / 2 : ℂ) • (x * y) ∧
      x * y ≠ y * x ∧
      ‖(1 : ℂ) - (1 / 2 : ℂ)‖ * ‖x‖ < 1 ∧
      ‖(1 : ℂ) - (1 / 2 : ℂ)‖ * ‖y‖ < 1 ∧
      qExpAlg (1 / 2 : ℂ) (x + y) =
        qExpAlg (1 / 2 : ℂ) x * qExpAlg (1 / 2 : ℂ) y := by
  let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (1 / 2 : ℂ) else if i = 1 ∧ j = 1 then (1 / 4 : ℂ) else 0
  let y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (1 / 2 : ℂ) else 0
  have hcomm : y * x = (1 / 2 : ℂ) • (x * y) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, Matrix.mul_apply]; norm_num
  have hne : x * y ≠ y * x := by
    intro h; have h01 := congr_fun (congr_fun h 0) 1; simp [x, y, Matrix.mul_apply] at h01
  have hnorm_x : ‖x‖ ≤ (1 / 2 : ℝ) := by
    rw [Matrix.linfty_opNorm_def]
    have hle : ((univ : Finset (Fin 2)).sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖x i j‖₊) ≤
        (1 / 2 : NNReal) := by
      refine Finset.sup_le fun i _ ↦ ?_; fin_cases i <;> simp [x, Fin.sum_univ_two]; norm_num
    exact_mod_cast hle
  have hnorm_y : ‖y‖ ≤ (1 / 2 : ℝ) := by
    rw [Matrix.linfty_opNorm_def]
    have hle : ((univ : Finset (Fin 2)).sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖y i j‖₊) ≤
        (1 / 2 : NNReal) := by
      refine Finset.sup_le fun i _ ↦ ?_; fin_cases i <;> simp [y, Fin.sum_univ_two]
    exact_mod_cast hle
  have h1q : ‖(1 : ℂ) - (1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hx_lt : ‖(1 : ℂ) - (1 / 2 : ℂ)‖ * ‖x‖ < 1 := by rw [h1q]; linarith
  have hy_lt : ‖(1 : ℂ) - (1 / 2 : ℂ)‖ * ‖y‖ < 1 := by rw [h1q]; linarith
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact ⟨x, y, hcomm, hne, hx_lt, hy_lt, qExpAlg_add_of_qComm hq hcomm hx_lt hy_lt⟩

end MatrixWitness

end QExpAlgebra

/-! ### 3. Iterated $q$-derivatives of monomials and Jackson $q$-integrals of powers -/

section IteratedQDerivAndJacksonPow

private lemma qDeriv_const_mul_everywhere (q c : ℂ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (x : ℂ) :
    QCalculus.qDeriv q (fun t ↦ c * f t) x = c * QCalculus.qDeriv q f x := by
  by_cases hx : x = 0
  · subst hx
    rw [QCalculus.qDeriv_zero, QCalculus.qDeriv_zero, (hf.hasDerivAt.const_mul c).deriv,
      hf.hasDerivAt.deriv]
  · exact QCalculus.qDeriv_const_mul q c f hx

/-- Iterated $q$-derivative of a monomial on $\mathbb{C}$: for $q \ne 1$ and $n, k \in \mathbb{N}$,
$(D_q^{[k]} (t \mapsto t^n))(x) = \binom{n}{k}_q [k]_q! \, x^{n - k}$ if $k \le n$ and $0$ if
$n < k$ (captured uniformly by $\binom{n}{k}_q [k]_q! \, x^{n - k}$ since $\binom{n}{k}_q = 0$
for $n < k$). -/
theorem iterate_qDeriv_pow {q : ℂ} (hq : q ≠ 1) (n k : ℕ) (x : ℂ) :
    (QCalculus.qDeriv q)^[k] (fun t ↦ t ^ n) x =
      QAnalogue.qBinom q n k * QAnalogue.qFactorial q k * x ^ (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hpow_diff : DifferentiableAt ℂ (fun t : ℂ ↦ t ^ (n - k)) 0 :=
      differentiableAt_id.fun_pow (n - k)
    rw [Function.iterate_succ_apply', show (QCalculus.qDeriv q)^[k] (fun t ↦ t ^ n) =
        fun t ↦ (QAnalogue.qBinom q n k * QAnalogue.qFactorial q k) * t ^ (n - k) from
      funext ih,
      qDeriv_const_mul_everywhere q _ hpow_diff x,
      QCalculus.qDeriv_pow hq (n - k) x, Nat.sub_sub]
    rcases le_or_gt (k + 1) n with hkn | hlt
    · have hk_lt : k < n := hkn
      obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      have habs : QAnalogue.qBinom q n k * QAnalogue.qInt q (n - k) =
          QAnalogue.qBinom q n (k + 1) * QAnalogue.qInt q (k + 1) := by
        rw [hd]
        calc QAnalogue.qBinom q (d + 1) k * QAnalogue.qInt q (d + 1 - k)
            = QAnalogue.qInt q (d + 1) * QAnalogue.qBinom q d k :=
              QAnalogue.qBinom_mul_qInt_sub q d k
          _ = QAnalogue.qBinom q (d + 1) (k + 1) * QAnalogue.qInt q (k + 1) :=
              (QAnalogue.qBinom_succ_mul_qInt q d k).symm
      calc QAnalogue.qBinom q n k * QAnalogue.qFactorial q k *
              (QAnalogue.qInt q (n - k) * x ^ (n - (k + 1)))
          = (QAnalogue.qBinom q n k * QAnalogue.qInt q (n - k)) *
              QAnalogue.qFactorial q k * x ^ (n - (k + 1)) := by ring
        _ = QAnalogue.qBinom q n (k + 1) *
              (QAnalogue.qFactorial q k * QAnalogue.qInt q (k + 1)) * x ^ (n - (k + 1)) := by
              rw [habs]; ring
        _ = QAnalogue.qBinom q n (k + 1) * QAnalogue.qFactorial q (k + 1) *
              x ^ (n - (k + 1)) := by rw [QAnalogue.qFactorial_succ]
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hnk
      · simp
      · rw [QAnalogue.qBinom_eq_zero_of_lt q hnk, QAnalogue.qBinom_eq_zero_of_lt q hlt]
        simp

/-- Self-order iterated $q$-derivative of a monomial: for $q \ne 1$ and $n \in \mathbb{N}$,
$(D_q^{[n]} (t \mapsto t^n))(x) = [n]_q!$. -/
theorem iterate_qDeriv_pow_self {q : ℂ} (hq : q ≠ 1) (n : ℕ) (x : ℂ) :
    (QCalculus.qDeriv q)^[n] (fun t ↦ t ^ n) x = QAnalogue.qFactorial q n := by
  rw [iterate_qDeriv_pow hq n n x, QAnalogue.qBinom_self, Nat.sub_self, pow_zero, one_mul, mul_one]

/-- Jackson $q$-integral of a monomial $\int_0^x \xi^n\,d_q\xi = \frac{x^{n + 1}}{[n + 1]_q}$
for $\lVert q \rVert < 1$, $n \in \mathbb{N}$, and $x \in \mathbb{C}$. -/
theorem jacksonIntegral_pow {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) (x : ℂ) :
    QCalculus.jacksonIntegral q (fun ξ ↦ ξ ^ n) x =
      x ^ (n + 1) / QAnalogue.qInt q (n + 1) := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hqn : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqn; exact lt_irrefl 1 hqn
  have hterm : (fun k : ℕ ↦ q ^ k * (x * q ^ k) ^ n) =
      fun k : ℕ ↦ x ^ n * (q ^ (n + 1)) ^ k := funext fun k ↦ by
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_succ' q n, mul_pow]
    ring
  rw [QCalculus.jacksonIntegral_def, hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqn,
    QCalculus.qInt_eq_one_sub_pow_div hq1, pow_succ x n]
  field_simp [h1q, h1qn]

/-- Jackson $q$-integral of a complex power on $[0, 1]_q$: for $0 < q < 1$ and
$\mathrm{Re}(z) > 0$, $\int_0^1 t^{z - 1}\,d_q t = \frac{1}{[z]_q}$. -/
theorem jacksonIntegral_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    QCalculus.jacksonIntegral (q : ℂ) (fun t ↦ t ^ (z - 1)) 1 =
      1 / QCalculus.qNumber (q : ℂ) z := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hqz_norm : ‖(q : ℂ) ^ z‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 hz
  have h1qz_ne : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqz_norm; exact lt_irrefl 1 hqz_norm
  have hterm : (fun k : ℕ ↦ (q : ℂ) ^ k * (1 * (q : ℂ) ^ k) ^ (z - 1)) =
      fun k : ℕ ↦ ((q : ℂ) ^ z) ^ k := funext fun k ↦ by
    rw [one_mul]
    have hc : ((q : ℂ) ^ k) ^ (z - 1) = ((q : ℂ) ^ (z - 1)) ^ k := by
      have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq0.le
      rw [← Complex.cpow_nat_mul' (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le]),
        mul_comm (k : ℂ) (z - 1), Complex.cpow_mul_nat]
    rw [hc, ← mul_pow]
    congr 1
    calc (q : ℂ) * (q : ℂ) ^ (z - 1)
        = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (z - 1) := by rw [Complex.cpow_one]
      _ = (q : ℂ) ^ (1 + (z - 1)) := (Complex.cpow_add 1 (z - 1) hq_ne).symm
      _ = (q : ℂ) ^ z := by rw [add_sub_cancel]
  rw [QCalculus.jacksonIntegral_def, mul_one, hterm, tsum_geometric_of_norm_lt_one hqz_norm,
    QCalculus.qNumber_def]
  field_simp [h1q_ne, h1qz_ne]

end IteratedQDerivAndJacksonPow

/-! ### 4. Improper Jackson $q$-integrals, $q$-Mellin transform, and $q$-Gamma integrals -/

section ImproperJacksonAndQMellin

/-- The bilateral improper Jackson $q$-integral on $[0, \infty)_q = \{q^n : n \in \mathbb{Z}\}$:
$\int_0^\infty f(t)\,d_q t = (1 - q) \sum_{n \in \mathbb{Z}} q^n f(q^n)$. -/
@[expose] noncomputable def jacksonIntegralInf (q : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) * ∑' n : ℤ, ((q : ℂ) ^ n) * f (q ^ n)

/-- Defining bilateral `tsum` formula for `Papers.arxiv_1205_2854.jacksonIntegralInf`. -/
theorem jacksonIntegralInf_def (q : ℝ) (f : ℝ → ℂ) :
    jacksonIntegralInf q f = ((1 - q : ℝ) : ℂ) * ∑' n : ℤ, ((q : ℂ) ^ n) * f (q ^ n) := rfl

/-- Evaluation of `Papers.arxiv_1205_2854.jacksonIntegralInf` on the zero function. -/
@[simp, grind =]
theorem jacksonIntegralInf_zero (q : ℝ) : jacksonIntegralInf q (fun _ ↦ 0) = 0 := by
  simp [jacksonIntegralInf_def]

/-- The upper improper Jackson $q$-integral on
$[1, \infty)_q = \{q^{-(m + 1)} : m \in \mathbb{N}\}$:
$\int_1^\infty f(t)\,d_q t = (1 - q) \sum_{m=0}^\infty q^{-(m + 1)} f(q^{-(m + 1)})$. -/
@[expose] noncomputable def jacksonIntegralFromOne (q : ℝ) (f : ℝ → ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) * ∑' m : ℕ, ((q : ℂ) ^ (-(m + 1 : ℤ))) * f (q ^ (-(m + 1 : ℤ)))

/-- Defining `tsum` formula for `Papers.arxiv_1205_2854.jacksonIntegralFromOne`. -/
theorem jacksonIntegralFromOne_def (q : ℝ) (f : ℝ → ℂ) :
    jacksonIntegralFromOne q f =
      ((1 - q : ℝ) : ℂ) * ∑' m : ℕ, ((q : ℂ) ^ (-(m + 1 : ℤ))) * f (q ^ (-(m + 1 : ℤ))) := rfl

/-- Evaluation of `Papers.arxiv_1205_2854.jacksonIntegralFromOne` on the zero function. -/
@[simp, grind =]
theorem jacksonIntegralFromOne_zero (q : ℝ) : jacksonIntegralFromOne q (fun _ ↦ 0) = 0 := by
  simp [jacksonIntegralFromOne_def]

/-- The $q$-Mellin transform on $\mathbb{R}_{q, +}$:
$M_q(f)(s) = \int_0^\infty t^{s - 1} f(t)\,d_q t$. -/
@[expose] noncomputable def qMellin (q : ℝ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  jacksonIntegralInf q (fun t ↦ (t : ℂ) ^ (s - 1) * f t)

/-- Defining formula for `Papers.arxiv_1205_2854.qMellin` in terms of
`Papers.arxiv_1205_2854.jacksonIntegralInf`. -/
theorem qMellin_def (q : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    qMellin q f s = jacksonIntegralInf q (fun t ↦ (t : ℂ) ^ (s - 1) * f t) := rfl

/-- Evaluation of `Papers.arxiv_1205_2854.qMellin` on the zero function. -/
@[simp, grind =]
theorem qMellin_zero (q : ℝ) (s : ℂ) : qMellin q (fun _ ↦ 0) s = 0 := by simp [qMellin_def]

/-- Splitting of the improper Jackson $q$-integral at $1$: when the bilateral lattice series is
summable, $\int_0^\infty f(t)\,d_q t = (1 - q) \sum_{n=0}^\infty q^n f(q^n) + \int_1^\infty
f(t)\,d_q t$. -/
theorem jacksonIntegralInf_eq_add {q : ℝ} {f : ℝ → ℂ}
    (hs : Summable fun n : ℤ ↦ ((q : ℂ) ^ n) * f (q ^ n)) :
    jacksonIntegralInf q f =
      ((1 - q : ℝ) : ℂ) * (∑' n : ℕ, (q : ℂ) ^ n * f (q ^ n)) +
        jacksonIntegralFromOne q f := by
  have hs1 : Summable fun n : ℕ ↦ ((q : ℂ) ^ (n : ℤ)) * f (q ^ (n : ℤ)) :=
    hs.comp_injective Nat.cast_injective
  have hs2 : Summable fun m : ℕ ↦ ((q : ℂ) ^ (-(m + 1 : ℤ))) * f (q ^ (-(m + 1 : ℤ))) :=
    hs.comp_injective (@Int.negSucc.inj)
  rw [jacksonIntegralInf_def, jacksonIntegralFromOne_def, tsum_of_nat_of_neg_add_one hs1 hs2,
    mul_add]
  refine congrArg (· + _) (congrArg (((1 - q : ℝ) : ℂ) * ·) ?_)
  refine tsum_congr fun n ↦ ?_
  rw [zpow_natCast, zpow_natCast]

/-- Lattice-scaling covariance of `qMellin` under $t \mapsto q^m t$: for $0 < q$,
$m \in \mathbb{Z}$, and any $f : \mathbb{R} \to \mathbb{C}$,
$M_q(t \mapsto f(q^m t))(s) = (q^m)^{-s} M_q(f)(s)$. -/
theorem qMellin_comp_zpow_mul {q : ℝ} (hq0 : 0 < q) (m : ℤ) (f : ℝ → ℂ) (s : ℂ) :
    qMellin q (fun t ↦ f (q ^ m * t)) s =
      (((q ^ m : ℝ) : ℂ) ^ (-s)) * qMellin q f s := by
  have hqm_pos : 0 < q ^ m := zpow_pos hq0 m
  have hqm_ne : ((q ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqm_pos.ne'
  rw [qMellin_def, qMellin_def, jacksonIntegralInf_def, jacksonIntegralInf_def,
    mul_left_comm (((q ^ m : ℝ) : ℂ) ^ (-s))]
  congr 1
  rw [← tsum_mul_left, ← (Equiv.addLeft m).tsum_eq (fun k : ℤ ↦
    (((q ^ m : ℝ) : ℂ) ^ (-s)) *
      ((q : ℂ) ^ k * (((q ^ k : ℝ) : ℂ) ^ (s - 1) * f (q ^ k))))]
  refine tsum_congr fun n ↦ ?_
  have hn_pos : 0 < q ^ n := zpow_pos hq0 n
  have hadd_zpow : q ^ m * q ^ n = q ^ (m + n) := (zpow_add₀ hq0.ne' m n).symm
  have hcpow_prod :
      (((q ^ m : ℝ) : ℂ) ^ (-s)) * (((q ^ (m + n) : ℝ) : ℂ) ^ (s - 1)) =
        (((q ^ m : ℝ) : ℂ))⁻¹ * (((q ^ n : ℝ) : ℂ) ^ (s - 1)) := by
    rw [← hadd_zpow, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hqm_pos.le hn_pos.le (s - 1), ← mul_assoc,
      ← Complex.cpow_add (-s) (s - 1) hqm_ne, show -s + (s - 1) = -1 by ring,
      Complex.cpow_neg_one]
  change (q : ℂ) ^ n * (((q ^ n : ℝ) : ℂ) ^ (s - 1) * f (q ^ m * q ^ n)) =
    (((q ^ m : ℝ) : ℂ) ^ (-s)) *
      ((q : ℂ) ^ (m + n) * (((q ^ (m + n) : ℝ) : ℂ) ^ (s - 1) * f (q ^ (m + n))))
  rw [hadd_zpow, zpow_add₀ (Complex.ofReal_ne_zero.mpr hq0.ne') m n]
  calc (q : ℂ) ^ n * (((q ^ n : ℝ) : ℂ) ^ (s - 1) * f (q ^ (m + n)))
      = ((q : ℂ) ^ m * (q : ℂ) ^ n) *
          ((((q ^ m : ℝ) : ℂ))⁻¹ * (((q ^ n : ℝ) : ℂ) ^ (s - 1)) * f (q ^ (m + n))) := by
        rw [Complex.ofReal_zpow q m]
        field_simp [zpow_ne_zero m (Complex.ofReal_ne_zero.mpr hq0.ne')]
    _ = (((q ^ m : ℝ) : ℂ) ^ (-s)) *
          (((q : ℂ) ^ m * (q : ℂ) ^ n) *
            ((((q ^ (m + n) : ℝ) : ℂ) ^ (s - 1)) * f (q ^ (m + n)))) := by
        rw [← hcpow_prod]; ring

private lemma cpow_ofReal_pow_eq_pow {x : ℝ} (hx : 0 < x) (w : ℂ) (n : ℕ) :
    (((x ^ n : ℝ) : ℂ)) ^ w = ((x : ℂ) ^ w) ^ n := by
  have harg : (x : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hx.le
  rw [Complex.ofReal_pow, ← Complex.cpow_nat_mul' (by simp [harg, Real.pi_pos])
    (by simp [harg, Real.pi_pos.le]), mul_comm (n : ℂ) w, Complex.cpow_mul_nat]

/-- Jackson's finite-top $q$-integral representation of `QCalculus.qGamma`:
for $0 < q < 1$ and $\mathrm{Re}(s) > 0$,
$\Gamma_q(s) = \int_0^{1 / (1 - q)} t^{s - 1} E_q(-q t)\,d_q t$. -/
theorem qGamma_eq_jacksonIntegral {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : 0 < s.re) :
    QCalculus.qGamma q s =
      QCalculus.jacksonIntegral (q : ℂ)
        (fun t ↦ t ^ (s - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * t)) (((1 - q : ℝ) : ℂ)⁻¹) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1q_pos.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hqs_norm : ‖(q : ℂ) ^ s‖ < 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one hq0.le hq1 hs
  have hlead : (1 - (q : ℂ)) * (((1 - q : ℝ) : ℂ)⁻¹) = 1 := by
    rw [show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl, mul_inv_cancel₀ h1q_ne]
  have hterm : ∀ n : ℕ,
      (q : ℂ) ^ n *
          (((((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n) ^ (s - 1)) *
            qExp₂ (q : ℂ) (-(q : ℂ) * (((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n))) =
        (((1 - q : ℝ) : ℂ) ^ (1 - s) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) *
          (((q : ℂ) ^ s) ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) := fun n ↦ by
    have hsplit_cpow :
        ((((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n) ^ (s - 1)) =
          (((1 - q : ℝ) : ℂ) ^ (1 - s)) * (((q : ℂ) ^ (s - 1)) ^ n) := by
      have h1 : (((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n) =
          ((((1 - q)⁻¹ : ℝ) : ℂ) * (((q ^ n : ℝ) : ℂ))) := by push_cast; rfl
      rw [h1, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr h1q_pos.le) (pow_nonneg hq0.le n),
        cpow_ofReal_pow_eq_pow hq0 (s - 1) n]
      congr 1
      rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg h1q_pos.le, ← Complex.cpow_neg,
        neg_sub]
    have hq_combine : (q : ℂ) ^ n * ((q : ℂ) ^ (s - 1)) ^ n = ((q : ℂ) ^ s) ^ n := by
      rw [← mul_pow]
      congr 1
      calc (q : ℂ) * (q : ℂ) ^ (s - 1)
          = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
        _ = (q : ℂ) ^ (1 + (s - 1)) := (Complex.cpow_add 1 (s - 1) hq_ne).symm
        _ = (q : ℂ) ^ s := by rw [add_sub_cancel]
    have hexp2 :
        qExp₂ (q : ℂ) (-(q : ℂ) * (((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n)) =
          TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ n) (q : ℂ) := by
      rw [qExp₂_eq_qPochhammerInf hq_norm]
      congr 1
      rw [show -(1 - (q : ℂ)) * (-(q : ℂ) * (((1 - q : ℝ) : ℂ)⁻¹ * (q : ℂ) ^ n)) =
          ((1 - (q : ℂ)) * (((1 - q : ℝ) : ℂ)⁻¹)) * ((q : ℂ) * (q : ℂ) ^ n) by ring,
        hlead, one_mul]
    have hpoch := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm (q : ℂ) n
    have hqn_ne : TauCeti.qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
    rw [hsplit_cpow, hexp2]
    calc (q : ℂ) ^ n *
            ((((1 - q : ℝ) : ℂ) ^ (1 - s) * ((q : ℂ) ^ (s - 1)) ^ n) *
              TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ n) (q : ℂ))
        = ((1 - q : ℝ) : ℂ) ^ (1 - s) * ((q : ℂ) ^ n * ((q : ℂ) ^ (s - 1)) ^ n) *
            (TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
              TauCeti.qPochhammerInf ((q : ℂ) * (q : ℂ) ^ n) (q : ℂ) /
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) := by
          rw [mul_div_cancel_left₀ _ hqn_ne]; ring
      _ = (((1 - q : ℝ) : ℂ) ^ (1 - s) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) *
            (((q : ℂ) ^ s) ^ n / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) := by
          rw [hq_combine, ← hpoch]; ring
  rw [QCalculus.jacksonIntegral_def, hlead, one_mul, tsum_congr hterm, tsum_mul_left,
    QCalculus.tsum_inv_qPochhammer_mul_pow hq_norm hqs_norm, QCalculus.qGamma_def, mul_one_div]

/-- Equivalence between the logarithmic lattice-alignment condition
$\frac{\log(1 - q)}{\log q} = k$ and $1 - q = q^k$ for $0 < q < 1$ and $k \in \mathbb{Z}$. -/
theorem one_sub_eq_zpow_iff_log_div_log_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℤ) :
    Real.log (1 - q) / Real.log q = (k : ℝ) ↔ 1 - q = q ^ k := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hlogq_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne
  rw [div_eq_iff hlogq_ne]
  constructor
  · intro hlog
    have hexp := congrArg Real.exp hlog
    rwa [Real.exp_log h1q_pos, mul_comm, ← Real.rpow_def_of_pos hq0, Real.rpow_intCast] at hexp
  · intro hpow
    rw [hpow, Real.log_zpow, mul_comm]

private lemma one_le_of_one_sub_eq_zpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ}
    (hk : 1 - q = q ^ k) : 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hk_nonpos : k ≤ 0 := by omega
  have hge1 : 1 ≤ q ^ k := one_le_zpow_of_nonpos₀ hq0 hq1.le hk_nonpos
  linarith

private lemma qExp₂_neg_mul_zpow_eq_zero_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ}
    (hk : 1 - q = q ^ k) {n : ℤ} (hn : n < -k) :
    qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ n : ℝ) : ℂ)) = 0 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k + n + 1 = -(r : ℤ) := ⟨(-(k + n + 1)).toNat, by omega⟩
  rw [qExp₂_eq_qPochhammerInf hq_norm]
  have harg : -(1 - (q : ℂ)) * (-(q : ℂ) * ((q ^ n : ℝ) : ℂ)) = (q : ℂ) ^ (k + n + 1) := by
    have hreal : (1 - q) * (q * q ^ n) = q ^ (k + n + 1) := by
      calc (1 - q) * (q * q ^ n)
          = q ^ k * q ^ (1 : ℤ) * q ^ n := by rw [hk, zpow_one]; ring
        _ = q ^ (k + n + 1) := by
              rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', show k + 1 + n = k + n + 1 by omega]
    calc -(1 - (q : ℂ)) * (-(q : ℂ) * ((q ^ n : ℝ) : ℂ))
        = (((1 - q) * (q * q ^ n) : ℝ) : ℂ) := by push_cast; ring
      _ = (((q ^ (k + n + 1) : ℝ) : ℂ)) := by rw [hreal]
      _ = (q : ℂ) ^ (k + n + 1) := Complex.ofReal_zpow q (k + n + 1)
  rw [harg, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm ((q : ℂ) ^ (k + n + 1)) (r + 1)]
  refine mul_eq_zero_of_left ?_ _
  rw [TauCeti.qPochhammer_eq_zero_iff]
  refine ⟨r, Nat.lt_succ_self r, ?_⟩
  rw [← zpow_natCast (q : ℂ) r, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hq0.ne'),
    show k + n + 1 + (r : ℤ) = 0 by omega, zpow_zero]

/-- When $0 < q < 1$ and $1 - q = q^k$ for $k \in \mathbb{Z}$, the upper improper Jackson
$q$-integral $\int_1^\infty t^{s - 1} E_q(-q t)\,d_q t$ truncates to a finite sum over
`Finset.range k.toNat` for all $s \in \mathbb{C}$ (and hence defines an entire function of $s$). -/
theorem jacksonIntegralFromOne_qExp₂_eq_finset_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℤ} (hk : 1 - q = q ^ k) (s : ℂ) :
    jacksonIntegralFromOne q
        (fun t ↦ (t : ℂ) ^ (s - 1) * qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ))) =
      ((1 - q : ℝ) : ℂ) *
        ∑ m ∈ range k.toNat,
          (q : ℂ) ^ (-(m + 1 : ℤ)) *
            ((((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ) ^ (s - 1)) *
              qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ))) := by
  have hk_pos : 1 ≤ k := one_le_of_one_sub_eq_zpow hq0 hq1 hk
  rw [jacksonIntegralFromOne_def]
  congr 1
  refine tsum_eq_sum fun m hm ↦ ?_
  have hm_ge : k.toNat ≤ m := not_lt.mp (hm ∘ mem_range.mpr)
  have hn_lt : -(m + 1 : ℤ) < -k := by omega
  rw [qExp₂_neg_mul_zpow_eq_zero_of_lt hq0 hq1 hk hn_lt, mul_zero, mul_zero]

/-- Improper Jackson $q$-integral and $q$-Mellin representation of `QCalculus.qGamma`:
for $0 < q < 1$, $k \in \mathbb{Z}$ with $\frac{\log(1 - q)}{\log q} = k$, and $\mathrm{Re}(s) > 0$,
$\Gamma_q(s) = M_q(t \mapsto E_q(-q t))(s) = \int_0^\infty t^{s - 1} E_q(-q t)\,d_q t$. -/
theorem qGamma_eq_jacksonIntegralInf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ}
    (hk : Real.log (1 - q) / Real.log q = k) {s : ℂ} (hs : 0 < s.re) :
    QCalculus.qGamma q s =
      qMellin q (fun t ↦ qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ))) s := by
  have hk_pow : 1 - q = q ^ k := (one_sub_eq_zpow_iff_log_div_log_eq hq0 hq1 k).mp hk
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hinv_zpow : (1 - q)⁻¹ = q ^ (-k) := by rw [hk_pow, zpow_neg]
  have hinv_cast : (((1 - q : ℝ) : ℂ)⁻¹) = (q : ℂ) ^ (-k) := by
    rw [← Complex.ofReal_inv, hinv_zpow, Complex.ofReal_zpow]
  rw [qGamma_eq_jacksonIntegral hq0 hq1 hs, QCalculus.jacksonIntegral_def, qMellin_def,
    jacksonIntegralInf_def, show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
    mul_inv_cancel₀ h1q_ne, one_mul]
  let g : ℤ → ℂ := fun m ↦ ((1 - q : ℝ) : ℂ) *
    ((q : ℂ) ^ m * ((((q ^ m : ℝ) : ℂ) ^ (s - 1)) * qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ m : ℝ) : ℂ))))
  have hg_rewrite : ((1 - q : ℝ) : ℂ) * (∑' m : ℤ, (q : ℂ) ^ m *
      ((((q ^ m : ℝ) : ℂ) ^ (s - 1)) * qExp₂ (q : ℂ) (-(q : ℂ) * ((q ^ m : ℝ) : ℂ)))) =
      ∑' m : ℤ, g m := by rw [← tsum_mul_left]
  rw [hg_rewrite]
  let φ : ℕ → ℤ := fun n ↦ -k + (n : ℤ)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by dsimp only [φ] at hab; omega
  have htsum_eq : ∑' m : ℤ, g m = ∑' n : ℕ, g (φ n) := by
    refine (hφ_inj.tsum_eq fun m hm ↦ ?_).symm
    rcases le_or_gt (-k) m with hge | hlt
    · exact ⟨(m + k).toNat, by dsimp only [φ]; omega⟩
    · exfalso; apply hm; dsimp only [g]
      rw [qExp₂_neg_mul_zpow_eq_zero_of_lt hq0 hq1 hk_pow hlt, mul_zero, mul_zero, mul_zero]
  rw [htsum_eq]; refine tsum_congr fun n ↦ ?_; dsimp only [g, φ]
  have hpow_phi_real : q ^ (-k + (n : ℤ)) = (1 - q)⁻¹ * q ^ n := by
    rw [zpow_add₀ hq0.ne', ← hinv_zpow, zpow_natCast]
  have hpow_phi_c : (q : ℂ) ^ (-k + (n : ℤ)) = (((1 - q : ℝ) : ℂ)⁻¹) * (q : ℂ) ^ n := by
    rw [zpow_add₀ (Complex.ofReal_ne_zero.mpr hq0.ne'), ← hinv_cast, zpow_natCast]
  have h1 : (((q ^ (-k + (n : ℤ)) : ℝ) : ℂ)) = (((1 - q : ℝ) : ℂ)⁻¹) * (q : ℂ) ^ n := by
    rw [hpow_phi_real]; push_cast; rfl
  rw [hpow_phi_c, h1, mul_assoc (((1 - q : ℝ) : ℂ)⁻¹),
    ← mul_assoc ((1 - q : ℝ) : ℂ) (((1 - q : ℝ) : ℂ)⁻¹), mul_inv_cancel₀ h1q_ne, one_mul]

/-- Non-vacuity existence witness for the lattice-alignment condition
$\frac{\log(1 - q)}{\log q} = k$ at $k = 2$: the inverse golden ratio
$q = (\sqrt{5} - 1) / 2 \in (0, 1)$ satisfies $\frac{\log(1 - q)}{\log q} = 2$ and
$M_q(t \mapsto E_q(-q t))(1) = 1$. -/
theorem exists_q_log_one_sub_div_log_eq_two :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Real.log (1 - q) / Real.log q = (2 : ℤ) ∧
      qMellin q (fun t ↦ qExp₂ (q : ℂ) (-(q : ℂ) * (t : ℂ))) 1 = 1 := by
  let q : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hpow : 1 - q = q ^ (2 : ℤ) := by rw [zpow_two]; dsimp only [q]; nlinarith [hsq5]
  have hlog : Real.log (1 - q) / Real.log q = ((2 : ℤ) : ℝ) :=
    (one_sub_eq_zpow_iff_log_div_log_eq hq0 hq1 2).mpr hpow
  refine ⟨q, hq0, hq1, hlog, ?_⟩
  rw [← qGamma_eq_jacksonIntegralInf hq0 hq1 hlog (by simp), QCalculus.qGamma_one hq0 hq1]

end ImproperJacksonAndQMellin

end Papers.arxiv_1205_2854

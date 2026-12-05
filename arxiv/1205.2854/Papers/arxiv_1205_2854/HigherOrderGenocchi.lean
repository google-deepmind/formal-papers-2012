module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, "A new family of q-analogue of Genocchi numbers
and polynomials of higher order", arXiv:1205.2854 (v1), https://arxiv.org/abs/1205.2854.
Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues

/-!
# Classical Higher-Order Genocchi Polynomials and $q$-Hurwitz-Zeta Interpolation

This module develops the classical higher-order Euler and Genocchi numbers and polynomials
$E_n^{(\alpha)}(X), G_n^{(\alpha)}(X) \in \mathbb{Q}[X]$ via their formal exponential generating
series over commutative $\mathbb{Q}$-algebras, constructs the meromorphically continued alternating
Hurwitz zeta function $\eta_H(z, x)$ and multiple alternating Hurwitz zeta function
$\zeta_E^{(\alpha)}(z, x)$ for all $x > 0$, and formalizes the $q$-Hurwitz-Zeta type function
$\Im_q(z, x : \alpha)$ (Definition 1) together with its corrected negative-integer interpolation
formula (Theorem 2.11) for `main.tex` (`arXiv:1205.2854v1`, Section 2, lines 507–526 and 681–725).

## Main declarations

- `Papers.arxiv_1205_2854.isUnit_exp_add_one`, `Papers.arxiv_1205_2854.unitTwo`,
  `Papers.arxiv_1205_2854.expAddOneInv`, `Papers.arxiv_1205_2854.higherEulerSeries`,
  `Papers.arxiv_1205_2854.higherGenocchiSeries`, `Papers.arxiv_1205_2854.higherEulerNumber`,
  `Papers.arxiv_1205_2854.higherGenocchiNumber`, `Papers.arxiv_1205_2854.higherEulerPoly`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly`: formal exponential generating series and classical
  higher-order Euler and Genocchi numbers and polynomials.
- `Papers.arxiv_1205_2854.coeff_higherEulerSeries`,
  `Papers.arxiv_1205_2854.coeff_higherGenocchiSeries`,
  `Papers.arxiv_1205_2854.higherGenocchiSeries_eq_X_pow_mul_higherEulerSeries`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly_eq_zero_of_lt`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly_add`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly_one`,
  `Papers.arxiv_1205_2854.higherEulerPoly_one`,
  `Papers.arxiv_1205_2854.derivative_higherGenocchiPoly`,
  `Papers.arxiv_1205_2854.higherEulerPoly_succ_order`,
  `Papers.arxiv_1205_2854.higherEulerPoly_comp_X_add_one_add`,
  `Papers.arxiv_1205_2854.aeval_higherEulerPoly_add_one_add`: structural, order-raising, shift,
  and derivative identities for higher-order polynomials.
- `Papers.arxiv_1205_2854.altHurwitzZetaUnit`, `Papers.arxiv_1205_2854.altHurwitzZeta`,
  `Papers.arxiv_1205_2854.altHurwitzZeta_eq_tsum`,
  `Papers.arxiv_1205_2854.altHurwitzZeta_neg_nat`,
  `Papers.arxiv_1205_2854.altHurwitzZeta_one_eq_dirichletEta`: alternating Hurwitz zeta
  continuation on $x > 0$, Dirichlet series for $\mathrm{Re}(z) > 1$, Euler polynomial values at
  $-n$ ($n \ge 1$), and specialization at $x = 1$ to `dirichletEta`.
- `Papers.arxiv_1205_2854.altMultipleHurwitzZeta`,
  `Papers.arxiv_1205_2854.altMultipleHurwitzZeta_eq_tsum_nat`,
  `Papers.arxiv_1205_2854.altMultipleHurwitzZeta_eq_tsum`,
  `Papers.arxiv_1205_2854.altMultipleHurwitzZeta_neg_nat`: multiple alternating Hurwitz zeta
  function, negative-binomial and multi-index series on $\mathrm{Re}(z) > \alpha$, and higher-order
  Euler polynomial values at $-n$ ($n \ge 1$).
- `Papers.arxiv_1205_2854.qHurwitzZeta`, `Papers.arxiv_1205_2854.qHurwitzZeta_eq_tsum`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_one_one`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_two_one`: the paper's $q$-Hurwitz-Zeta type function
  $\Im_q(z, x : \alpha)$, its multiple series representation, corrected negative-integer
  interpolation via classical `higherGenocchiPoly`, and explicit values at
  $(z, x, \alpha) = (-1, 1, 1)$ and $(-2, 1, 1)$.

## Source correspondence

- `main.tex` (`arXiv:1205.2854v1`, Section 2, Corollary 2.8, lines 507–526, classical higher-order
  Genocchi generating function $\sum_{n=0}^\infty G_n^{(\alpha)}(x) \frac{t^n}{n!} =
  (\frac{2t}{e^t + 1})^\alpha e^{xt}$): `Papers.arxiv_1205_2854.higherEulerSeries`,
  `Papers.arxiv_1205_2854.higherGenocchiSeries`, `Papers.arxiv_1205_2854.higherEulerNumber`,
  `Papers.arxiv_1205_2854.higherGenocchiNumber`, `Papers.arxiv_1205_2854.higherEulerPoly`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly`, `Papers.arxiv_1205_2854.coeff_higherEulerSeries`,
  `Papers.arxiv_1205_2854.coeff_higherGenocchiSeries`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly_add`,
  `Papers.arxiv_1205_2854.higherGenocchiPoly_one`,
  `Papers.arxiv_1205_2854.derivative_higherGenocchiPoly`.
- `main.tex` (`arXiv:1205.2854v1`, Section 2, Definition 1, lines 681–711, $q$-Hurwitz-Zeta type
  function): `Papers.arxiv_1205_2854.altHurwitzZeta`,
  `Papers.arxiv_1205_2854.altMultipleHurwitzZeta`, `Papers.arxiv_1205_2854.qHurwitzZeta`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_eq_tsum`.
- `main.tex` (`arXiv:1205.2854v1`, Section 2, Theorem 2.11, lines 717–724, negative-integer
  interpolation, repaired statement): `Papers.arxiv_1205_2854.qHurwitzZeta_neg_nat`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_one_one`,
  `Papers.arxiv_1205_2854.qHurwitzZeta_neg_two_one`.

## Implementation notes

- **`main.tex` (`arXiv:1205.2854v1`), Section 2, Definition 1 and Theorem 2.11 (lines 681–724)**:
  In the $q$-Mellin derivation on lines 683–694, the series $\Im_q(z, x : \alpha) = [2]_q^\alpha
  \sum_{l_1,\dots,l_\alpha=0}^\infty (-1)^{l_1+\dots+l_\alpha} (q x + q \sum_{k=1}^\alpha l_k)^{-z}$
  factors out $q^{-z}$ (for $q > 0$, $x > 0$) to become $[2]_q^\alpha q^{-z}
  \zeta_E^{(\alpha)}(z, x)$, a $(q, z)$-rescaling of the classical multiple alternating Hurwitz
  zeta function. Consequently, its analytic continuation at $z = -n$ ($n \ge 1$, $\alpha \ge 1$,
  $x > 0$, $q \in \mathbb{R}$) evaluates to
  $([2]_q / 2)^\alpha q^n G_{n+\alpha}^{(\alpha)}(x) / (\alpha! \binom{n+\alpha}{\alpha})$ in terms
  of the classical higher-order Genocchi polynomial $G_{n+\alpha}^{(\alpha)}(x)$ (with $+n$ in the
  exponent of $q$ since $(q^{-z})|_{z=-n} = q^n$), rather than the $q$-Genocchi polynomial formula
  $q^{-n} G_{n+\alpha, q}^{(\alpha)}(x) / ([ \alpha ]_q! \binom{n+\alpha}{\alpha}_q)$ printed in
  Theorem 2.11 (at $\alpha = 1, x = 1, n = 1$, $\Im_q(-1, 1 : 1) = \frac{q(1+q)}{4}$ is a
  degree-$2$ polynomial in $q$ whereas the printed RHS has rational $q$-denominators). Also, the
  multi-series in Definition 1 requires $\mathrm{Re}(z) > \alpha$, $q > 0$, $x > 0$, and
  $\alpha \ge 1$ for absolute convergence and positive-base power factorization.
-/

public section

namespace Papers.arxiv_1205_2854

section HigherOrderPolynomials

open Finset Polynomial

/-- Over any commutative $\mathbb{Q}$-algebra $A$, the formal power series $\exp(X) + 1$ is a unit
in $A\llbracket X \rrbracket$ because its constant coefficient is $2$. -/
theorem isUnit_exp_add_one (A : Type*) [CommRing A] [Algebra ℚ A] :
    IsUnit (PowerSeries.exp A + 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
    one_add_one_eq_two]
  simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ A)

/-- Over a commutative $\mathbb{Q}$-algebra $A$, $(2 : A)$ is a unit with inverse $1/2$. -/
@[expose] def unitTwo (A : Type*) [CommRing A] [Algebra ℚ A] : Aˣ where
  val := 2
  inv := algebraMap ℚ A (1 / 2)
  val_inv := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
  inv_val := by rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num

/-- Formal multiplicative inverse $(\exp(X) + 1)^{-1}$ in $A\llbracket X \rrbracket$ over any
commutative $\mathbb{Q}$-algebra $A$. -/
@[expose] noncomputable def expAddOneInv (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.invOfUnit (PowerSeries.exp A + 1) (unitTwo A)

/-- Definitional formula for `Papers.arxiv_1205_2854.expAddOneInv`. -/
theorem expAddOneInv_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    expAddOneInv A = PowerSeries.invOfUnit (PowerSeries.exp A + 1) (unitTwo A) := rfl

/-- Right inverse cancellation $(\exp(X) + 1)\,\mathrm{expAddOneInv} = 1$ in
$A\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem exp_add_one_mul_expAddOneInv (A : Type*) [CommRing A] [Algebra ℚ A] :
    (PowerSeries.exp A + 1) * expAddOneInv A = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by
    rw [map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two]; rfl)

/-- Left inverse cancellation $\mathrm{expAddOneInv}\,(\exp(X) + 1) = 1$ in
$A\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem expAddOneInv_mul_exp_add_one (A : Type*) [CommRing A] [Algebra ℚ A] :
    expAddOneInv A * (PowerSeries.exp A + 1) = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by
    rw [map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two]; rfl)

/-- Over $\mathbb{Q}$ (where `Inv (PowerSeries ℚ)` is defined), `expAddOneInv ℚ` agrees with
`(PowerSeries.exp ℚ + 1)⁻¹`. -/
theorem expAddOneInv_rat_eq_inv : expAddOneInv ℚ = (PowerSeries.exp ℚ + 1)⁻¹ := by
  apply (isUnit_exp_add_one ℚ).mul_left_cancel
  rw [exp_add_one_mul_expAddOneInv, PowerSeries.mul_inv_cancel]
  rw [map_add, PowerSeries.constantCoeff_exp, map_one]
  norm_num

/-- Right inverse cancellation $(\exp(X) + 1)(\exp(X) + 1)^{-1} = 1$ in $\mathbb{Q}\llbracket X
\rrbracket$. -/
@[grind =]
theorem exp_add_one_mul_inv_rat : (PowerSeries.exp ℚ + 1) * (PowerSeries.exp ℚ + 1)⁻¹ = 1 := by
  rw [← expAddOneInv_rat_eq_inv, exp_add_one_mul_expAddOneInv]

/-- Formal exponential generating series $\left(\frac{2}{\exp(X) + 1}\right)^\alpha \exp(x X)$ of
the classical order-$\alpha$ Euler polynomials evaluated at $x \in A$. -/
@[expose] noncomputable def higherEulerSeries {A : Type*} [CommRing A] [Algebra ℚ A] (α : ℕ)
    (x : A) : PowerSeries A :=
  ((2 : PowerSeries A) * expAddOneInv A) ^ α * PowerSeries.rescale x (PowerSeries.exp A)

/-- Definitional formula for `Papers.arxiv_1205_2854.higherEulerSeries`. -/
theorem higherEulerSeries_def {A : Type*} [CommRing A] [Algebra ℚ A] (α : ℕ) (x : A) :
    higherEulerSeries α x =
      ((2 : PowerSeries A) * expAddOneInv A) ^ α * PowerSeries.rescale x (PowerSeries.exp A) := rfl

/-- Over $\mathbb{Q}$, `higherEulerSeries α x` equals
`((2 : PowerSeries ℚ) * (PowerSeries.exp ℚ + 1)⁻¹) ^ α * PowerSeries.rescale x (PowerSeries.exp ℚ)`.
-/
theorem higherEulerSeries_rat_eq (α : ℕ) (x : ℚ) :
    higherEulerSeries α x =
      ((2 : PowerSeries ℚ) * (PowerSeries.exp ℚ + 1)⁻¹) ^ α *
        PowerSeries.rescale x (PowerSeries.exp ℚ) := by
  rw [higherEulerSeries_def, expAddOneInv_rat_eq_inv]

/-- Formal exponential generating series $\left(\frac{2X}{\exp(X) + 1}\right)^\alpha \exp(x X)$ of
the classical order-$\alpha$ Genocchi polynomials evaluated at $x \in A$. -/
@[expose] noncomputable def higherGenocchiSeries {A : Type*} [CommRing A] [Algebra ℚ A] (α : ℕ)
    (x : A) : PowerSeries A :=
  ((2 • PowerSeries.X) * expAddOneInv A) ^ α * PowerSeries.rescale x (PowerSeries.exp A)

/-- Definitional formula for `Papers.arxiv_1205_2854.higherGenocchiSeries`. -/
theorem higherGenocchiSeries_def {A : Type*} [CommRing A] [Algebra ℚ A] (α : ℕ) (x : A) :
    higherGenocchiSeries α x =
      ((2 • PowerSeries.X) * expAddOneInv A) ^ α * PowerSeries.rescale x (PowerSeries.exp A) := rfl

/-- Over $\mathbb{Q}$, `higherGenocchiSeries α x` equals
`((2 • PowerSeries.X) * (PowerSeries.exp ℚ + 1)⁻¹) ^ α * PowerSeries.rescale x (PowerSeries.exp ℚ)`.
-/
theorem higherGenocchiSeries_rat_eq (α : ℕ) (x : ℚ) :
    higherGenocchiSeries α x =
      ((2 • PowerSeries.X) * (PowerSeries.exp ℚ + 1)⁻¹) ^ α *
        PowerSeries.rescale x (PowerSeries.exp ℚ) := by
  rw [higherGenocchiSeries_def, expAddOneInv_rat_eq_inv]

/-- The classical order-$\alpha$ Euler number $E_n^{(\alpha)} \in \mathbb{Q}$, extracted as $n!$
times the $X^n$-coefficient of `higherEulerSeries α 0`. -/
@[expose] noncomputable def higherEulerNumber (α n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (higherEulerSeries α (0 : ℚ))

/-- Definitional formula for `Papers.arxiv_1205_2854.higherEulerNumber`. -/
theorem higherEulerNumber_def (α n : ℕ) :
    higherEulerNumber α n =
      (n.factorial : ℚ) * PowerSeries.coeff n (higherEulerSeries α (0 : ℚ)) := rfl

/-- The classical order-$\alpha$ Genocchi number $G_n^{(\alpha)} \in \mathbb{Q}$, extracted as $n!$
times the $X^n$-coefficient of `higherGenocchiSeries α 0`. -/
@[expose] noncomputable def higherGenocchiNumber (α n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (higherGenocchiSeries α (0 : ℚ))

/-- Definitional formula for `Papers.arxiv_1205_2854.higherGenocchiNumber`. -/
theorem higherGenocchiNumber_def (α n : ℕ) :
    higherGenocchiNumber α n =
      (n.factorial : ℚ) * PowerSeries.coeff n (higherGenocchiSeries α (0 : ℚ)) := rfl

/-- The classical order-$\alpha$ Euler polynomial
$E_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} E_k^{(\alpha)} X^{n-k} \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def higherEulerPoly (α n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : ℚ) * higherEulerNumber α k)

/-- Definitional formula for `Papers.arxiv_1205_2854.higherEulerPoly`. -/
theorem higherEulerPoly_def (α n : ℕ) :
    higherEulerPoly α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : ℚ) * higherEulerNumber α k) := rfl

/-- The classical order-$\alpha$ Genocchi polynomial
$G_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} G_k^{(\alpha)} X^{n-k} \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def higherGenocchiPoly (α n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : ℚ) * higherGenocchiNumber α k)

/-- Definitional formula for `Papers.arxiv_1205_2854.higherGenocchiPoly`. -/
theorem higherGenocchiPoly_def (α n : ℕ) :
    higherGenocchiPoly α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : ℚ) * higherGenocchiNumber α k) := rfl

/-- Evaluating `higherEulerPoly α n` in a commutative $\mathbb{Q}$-algebra $R$. -/
@[grind =]
theorem aeval_higherEulerPoly {R : Type*} [CommRing R] [Algebra ℚ R] (α n : ℕ) (x : R) :
    aeval x (higherEulerPoly α n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * algebraMap ℚ R (higherEulerNumber α k) * x ^ (n - k) := by
  simp [higherEulerPoly_def, mul_assoc]

/-- Evaluating `higherGenocchiPoly α n` in a commutative $\mathbb{Q}$-algebra $R$. -/
@[grind =]
theorem aeval_higherGenocchiPoly {R : Type*} [CommRing R] [Algebra ℚ R] (α n : ℕ) (x : R) :
    aeval x (higherGenocchiPoly α n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * algebraMap ℚ R (higherGenocchiNumber α k) * x ^ (n - k) := by
  simp [higherGenocchiPoly_def, mul_assoc]

/-- Evaluating `higherEulerPoly α n` at $0$ recovers `higherEulerNumber α n`. -/
@[simp, grind =]
theorem aeval_higherEulerPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (α n : ℕ) :
    aeval (0 : R) (higherEulerPoly α n) = algebraMap ℚ R (higherEulerNumber α n) := by
  rw [aeval_higherEulerPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ Finset.range n,
      (n.choose k : R) * algebraMap ℚ R (higherEulerNumber α k) * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

/-- Evaluating `higherGenocchiPoly α n` at $0$ recovers `higherGenocchiNumber α n`. -/
@[simp, grind =]
theorem aeval_higherGenocchiPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R] (α n : ℕ) :
    aeval (0 : R) (higherGenocchiPoly α n) = algebraMap ℚ R (higherGenocchiNumber α n) := by
  rw [aeval_higherGenocchiPoly, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hz : ∑ k ∈ Finset.range n,
      (n.choose k : R) * algebraMap ℚ R (higherGenocchiNumber α k) * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hz, zero_add]

private lemma map_algebraMap_expAddOneInv (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.map (algebraMap ℚ A) (expAddOneInv ℚ) = expAddOneInv A := by
  apply (isUnit_exp_add_one A).mul_left_cancel
  rw [exp_add_one_mul_expAddOneInv]
  have hexp : PowerSeries.map (algebraMap ℚ A) (PowerSeries.exp ℚ + 1) =
      PowerSeries.exp A + 1 := by
    ext n
    simp [PowerSeries.coeff_exp]
  rw [← hexp, ← map_mul, exp_add_one_mul_expAddOneInv, map_one]

private lemma higherEulerSeries_zero_eq_mk (A : Type*) [CommRing A] [Algebra ℚ A] (α : ℕ) :
    higherEulerSeries α (0 : A) =
      PowerSeries.mk fun k ↦ algebraMap ℚ A (higherEulerNumber α k / k.factorial) := by
  have hmap : PowerSeries.map (algebraMap ℚ A) (higherEulerSeries α (0 : ℚ)) =
      higherEulerSeries α (0 : A) := by
    rw [higherEulerSeries_def, higherEulerSeries_def, PowerSeries.rescale_zero_apply,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp,
      PowerSeries.constantCoeff_exp, map_one, map_one, mul_one, mul_one, map_pow, map_mul,
      map_ofNat, map_algebraMap_expAddOneInv]
  rw [← hmap]
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, higherEulerNumber_def]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_div_cancel_left₀ _ hk]

private lemma higherGenocchiSeries_zero_eq_mk (A : Type*) [CommRing A] [Algebra ℚ A] (α : ℕ) :
    higherGenocchiSeries α (0 : A) =
      PowerSeries.mk fun k ↦ algebraMap ℚ A (higherGenocchiNumber α k / k.factorial) := by
  have hmap : PowerSeries.map (algebraMap ℚ A) (higherGenocchiSeries α (0 : ℚ)) =
      higherGenocchiSeries α (0 : A) := by
    rw [higherGenocchiSeries_def, higherGenocchiSeries_def, PowerSeries.rescale_zero_apply,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp,
      PowerSeries.constantCoeff_exp, map_one, map_one, mul_one, mul_one, map_pow, map_mul,
      map_nsmul, PowerSeries.map_X, map_algebraMap_expAddOneInv]
  rw [← hmap]
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, higherGenocchiNumber_def]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_div_cancel_left₀ _ hk]

/-- Exponential factorization `higherEulerSeries α x = higherEulerSeries α 0 * rescale x (exp A)`.
-/
theorem higherEulerSeries_eq_zero_mul_rescale_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ℕ) (x : A) :
    higherEulerSeries α x =
      higherEulerSeries α (0 : A) * PowerSeries.rescale x (PowerSeries.exp A) := by
  rw [higherEulerSeries_def, higherEulerSeries_def, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Exponential factorization
`higherGenocchiSeries α x = higherGenocchiSeries α 0 * rescale x (exp A)`. -/
theorem higherGenocchiSeries_eq_zero_mul_rescale_exp {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ℕ) (x : A) :
    higherGenocchiSeries α x =
      higherGenocchiSeries α (0 : A) * PowerSeries.rescale x (PowerSeries.exp A) := by
  rw [higherGenocchiSeries_def, higherGenocchiSeries_def, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Extracting the $n$-th coefficient of `higherEulerSeries α x` over any commutative
$\mathbb{Q}$-algebra $A$ yields $(n!)^{-1} E_n^{(\alpha)}(x)$. -/
@[simp, grind =]
theorem coeff_higherEulerSeries {A : Type*} [CommRing A] [Algebra ℚ A] (α n : ℕ) (x : A) :
    PowerSeries.coeff n (higherEulerSeries α x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (higherEulerPoly α n) := by
  rw [higherEulerSeries_eq_zero_mul_rescale_exp, higherEulerSeries_zero_eq_mk,
    PowerSeries.coeff_mk_div_factorial_mul_rescale_exp, aeval_higherEulerPoly]

/-- Extracting the $n$-th coefficient of `higherGenocchiSeries α x` over any commutative
$\mathbb{Q}$-algebra $A$ yields $(n!)^{-1} G_n^{(\alpha)}(x)$. -/
@[simp, grind =]
theorem coeff_higherGenocchiSeries {A : Type*} [CommRing A] [Algebra ℚ A] (α n : ℕ) (x : A) :
    PowerSeries.coeff n (higherGenocchiSeries α x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (higherGenocchiPoly α n) := by
  rw [higherGenocchiSeries_eq_zero_mul_rescale_exp, higherGenocchiSeries_zero_eq_mk,
    PowerSeries.coeff_mk_div_factorial_mul_rescale_exp, aeval_higherGenocchiPoly]

/-- Formal power-series bridge between `higherGenocchiSeries` and `higherEulerSeries`:
$\sum_{n=0}^\infty G_n^{(\alpha)}(x)\frac{X^n}{n!} = X^\alpha \sum_{n=0}^\infty E_n^{(\alpha)}(x)
\frac{X^n}{n!}$. -/
theorem higherGenocchiSeries_eq_X_pow_mul_higherEulerSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (α : ℕ) (x : A) :
    higherGenocchiSeries α x = PowerSeries.X ^ α * higherEulerSeries α x := by
  rw [higherGenocchiSeries_def, higherEulerSeries_def, nsmul_eq_mul, Nat.cast_ofNat]
  have hfactor : ((2 : PowerSeries A) * PowerSeries.X * expAddOneInv A) ^ α =
      PowerSeries.X ^ α * ((2 : PowerSeries A) * expAddOneInv A) ^ α := by
    rw [show (2 : PowerSeries A) * PowerSeries.X * expAddOneInv A =
        PowerSeries.X * ((2 : PowerSeries A) * expAddOneInv A) by ring, mul_pow]
  rw [hfactor, mul_assoc]

private lemma eq_of_rat_eval_eq {P Q : ℚ[X]} (h : ∀ x : ℚ, aeval x P = aeval x Q) : P = Q :=
  Polynomial.funext fun x ↦ by simpa using h x

/-- For $n < \alpha$, the classical order-$\alpha$ Genocchi polynomial vanishes identically:
$G_n^{(\alpha)}(X) = 0$. -/
@[simp, grind =]
theorem higherGenocchiPoly_eq_zero_of_lt {α n : ℕ} (h : n < α) : higherGenocchiPoly α n = 0 := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := congr_arg (PowerSeries.coeff n)
    (higherGenocchiSeries_eq_X_pow_mul_higherEulerSeries (A := ℚ) α x)
  rw [coeff_higherGenocchiSeries, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le_of_gt h),
    smul_eq_mul] at hc
  rw [map_zero]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero hfac)

/-- Exact polynomial bridge between order-$\alpha$ Genocchi and Euler polynomials:
$G_{n+\alpha}^{(\alpha)}(X) = \alpha! \binom{n+\alpha}{\alpha} E_n^{(\alpha)}(X)$. -/
theorem higherGenocchiPoly_add (α n : ℕ) :
    higherGenocchiPoly α (n + α) =
      ((α.factorial * (n + α).choose α : ℕ) : ℚ) • higherEulerPoly α n := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := congr_arg (PowerSeries.coeff (n + α))
    (higherGenocchiSeries_eq_X_pow_mul_higherEulerSeries (A := ℚ) α x)
  rw [coeff_higherGenocchiSeries, PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left α n),
    Nat.add_sub_cancel, coeff_higherEulerSeries, smul_eq_mul, smul_eq_mul] at hc
  rw [map_smul, smul_eq_mul]
  have hna : ((n + α).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + α))
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : ((n + α).choose α : ℚ) * (α.factorial : ℚ) * (n.factorial : ℚ) =
      ((n + α).factorial : ℚ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left α n)
    rw [Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  have hc' : ((n + α).factorial : ℚ) * (((n + α).factorial : ℚ)⁻¹ *
        aeval x (higherGenocchiPoly α (n + α))) =
      ((n + α).factorial : ℚ) * ((n.factorial : ℚ)⁻¹ * aeval x (higherEulerPoly α n)) :=
    congr_arg (((n + α).factorial : ℚ) * ·) hc
  rw [← mul_assoc, mul_inv_cancel₀ hna, one_mul, ← mul_assoc] at hc'
  rw [hc', Nat.cast_mul]
  field_simp [hn]
  linear_combination (aeval x (higherEulerPoly α n)) * hchoose.symm

/-- At order $\alpha = 0$, the Euler polynomial reduces to the monomial $X^n$. -/
@[simp, grind =]
theorem higherEulerPoly_zero_left (n : ℕ) : higherEulerPoly 0 n = X ^ n := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := coeff_higherEulerSeries (A := ℚ) 0 n x
  rw [higherEulerSeries_def, pow_zero, one_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at hc
  rw [map_pow, aeval_X]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn] at hc
  linarith

/-- At order $\alpha = 1$, `higherEulerSeries` coincides with `PowerSeries.eulerPoly`. -/
theorem higherEulerSeries_one {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    higherEulerSeries 1 x = PowerSeries.eulerPoly x := by
  apply (isUnit_exp_add_one A).mul_left_cancel
  rw [PowerSeries.exp_add_one_mul_eulerPoly, higherEulerSeries_def, pow_one]
  calc (PowerSeries.exp A + 1) *
        (2 * expAddOneInv A * PowerSeries.rescale x (PowerSeries.exp A))
      = 2 * ((PowerSeries.exp A + 1) * expAddOneInv A) *
          PowerSeries.rescale x (PowerSeries.exp A) := by ring
    _ = 2 * PowerSeries.rescale x (PowerSeries.exp A) := by
          rw [exp_add_one_mul_expAddOneInv, mul_one]

/-- At order $\alpha = 1$, `higherGenocchiSeries` coincides with `PowerSeries.genocchiPoly`. -/
theorem higherGenocchiSeries_one {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    higherGenocchiSeries 1 x = PowerSeries.genocchiPoly x := by
  apply (isUnit_exp_add_one A).mul_left_cancel
  rw [PowerSeries.exp_add_one_mul_genocchiPoly, higherGenocchiSeries_def, pow_one]
  calc (PowerSeries.exp A + 1) *
        (2 • PowerSeries.X * expAddOneInv A *
          PowerSeries.rescale x (PowerSeries.exp A))
      = (2 • PowerSeries.X) * ((PowerSeries.exp A + 1) * expAddOneInv A) *
          PowerSeries.rescale x (PowerSeries.exp A) := by ring
    _ = (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp A) := by
          rw [exp_add_one_mul_expAddOneInv, mul_one]

/-- At order $\alpha = 1$, `higherEulerPoly 1 n` equals the classical Euler polynomial
`Polynomial.euler n`. -/
@[simp, grind =]
theorem higherEulerPoly_one (n : ℕ) : higherEulerPoly 1 n = Polynomial.euler n := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := congr_arg (PowerSeries.coeff n) (higherEulerSeries_one x)
  rw [coeff_higherEulerSeries, PowerSeries.coeff_eulerPoly, smul_eq_mul, smul_eq_mul] at hc
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hn) hc

/-- At order $\alpha = 1$, `higherGenocchiPoly 1 n` equals the classical Genocchi polynomial
`Polynomial.genocchi n`. -/
@[simp, grind =]
theorem higherGenocchiPoly_one (n : ℕ) : higherGenocchiPoly 1 n = Polynomial.genocchi n := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := congr_arg (PowerSeries.coeff n) (higherGenocchiSeries_one x)
  rw [coeff_higherGenocchiSeries, PowerSeries.coeff_genocchiPoly, smul_eq_mul, smul_eq_mul] at hc
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hn) hc

/-- Formal polynomial derivative of `higherGenocchiPoly`:
$\frac{\mathrm{d}}{\mathrm{d}X} G_n^{(\alpha)}(X) = n G_{n-1}^{(\alpha)}(X)$ for all
$\alpha, n \in \mathbb{N}$. -/
theorem derivative_higherGenocchiPoly (α n : ℕ) :
    (higherGenocchiPoly α n).derivative = (n : ℚ[X]) * higherGenocchiPoly α (n - 1) := by
  cases n with
  | zero =>
    simp [higherGenocchiPoly_def]
  | succ m =>
    rw [Nat.add_sub_cancel, higherGenocchiPoly_def, higherGenocchiPoly_def, map_sum,
      Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self, derivative_monomial, Nat.cast_zero,
      mul_zero, monomial_zero_right, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    have hsub : m + 1 - k - 1 = m - k := by omega
    rw [derivative_monomial, hsub, ← C_eq_natCast, C_mul_monomial]
    congr 1
    have habs : ((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by
      have h1 : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
        have hle : k ≤ m := Nat.lt_succ_iff.mp hkm
        have hle1 : k ≤ m + 1 := Nat.le_succ_of_le hle
        have hsub' : m + 1 - k = (m - k) + 1 := by omega
        have hc1 := Nat.choose_mul_factorial_mul_factorial hle1
        have hc2 := Nat.choose_mul_factorial_mul_factorial hle
        have hf1 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
          rw [hsub', Nat.factorial_succ, ← hsub']
        have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        have hprod : k.factorial * (m - k).factorial > 0 :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
        apply Nat.eq_of_mul_eq_mul_right hprod
        calc (m + 1).choose k * (m + 1 - k) * (k.factorial * (m - k).factorial)
            = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
          _ = (m + 1).factorial := by rw [← hf1, hc1]
          _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [hf2, hc2]
          _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
      exact_mod_cast h1
    calc (m + 1).choose k * higherGenocchiNumber α k * ((m + 1 - k : ℕ) : ℚ)
        = (((m + 1).choose k : ℚ) * ((m + 1 - k : ℕ) : ℚ)) * higherGenocchiNumber α k := by ring
      _ = ((m + 1 : ℕ) : ℚ) * ((m.choose k : ℚ) * higherGenocchiNumber α k) := by rw [habs]; ring

/-- Shift difference equation for higher-order Euler generating series:
$H_{\alpha+1}(x + 1, X) + H_{\alpha+1}(x, X) = 2 H_\alpha(x, X)$. -/
theorem higherEulerSeries_add_one_add {A : Type*} [CommRing A] [Algebra ℚ A] (α : ℕ) (x : A) :
    higherEulerSeries (α + 1) (x + 1) + higherEulerSeries (α + 1) x =
      (2 : PowerSeries A) * higherEulerSeries α x := by
  have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp A) =
      PowerSeries.rescale x (PowerSeries.exp A) * PowerSeries.exp A := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  rw [higherEulerSeries_def, higherEulerSeries_def, higherEulerSeries_def, hexp, pow_succ]
  calc ((2 : PowerSeries A) * expAddOneInv A) ^ α *
          (2 * expAddOneInv A) *
          (PowerSeries.rescale x (PowerSeries.exp A) * PowerSeries.exp A) +
        ((2 : PowerSeries A) * expAddOneInv A) ^ α *
          (2 * expAddOneInv A) * PowerSeries.rescale x (PowerSeries.exp A)
      = 2 * (((2 : PowerSeries A) * expAddOneInv A) ^ α *
          ((PowerSeries.exp A + 1) * expAddOneInv A) *
          PowerSeries.rescale x (PowerSeries.exp A)) := by ring
    _ = 2 * (((2 : PowerSeries A) * expAddOneInv A) ^ α *
          PowerSeries.rescale x (PowerSeries.exp A)) := by
          rw [exp_add_one_mul_expAddOneInv, mul_one]

/-- Polynomial difference equation for higher-order Euler polynomials:
$E_n^{(\alpha+1)}(X + 1) + E_n^{(\alpha+1)}(X) = 2 E_n^{(\alpha)}(X)$. -/
theorem higherEulerPoly_comp_X_add_one_add (α n : ℕ) :
    (higherEulerPoly (α + 1) n).comp (X + 1) + higherEulerPoly (α + 1) n =
      (2 : ℚ[X]) * higherEulerPoly α n := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hc := congr_arg (PowerSeries.coeff n) (higherEulerSeries_add_one_add (A := ℚ) α x)
  rw [map_add, coeff_higherEulerSeries, coeff_higherEulerSeries, PowerSeries.coeff_ofNat_mul,
    coeff_higherEulerSeries, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc' : aeval (x + 1) (higherEulerPoly (α + 1) n) + aeval x (higherEulerPoly (α + 1) n) =
      2 * aeval x (higherEulerPoly α n) := by
    apply mul_left_cancel₀ (inv_ne_zero hn)
    linarith
  simpa [aeval_comp, map_ofNat] using hc'

/-- Evaluation form of the higher-order Euler difference equation over any commutative
$\mathbb{Q}$-algebra $R$:
$E_n^{(\alpha+1)}(x + 1) + E_n^{(\alpha+1)}(x) = 2 E_n^{(\alpha)}(x)$. -/
theorem aeval_higherEulerPoly_add_one_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (α n : ℕ) (x : R) :
    aeval (x + 1) (higherEulerPoly (α + 1) n) + aeval x (higherEulerPoly (α + 1) n) =
      2 * aeval x (higherEulerPoly α n) := by
  simpa [aeval_comp, map_ofNat] using
    congr_arg (aeval x) (higherEulerPoly_comp_X_add_one_add α n)

private lemma derivative_expAddOneInv (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.derivative (expAddOneInv A) =
      -PowerSeries.exp A * (expAddOneInv A) ^ 2 := by
  apply (isUnit_exp_add_one A).mul_left_cancel
  have h1 := congr_arg (PowerSeries.derivative (R := A)) (exp_add_one_mul_expAddOneInv A)
  rw [Derivation.leibniz, map_add, PowerSeries.derivative_exp, PowerSeries.derivative_one,
    add_zero] at h1
  simp only [smul_eq_mul] at h1
  have h2 : (PowerSeries.exp A + 1) * (-PowerSeries.exp A * (expAddOneInv A) ^ 2) =
      -PowerSeries.exp A * ((PowerSeries.exp A + 1) * expAddOneInv A) *
        expAddOneInv A := by ring
  rw [h2, exp_add_one_mul_expAddOneInv, mul_one]
  linear_combination h1

private lemma derivative_rescale_exp_rat (x : ℚ) :
    PowerSeries.derivative (PowerSeries.rescale x (PowerSeries.exp ℚ)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply]
  have hrat : (1 / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) = 1 / (n.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [show (n.factorial : ℚ) ≠ 0 from mod_cast Nat.factorial_ne_zero n]
  rw [pow_succ']
  rw [one_div, one_div] at hrat ⊢
  linear_combination x * x ^ n * hrat

/-- Order-raising recurrence for classical higher-order Euler polynomials:
$\alpha E_n^{(\alpha+1)}(X) = 2\bigl(E_{n+1}^{(\alpha)}(X) + (\alpha - X) E_n^{(\alpha)}(X)\bigr)$
for every $\alpha, n \in \mathbb{N}$. -/
theorem higherEulerPoly_succ_order (α n : ℕ) :
    (α : ℚ) • higherEulerPoly (α + 1) n =
      (2 : ℚ) • (higherEulerPoly α (n + 1) + (C (α : ℚ) - X) * higherEulerPoly α n) := by
  refine eq_of_rat_eval_eq fun x ↦ ?_
  have hseries :
      PowerSeries.derivative (higherEulerSeries α x) +
          PowerSeries.C ((α : ℚ) - x) * higherEulerSeries α x =
        PowerSeries.C ((α : ℚ) / 2) * higherEulerSeries (α + 1) x := by
    rw [higherEulerSeries_def, higherEulerSeries_def, Derivation.leibniz,
      derivative_rescale_exp_rat]
    simp only [smul_eq_mul]
    set u : PowerSeries ℚ := expAddOneInv ℚ
    have hdu : PowerSeries.derivative ((2 * u) ^ α) =
        PowerSeries.C (α : ℚ) * (2 * u) ^ (α - 1) * (-2 * PowerSeries.exp ℚ * u ^ 2) := by
      cases α with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, PowerSeries.derivative_pow]
        have hd2u : PowerSeries.derivative (2 * u) = -2 * PowerSeries.exp ℚ * u ^ 2 := by
          rw [← map_ofNat PowerSeries.C 2, Derivation.leibniz, PowerSeries.derivative_C,
            derivative_expAddOneInv]
          simp only [smul_eq_mul, map_ofNat]
          ring
        rw [hd2u, Nat.cast_add, Nat.cast_one, ← map_natCast PowerSeries.C m,
          ← map_one PowerSeries.C, ← map_add]
        push_cast
        rfl
    rw [hdu]
    cases α with
    | zero =>
      simp only [Nat.cast_zero, map_zero, zero_mul, zero_sub, zero_div, pow_zero, one_mul]
      rw [map_neg]
      ring
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hexp_id : PowerSeries.exp ℚ * u = 1 - u := by
        have h1 : (PowerSeries.exp ℚ + 1) * u = 1 := exp_add_one_mul_expAddOneInv ℚ
        linear_combination h1
      have hpow : PowerSeries.C ((m + 1 : ℕ) : ℚ) * (2 * u) ^ m * (-2 * PowerSeries.exp ℚ * u ^ 2) =
          PowerSeries.C ((m + 1 : ℕ) : ℚ) * (2 * u) ^ (m + 1) * (-(PowerSeries.exp ℚ * u)) := by
        rw [pow_succ]; ring
      rw [hpow, hexp_id]
      have hhalf : PowerSeries.C (((m + 1 : ℕ) : ℚ) / 2) * (2 * u) ^ (m + 1 + 1) =
          PowerSeries.C ((m + 1 : ℕ) : ℚ) * (2 * u) ^ (m + 1) * u := by
        have h2c : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
        calc PowerSeries.C (((m + 1 : ℕ) : ℚ) / 2) * (2 * u) ^ (m + 1 + 1)
            = (PowerSeries.C (((m + 1 : ℕ) : ℚ) / 2) * 2) * (2 * u) ^ (m + 1) * u := by
                rw [pow_succ _ (m + 1)]; ring
          _ = PowerSeries.C ((((m + 1 : ℕ) : ℚ) / 2) * 2) * (2 * u) ^ (m + 1) * u := by
                rw [h2c, ← map_mul]
          _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * (2 * u) ^ (m + 1) * u := by
                rw [show (((m + 1 : ℕ) : ℚ) / 2) * 2 = ((m + 1 : ℕ) : ℚ) by ring]
      rw [← mul_assoc (PowerSeries.C (((m + 1 : ℕ) : ℚ) / 2)), hhalf, map_sub]
      ring
  have hc := congr_arg (PowerSeries.coeff n) hseries
  rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_higherEulerSeries, coeff_higherEulerSeries, coeff_higherEulerSeries,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac : (((n + 1).factorial : ℚ))⁻¹ * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp [hn]
  have hc1 : (((n + 1).factorial : ℚ))⁻¹ * aeval x (higherEulerPoly α (n + 1)) * (n + 1) =
      (n.factorial : ℚ)⁻¹ * aeval x (higherEulerPoly α (n + 1)) := by
    linear_combination aeval x (higherEulerPoly α (n + 1)) * hfac
  rw [hc1] at hc
  have hc2 : aeval x (higherEulerPoly α (n + 1)) + ((α : ℚ) - x) * aeval x (higherEulerPoly α n) =
      ((α : ℚ) / 2) * aeval x (higherEulerPoly (α + 1) n) := by
    apply mul_left_cancel₀ (inv_ne_zero hn)
    linarith
  simp only [map_smul, map_add, map_mul, map_sub, aeval_C, aeval_X, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  linarith

end HigherOrderPolynomials

section AlternatingHurwitzZeta

open Complex Real Set Finset Filter
open scoped Topology

private lemma hasSum_hurwitzZeta_Ioc {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n + β : ℝ) : ℂ) ^ s)
      (HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s) :=
  (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hβ.1.le, hβ.2⟩ hs).congr_fun fun _ ↦ by
    push_cast; rfl

/-- The fundamental-strip alternating Hurwitz zeta function
$\eta_{H,0}(z, a) = 2^{-z}\bigl(\zeta(z, a / 2) - \zeta(z, (a + 1) / 2)\bigr)$, analytic on all of
$\mathbb{C}$ and agreeing with $\sum_{l=0}^\infty (-1)^l (l + a)^{-z}$ for $a \in (0, 1]$ and
$\mathrm{Re}(z) > 1$. -/
@[expose] noncomputable def altHurwitzZetaUnit (z : ℂ) (a : ℝ) : ℂ :=
  (2 : ℂ) ^ (-z) *
    (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) z -
      HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) z)

/-- Definitional formula for `Papers.arxiv_1205_2854.altHurwitzZetaUnit`. -/
theorem altHurwitzZetaUnit_def (z : ℂ) (a : ℝ) :
    altHurwitzZetaUnit z a =
      (2 : ℂ) ^ (-z) *
        (HurwitzZeta.hurwitzZeta ((a / 2 : ℝ) : UnitAddCircle) z -
          HurwitzZeta.hurwitzZeta (((a + 1) / 2 : ℝ) : UnitAddCircle) z) := rfl

/-- The alternating Hurwitz zeta function $\eta_H(z, x)$ for $z \in \mathbb{C}$ and $x \in
\mathbb{R}$, extending $\sum_{l=0}^\infty (-1)^l (l + x)^{-z}$ from $\mathrm{Re}(z) > 1$ to an
entire function of $z$ for every $x > 0$ via integer translation to the fundamental strip
$(0, 1]$ (and returning `0` when $x \le 0$). -/
@[expose] noncomputable def altHurwitzZeta (z : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then
    (-1 : ℂ) ^ (Nat.ceil x - 1) *
      (altHurwitzZetaUnit z (x - ((Nat.ceil x - 1 : ℕ) : ℝ)) -
        ∑ j ∈ Finset.range (Nat.ceil x - 1),
          (-1 : ℂ) ^ j / (((x - ((Nat.ceil x - 1 : ℕ) : ℝ) : ℝ) : ℂ) + (j : ℂ)) ^ z)
  else 0

/-- Definitional formula for `Papers.arxiv_1205_2854.altHurwitzZeta`. -/
theorem altHurwitzZeta_def (z : ℂ) (x : ℝ) :
    altHurwitzZeta z x =
      if 0 < x then
        (-1 : ℂ) ^ (Nat.ceil x - 1) *
          (altHurwitzZetaUnit z (x - ((Nat.ceil x - 1 : ℕ) : ℝ)) -
            ∑ j ∈ Finset.range (Nat.ceil x - 1),
              (-1 : ℂ) ^ j / (((x - ((Nat.ceil x - 1 : ℕ) : ℝ) : ℝ) : ℂ) + (j : ℂ)) ^ z)
      else 0 := rfl

/-- Domain guard: `altHurwitzZeta z x = 0` whenever $x \le 0$. -/
@[simp, grind =]
theorem altHurwitzZeta_of_nonpos (z : ℂ) {x : ℝ} (hx : x ≤ 0) :
    altHurwitzZeta z x = 0 := by
  rw [altHurwitzZeta_def, ite_eq_right (not_lt.mpr hx)]

private lemma sub_natCeil_sub_one_mem_Ioc' {x : ℝ} (hx : 0 < x) :
    x - ((Nat.ceil x - 1 : ℕ) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  have hceil_pos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
  have hcast : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  rw [hcast]
  refine ⟨?_, ?_⟩
  · have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    linarith
  · have hle : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    linarith

/-- On the fundamental strip $x \in (0, 1]$, `altHurwitzZeta` coincides with
`altHurwitzZetaUnit`. -/
theorem altHurwitzZeta_eq_unit_of_mem_Ioc (z : ℂ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    altHurwitzZeta z x = altHurwitzZetaUnit z x := by
  have hceil : Nat.ceil x = 1 :=
    le_antisymm (Nat.ceil_le.mpr (mod_cast hx.2)) (Nat.ceil_pos.mpr hx.1)
  rw [altHurwitzZeta_def, ite_eq_left hx.1]
  simp [hceil]

/-- Absolute summability of the alternating Hurwitz series $\sum_{l=0}^\infty (-1)^l (l + x)^{-z}$
for $x > 0$ and $\mathrm{Re}(z) > 1$. -/
theorem summable_norm_altHurwitzZeta_term {z : ℂ} (hz : 1 < z.re) {x : ℝ} (hx : 0 < x) :
    Summable fun l : ℕ ↦ ‖(-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ z‖ := by
  have hreal : Summable fun l : ℕ ↦ 1 / |(l : ℝ) + x| ^ z.re :=
    (Real.summable_one_div_nat_add_rpow x z.re).mpr hz
  refine hreal.congr fun l ↦ ?_
  have hlx : 0 < (l : ℝ) + x := by positivity
  rw [abs_of_pos hlx, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  have hcast : (l : ℂ) + (x : ℂ) = (((l : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, norm_cpow_eq_rpow_re_of_pos hlx]

/-- Summability of the alternating Hurwitz series for $x > 0$ and $\mathrm{Re}(z) > 1$. -/
theorem summable_altHurwitzZeta_term {z : ℂ} (hz : 1 < z.re) {x : ℝ} (hx : 0 < x) :
    Summable fun l : ℕ ↦ (-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ z :=
  (summable_norm_altHurwitzZeta_term hz hx).of_norm

private lemma altHurwitzZetaUnit_even_term (z : ℂ) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (-1 : ℂ) ^ (2 * m) / (((2 * m : ℕ) : ℂ) + (a : ℂ)) ^ z =
      (2 : ℂ) ^ (-z) * (1 / (((m : ℝ) + a / 2 : ℝ) : ℂ) ^ z) := by
  have hpow1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hbase : ((2 * m : ℕ) : ℂ) + (a : ℂ) = (2 : ℂ) * (((m : ℝ) + a / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hm_nn : 0 ≤ (m : ℝ) + a / 2 := by positivity
  have hc := mul_cpow_ofReal_nonneg zero_le_two hm_nn z
  rw [ofReal_ofNat] at hc
  rw [hpow1, hbase, hc, cpow_neg, one_div, one_div, mul_inv]

private lemma altHurwitzZetaUnit_odd_term (z : ℂ) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (-1 : ℂ) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℂ) + (a : ℂ)) ^ z =
      -((2 : ℂ) ^ (-z) * (1 / (((m : ℝ) + (a + 1) / 2 : ℝ) : ℂ) ^ z)) := by
  have hpow1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hbase : ((2 * m + 1 : ℕ) : ℂ) + (a : ℂ) =
      (2 : ℂ) * (((m : ℝ) + (a + 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hm_nn : 0 ≤ (m : ℝ) + (a + 1) / 2 := by positivity
  have hc := mul_cpow_ofReal_nonneg zero_le_two hm_nn z
  rw [ofReal_ofNat] at hc
  rw [hpow1, hbase, hc, cpow_neg, one_div, neg_div, one_div, mul_inv]

/-- On the fundamental strip $a \in (0, 1]$ and $\mathrm{Re}(z) > 1$, `altHurwitzZetaUnit z a`
is the sum of $\sum_{l=0}^\infty (-1)^l (l + a)^{-z}$. -/
theorem hasSum_altHurwitzZetaUnit {z : ℂ} (hz : 1 < z.re) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun l : ℕ ↦ (-1 : ℂ) ^ l / ((l : ℂ) + (a : ℂ)) ^ z) (altHurwitzZetaUnit z a) := by
  have ha2 : a / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ha2' : (a + 1) / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hs := summable_altHurwitzZeta_term hz ha.1
  have ht_full := hs.hasSum.tendsto_sum_nat.comp
    (tendsto_id.const_mul_atTop' (by positivity : 0 < (2 : ℕ)))
  have heven := ((hasSum_hurwitzZeta_Ioc ha2 hz).mul_left ((2 : ℂ) ^ (-z))).congr_fun
    (altHurwitzZetaUnit_even_term z ha.1.le)
  have hodd := (((hasSum_hurwitzZeta_Ioc ha2' hz).mul_left ((2 : ℂ) ^ (-z))).neg).congr_fun
    (altHurwitzZetaUnit_odd_term z ha.1.le)
  have ht_pair := heven.tendsto_sum_nat.add hodd.tendsto_sum_nat
  have hsum_pair : ∀ N : ℕ,
      (∑ l ∈ Finset.range (2 * N), (-1 : ℂ) ^ l / ((l : ℂ) + (a : ℂ)) ^ z) =
        (∑ m ∈ Finset.range N, (-1 : ℂ) ^ (2 * m) / (((2 * m : ℕ) : ℂ) + (a : ℂ)) ^ z) +
          ∑ m ∈ Finset.range N,
            (-1 : ℂ) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℂ) + (a : ℂ)) ^ z := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have ht_eq : Tendsto (fun N : ℕ ↦
      ∑ l ∈ Finset.range (2 * N), (-1 : ℂ) ^ l / ((l : ℂ) + (a : ℂ)) ^ z) atTop
      (𝓝 (altHurwitzZetaUnit z a)) := by
    rw [altHurwitzZetaUnit_def, mul_sub, sub_eq_add_neg]
    exact ht_pair.congr fun N ↦ (hsum_pair N).symm
  have hval := tendsto_nhds_unique ht_full ht_eq
  exact hval ▸ hs.hasSum

/-- Dirichlet series representation of `altHurwitzZeta`: for all $x > 0$ and $\mathrm{Re}(z) > 1$,
$\eta_H(z, x) = \sum_{l=0}^\infty \frac{(-1)^l}{(l + x)^z}$. -/
theorem altHurwitzZeta_eq_tsum {z : ℂ} (hz : 1 < z.re) {x : ℝ} (hx : 0 < x) :
    altHurwitzZeta z x = ∑' l : ℕ, (-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ z := by
  rw [altHurwitzZeta_def, ite_eq_left hx]
  set k : ℕ := Nat.ceil x - 1
  set a : ℝ := x - (k : ℝ)
  have ha : a ∈ Ioc (0 : ℝ) 1 := sub_natCeil_sub_one_mem_Ioc' hx
  have hunit := (hasSum_altHurwitzZetaUnit hz ha).tsum_eq
  rw [← hunit]
  have hsplit := (summable_altHurwitzZeta_term hz ha.1).sum_add_tsum_nat_add k
  have hsum_eq :
      (∑ j ∈ Finset.range k, (-1 : ℂ) ^ j / ((j : ℂ) + (a : ℂ)) ^ z) =
        ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j / ((a : ℂ) + (j : ℂ)) ^ z :=
    Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (j : ℂ) (a : ℂ)]
  have htail :
      (∑' l : ℕ, (-1 : ℂ) ^ (l + k) / (((l + k : ℕ) : ℂ) + (a : ℂ)) ^ z) =
        (-1 : ℂ) ^ k * ∑' l : ℕ, (-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ z := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    have hx_eq : ((l + k : ℕ) : ℂ) + (a : ℂ) = (l : ℂ) + (x : ℂ) := by simp [a]
    rw [pow_add (-1 : ℂ) l k, hx_eq]
    ring
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← hsplit, hsum_eq, htail]
  linear_combination (∑' l : ℕ, (-1 : ℂ) ^ l / ((l : ℂ) + (x : ℂ)) ^ z) * hsign

/-- Entirety of `z ↦ altHurwitzZeta z x` for every $x \in \mathbb{R}$. -/
theorem differentiable_altHurwitzZeta (x : ℝ) : Differentiable ℂ (fun z ↦ altHurwitzZeta z x) := by
  by_cases hx : 0 < x
  · set k : ℕ := Nat.ceil x - 1
    set a : ℝ := x - (k : ℝ)
    have heq : (fun z ↦ altHurwitzZeta z x) = fun z ↦
        (-1 : ℂ) ^ k *
          (altHurwitzZetaUnit z a -
            ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j / ((a : ℂ) + (j : ℂ)) ^ z) :=
      funext fun z ↦ by rw [altHurwitzZeta_def, ite_eq_left hx]
    rw [heq]
    have ha : a ∈ Ioc (0 : ℝ) 1 := sub_natCeil_sub_one_mem_Ioc' hx
    intro z
    have hunit : DifferentiableAt ℂ (fun w ↦ altHurwitzZetaUnit w a) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl two_ne_zero)).mul
        (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _ z)
    have hfin : DifferentiableAt ℂ
        (fun w ↦ ∑ j ∈ Finset.range k, (-1 : ℂ) ^ j / ((a : ℂ) + (j : ℂ)) ^ w) z := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have haj : 0 < a + (j : ℝ) := by linarith [ha.1, Nat.cast_nonneg (α := ℝ) j]
      have hcast : (a : ℂ) + (j : ℂ) = ((a + (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have hne : (a : ℂ) + (j : ℂ) ≠ 0 := by rw [hcast]; exact ofReal_ne_zero.mpr haj.ne'
      have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ ((a : ℂ) + (j : ℂ)) ^ w) z :=
        differentiableAt_id.const_cpow (Or.inl hne)
      have hc_ne : ((a : ℂ) + (j : ℂ)) ^ z ≠ 0 := by
        rw [cpow_def_of_ne_zero hne]
        exact Complex.exp_ne_zero _
      exact (differentiableAt_const _).div hcpow hc_ne
    exact (hunit.sub hfin).const_mul _
  · have heq : (fun z ↦ altHurwitzZeta z x) = 0 :=
      funext fun z ↦ altHurwitzZeta_of_nonpos z (not_lt.mp hx)
    rw [heq]
    exact differentiable_const 0

open PaperLib.DirichletEta in
/-- At $x = 1$, `altHurwitzZeta z 1` coincides with `PaperLib.DirichletEta.dirichletEta z` across
$\mathbb{C}$. -/
theorem altHurwitzZeta_one_eq_dirichletEta (z : ℂ) :
    altHurwitzZeta z 1 = dirichletEta z := by
  have ha1 : AnalyticOnNhd ℂ (fun w ↦ altHurwitzZeta w 1) univ :=
    (differentiable_altHurwitzZeta 1).differentiableOn.analyticOnNhd isOpen_univ
  have ha2 : AnalyticOnNhd ℂ dirichletEta univ := analyticOnNhd_dirichletEta
  have hev : (fun w ↦ altHurwitzZeta w 1) =ᶠ[𝓝 (2 : ℂ)] dirichletEta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [altHurwitzZeta_eq_tsum hw zero_lt_one, ← LSeries_neg_one_pow_add_one_eq_dirichletEta hw,
      LSeries]
    have hterm_eq : ∀ l : ℕ,
        LSeries.term (fun k ↦ (-1 : ℂ) ^ (k + 1)) w (l + 1) =
          (-1 : ℂ) ^ l / ((l : ℂ) + ((1 : ℝ) : ℂ)) ^ w := by
      intro l
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero l), Nat.cast_succ, ofReal_one,
        pow_add (-1 : ℂ) l 2, neg_one_sq, mul_one]
    have hsum_l : Summable (fun n : ℕ ↦ LSeries.term (fun k ↦ (-1 : ℂ) ^ (k + 1)) w n) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_altHurwitzZeta_term hw zero_lt_one).congr fun l ↦ (hterm_eq l).symm
    rw [hsum_l.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    exact tsum_congr fun l ↦ (hterm_eq l).symm
  exact congr_fun (ha1.eq_of_eventuallyEq ha2 hev) z

/-- Negative-integer interpolation of `altHurwitzZeta`: for all $x > 0$ and every strictly
negative integer $-n$ ($n \ge 1$), $\eta_H(-n, x) = \frac{1}{2} E_n(x)$. -/
theorem altHurwitzZeta_neg_nat {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    altHurwitzZeta (-(n : ℂ)) x =
      (1 / 2 : ℂ) * Polynomial.aeval (x : ℂ) (Polynomial.euler n) := by
  have hn0 : n ≠ 0 := by omega
  rw [altHurwitzZeta_def, ite_eq_left hx]
  set k : ℕ := Nat.ceil x - 1
  set a : ℝ := x - (k : ℝ)
  have ha : a ∈ Ioc (0 : ℝ) 1 := sub_natCeil_sub_one_mem_Ioc' hx
  have ha_unit : altHurwitzZetaUnit (-(n : ℂ)) a =
      (1 / 2 : ℂ) * Polynomial.aeval (a : ℂ) (Polynomial.euler n) := by
    rw [altHurwitzZetaUnit_def, neg_neg, cpow_natCast]
    have ha2 : a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have ha2' : (a + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [HurwitzZeta.hurwitzZeta_neg_nat hn0 ha2, HurwitzZeta.hurwitzZeta_neg_nat hn0 ha2']
    have heval1 : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval ((a / 2 : ℝ) : ℂ) =
        (bernoulliFun (n + 1) (a / 2) : ℂ) := by
      rw [ofReal_bernoulliFun_eq_aeval, Polynomial.eval_map_algebraMap]
    have heval2 : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval
        (((a + 1) / 2 : ℝ) : ℂ) = (bernoulliFun (n + 1) ((a + 1) / 2) : ℂ) := by
      rw [ofReal_bernoulliFun_eq_aeval, Polynomial.eval_map_algebraMap]
    rw [heval1, heval2]
    have hdup := bernoulliFun_duplication (n + 1) a
    have heul := eulerFun_eq_bernoulliFun n a
    have haeval_eul : Polynomial.aeval (a : ℂ) (Polynomial.euler n) = (eulerFun n a : ℂ) := by
      rw [eulerFun_def]
      symm
      simpa using Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ) (ψ := Complex.ofRealHom)
        (Subsingleton.elim _ _) (Polynomial.euler n) a
    rw [haeval_eul, heul]
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero n
    have hcomb_re : 2 ^ n * (bernoulliFun (n + 1) ((a + 1) / 2) - bernoulliFun (n + 1) (a / 2)) =
        bernoulliFun (n + 1) a - 2 ^ (n + 1) * bernoulliFun (n + 1) (a / 2) := by
      rw [pow_succ' (2 : ℝ) n] at hdup ⊢
      linarith
    have hcomb_c : (2 : ℂ) ^ n *
        ((bernoulliFun (n + 1) ((a + 1) / 2) : ℂ) - (bernoulliFun (n + 1) (a / 2) : ℂ)) =
        (bernoulliFun (n + 1) a : ℂ) -
          (2 : ℂ) ^ (n + 1) * (bernoulliFun (n + 1) (a / 2) : ℂ) := by
      exact_mod_cast hcomb_re
    push_cast
    field_simp [hn1_ne]
    linear_combination hcomb_c
  rw [ha_unit]
  have hx_eq : (x : ℂ) = (a : ℂ) + (k : ℂ) := by simp [a]
  rw [hx_eq]
  have hshift : ∀ m : ℕ,
      (-1 : ℂ) ^ m *
        ((1 / 2 : ℂ) * Polynomial.aeval (a : ℂ) (Polynomial.euler n) -
          ∑ j ∈ Finset.range m, (-1 : ℂ) ^ j / ((a : ℂ) + (j : ℂ)) ^ (-(n : ℂ))) =
        (1 / 2 : ℂ) * Polynomial.aeval ((a : ℂ) + (m : ℂ)) (Polynomial.euler n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ (-1 : ℂ) m]
      have hcpow : (-1 : ℂ) ^ m / ((a : ℂ) + (m : ℂ)) ^ (-(n : ℂ)) =
          (-1 : ℂ) ^ m * ((a : ℂ) + (m : ℂ)) ^ n := by
        rw [cpow_neg, cpow_natCast, div_inv_eq_mul]
      rw [hcpow]
      have heul_step := Polynomial.aeval_euler_add_one_add n ((a : ℂ) + (m : ℂ))
      have hm_succ : (a : ℂ) + ((m + 1 : ℕ) : ℂ) = (a : ℂ) + (m : ℂ) + 1 := by
        push_cast; ring
      rw [hm_succ]
      have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination -ih - (1 / 2 : ℂ) * heul_step +
        ((a : ℂ) + (m : ℂ)) ^ n * hsign
  exact hshift k

end AlternatingHurwitzZeta

section MultipleAndQHurwitzZeta

open Complex Real Set Finset

/-- The multiple alternating Hurwitz zeta function $\zeta_E^{(\alpha)}(z, x)$ for $\alpha \in
\mathbb{N}$, $z \in \mathbb{C}$, and $x \in \mathbb{R}$, defined recursively on $\alpha$ from
$\zeta_E^{(0)}(z, x) = x^{-z}$ (for $x > 0$) and $\zeta_E^{(1)} = \eta_H$ via
$\zeta_E^{(\alpha+1)}(z, x) = \frac{1}{\alpha}\bigl(\zeta_E^{(\alpha)}(z - 1, x) +
(\alpha - x)\zeta_E^{(\alpha)}(z, x)\bigr)$ for $\alpha \ge 1$. -/
@[expose] noncomputable def altMultipleHurwitzZeta : ℕ → ℂ → ℝ → ℂ
  | 0 => fun z x ↦ if 0 < x then (x : ℂ) ^ (-z) else 0
  | 1 => altHurwitzZeta
  | α + 2 => fun z x ↦
      ((α + 1 : ℕ) : ℂ)⁻¹ *
        (altMultipleHurwitzZeta (α + 1) (z - 1) x +
          (((α + 1 : ℕ) : ℂ) - (x : ℂ)) * altMultipleHurwitzZeta (α + 1) z x)

/-- Base case at $\alpha = 0$ for $x > 0$: $\zeta_E^{(0)}(z, x) = x^{-z}$. -/
@[simp, grind =]
theorem altMultipleHurwitzZeta_zero_of_pos (z : ℂ) {x : ℝ} (hx : 0 < x) :
    altMultipleHurwitzZeta 0 z x = (x : ℂ) ^ (-z) := by
  simp [altMultipleHurwitzZeta, hx]

/-- At order $\alpha = 1$, `altMultipleHurwitzZeta` equals `altHurwitzZeta`. -/
@[simp, grind =]
theorem altMultipleHurwitzZeta_one (z : ℂ) (x : ℝ) :
    altMultipleHurwitzZeta 1 z x = altHurwitzZeta z x := rfl

/-- Step recurrence for `altMultipleHurwitzZeta` at order $\alpha + 2$:
$\zeta_E^{(\alpha+2)}(z, x) = \frac{1}{\alpha+1}\bigl(\zeta_E^{(\alpha+1)}(z - 1, x) +
(\alpha + 1 - x)\zeta_E^{(\alpha+1)}(z, x)\bigr)$. -/
@[grind =]
theorem altMultipleHurwitzZeta_succ_succ (α : ℕ) (z : ℂ) (x : ℝ) :
    altMultipleHurwitzZeta (α + 2) z x =
      ((α + 1 : ℕ) : ℂ)⁻¹ *
        (altMultipleHurwitzZeta (α + 1) (z - 1) x +
          (((α + 1 : ℕ) : ℂ) - (x : ℂ)) * altMultipleHurwitzZeta (α + 1) z x) := rfl

/-- Order-raising recurrence for `altMultipleHurwitzZeta` for any $\alpha \ge 1$. -/
theorem altMultipleHurwitzZeta_succ {α : ℕ} (hα : 1 ≤ α) (z : ℂ) (x : ℝ) :
    altMultipleHurwitzZeta (α + 1) z x =
      (α : ℂ)⁻¹ *
        (altMultipleHurwitzZeta α (z - 1) x +
          ((α : ℂ) - (x : ℂ)) * altMultipleHurwitzZeta α z x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hα
  rfl

private lemma summable_norm_choose_div_cpow (α : ℕ) {z : ℂ} (hz : (α + 1 : ℝ) < z.re)
    {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ ↦ ‖(-1 : ℂ) ^ m * ((m + α).choose α : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖ := by
  induction α generalizing z with
  | zero =>
    simp only [Nat.cast_zero, zero_add, add_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at hz ⊢
    refine (summable_norm_altHurwitzZeta_term hz hx).congr fun m ↦ ?_
    rw [add_comm (m : ℂ) (x : ℂ)]
  | succ α ih =>
    have hz1 : (α + 1 : ℝ) < (z - 1).re := by
      simp only [sub_re, one_re]
      push_cast at hz ⊢
      linarith
    have hz0 : (α + 1 : ℝ) < z.re := by
      push_cast at hz ⊢
      linarith
    have hs1 := ih hz1
    have hs2 := (ih hz0).mul_left ((α + 1 : ℝ) + |x|)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hs1.add hs2)
    have hmx : 0 < x + (m : ℝ) := by positivity
    have hcast : (x : ℂ) + (m : ℂ) = ((x + (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have habs : (m + (α + 1)).choose (α + 1) * (α + 1) = (m + α + 1) * (m + α).choose α := by
      rw [show m + (α + 1) = m + α + 1 by omega]
      exact (Nat.add_one_mul_choose_eq (m + α) α).symm
    have hle_choose :
        ((m + (α + 1)).choose (α + 1) : ℝ) ≤
          ((m + α + 1 : ℕ) : ℝ) * ((m + α).choose α : ℝ) := by
      have hc_r : ((m + (α + 1)).choose (α + 1) : ℝ) * ((α + 1 : ℕ) : ℝ) =
          ((m + α + 1 : ℕ) : ℝ) * ((m + α).choose α : ℝ) := mod_cast habs
      have hpos : (1 : ℝ) ≤ ((α + 1 : ℕ) : ℝ) := mod_cast Nat.succ_pos α
      nlinarith [Nat.cast_nonneg (α := ℝ) ((m + (α + 1)).choose (α + 1))]
    have hle_num : ((m + α + 1 : ℕ) : ℝ) ≤ (x + (m : ℝ)) + ((α + 1 : ℝ) + |x|) := by
      push_cast
      linarith [neg_abs_le x]
    have hnorm_lhs :
        ‖(-1 : ℂ) ^ m * ((m + (α + 1)).choose (α + 1) : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖ =
          ((m + (α + 1)).choose (α + 1) : ℝ) / (x + (m : ℝ)) ^ z.re := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
        hcast, norm_cpow_eq_rpow_re_of_pos hmx]
    have hnorm1 :
        ‖(-1 : ℂ) ^ m * ((m + α).choose α : ℂ) / ((x : ℂ) + (m : ℂ)) ^ (z - 1)‖ =
          ((m + α).choose α : ℝ) * (x + (m : ℝ)) / (x + (m : ℝ)) ^ z.re := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
        hcast, norm_cpow_eq_rpow_re_of_pos hmx, sub_re, one_re, Real.rpow_sub hmx, Real.rpow_one,
        div_div_eq_mul_div]
    have hnorm2 :
        ‖(-1 : ℂ) ^ m * ((m + α).choose α : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖ =
          ((m + α).choose α : ℝ) / (x + (m : ℝ)) ^ z.re := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
        hcast, norm_cpow_eq_rpow_re_of_pos hmx]
    rw [hnorm_lhs, hnorm1, hnorm2]
    have hden : 0 < (x + (m : ℝ)) ^ z.re := Real.rpow_pos_of_pos hmx z.re
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    nlinarith [Nat.cast_nonneg (α := ℝ) ((m + α).choose α)]

/-- Single-index negative-binomial Dirichlet series for `altMultipleHurwitzZeta`: for all
$\alpha \ge 1$, $x > 0$, and $\mathrm{Re}(z) > \alpha$,
$\zeta_E^{(\alpha)}(z, x) = \sum_{m=0}^\infty (-1)^m \binom{m + \alpha - 1}{\alpha - 1}
(x + m)^{-z}$. -/
theorem altMultipleHurwitzZeta_eq_tsum_nat {α : ℕ} (hα : 1 ≤ α) {z : ℂ} (hz : (α : ℝ) < z.re)
    {x : ℝ} (hx : 0 < x) :
    altMultipleHurwitzZeta α z x =
      ∑' m : ℕ, (-1 : ℂ) ^ m * ((m + α - 1).choose (α - 1) : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  clear hα
  induction k generalizing z with
  | zero =>
    rw [zero_add, Nat.cast_one] at hz
    rw [zero_add, altMultipleHurwitzZeta_one, altHurwitzZeta_eq_tsum hz hx]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_comm (m : ℂ) (x : ℂ)]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hz_prev : ((k + 1 : ℕ) : ℝ) < (z - 1).re := by
      simp only [sub_re, one_re]
      push_cast at hz ⊢
      linarith
    have hz_curr : ((k + 1 : ℕ) : ℝ) < z.re := by
      push_cast at hz ⊢
      linarith
    rw [altMultipleHurwitzZeta_succ hk1, ih hz_prev, ih hz_curr]
    have hsub1 : ∀ m : ℕ, (m + (k + 1) - 1).choose (k + 1 - 1) = (m + k).choose k := fun m ↦ by
      rw [show m + (k + 1) - 1 = m + k by omega, Nat.add_sub_cancel]
    have hsub2 : ∀ m : ℕ, (m + (k + 1 + 1) - 1).choose (k + 1 + 1 - 1) =
        (m + (k + 1)).choose (k + 1) := fun m ↦ by
      rw [show m + (k + 1 + 1) - 1 = m + (k + 1) by omega, Nat.add_sub_cancel]
    simp_rw [hsub1, hsub2]
    have hs1 : Summable fun m : ℕ ↦
        (-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ (z - 1) :=
      (summable_norm_choose_div_cpow k (by push_cast at hz_prev ⊢; exact hz_prev) hx).of_norm
    have hs2 : Summable fun m : ℕ ↦
        (-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z :=
      (summable_norm_choose_div_cpow k (by push_cast at hz_curr ⊢; exact hz_curr) hx).of_norm
    rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left _), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hmx : 0 < x + (m : ℝ) := by positivity
    have hcast : (x : ℂ) + (m : ℂ) = ((x + (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hne : (x : ℂ) + (m : ℂ) ≠ 0 := by rw [hcast]; exact ofReal_ne_zero.mpr hmx.ne'
    have hcpow : ((x : ℂ) + (m : ℂ)) ^ (z - 1) = ((x : ℂ) + (m : ℂ)) ^ z / ((x : ℂ) + (m : ℂ)) := by
      rw [cpow_sub _ _ hne, cpow_one]
    have habs_nat : (m + k + 1).choose (k + 1) * (k + 1) = (m + k + 1) * (m + k).choose k :=
      (Nat.add_one_mul_choose_eq (m + k) k).symm
    have habs : ((m + k + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) =
        ((m : ℂ) + ((k + 1 : ℕ) : ℂ)) * ((m + k).choose k : ℂ) := by
      have h2 : (((m + k + 1).choose (k + 1) * (k + 1) : ℕ) : ℂ) =
          (((m + k + 1) * (m + k).choose k : ℕ) : ℂ) := congr_arg Nat.cast habs_nat
      push_cast at h2 ⊢
      linear_combination h2
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := mod_cast Nat.succ_ne_zero k
    have hzp_ne : ((x : ℂ) + (m : ℂ)) ^ z ≠ 0 := by
      rw [cpow_def_of_ne_zero hne]
      exact Complex.exp_ne_zero _
    rw [show (m + (k + 1)).choose (k + 1) = (m + k + 1).choose (k + 1) by
        rw [show m + (k + 1) = m + k + 1 by omega],
      hcpow]
    field_simp [hk_ne, hzp_ne, hne]
    rw [mul_comm ((k + 1 : ℕ) : ℂ), habs]
    ring

private def finConsEmb (α j : ℕ) : (Fin α → ℕ) ↪ (Fin (α + 1) → ℕ) where
  toFun l' := Fin.cons (α := fun _ : Fin (α + 1) ↦ ℕ) j l'
  inj' := fun l1 l2 h ↦ funext fun i ↦ by simpa using congr_fun h i.succ

@[simp]
private lemma finConsEmb_apply (α j : ℕ) (l' : Fin α → ℕ) :
    finConsEmb α j l' = Fin.cons (α := fun _ : Fin (α + 1) ↦ ℕ) j l' := rfl

/-- Finite-fiber Finset of tuples $l : \mathrm{Fin}\,\alpha \to \mathbb{N}$ summing to $m$. -/
private def tupleSumFinset : (α : ℕ) → ℕ → Finset (Fin α → ℕ)
  | 0, 0 => {fun i ↦ Fin.elim0 i}
  | 0, _ + 1 => ∅
  | α + 1, m =>
      (Finset.range (m + 1)).biUnion fun j ↦
        (tupleSumFinset α (m - j)).map (finConsEmb α j)

private lemma mem_tupleSumFinset {α m : ℕ} {l : Fin α → ℕ} :
    l ∈ tupleSumFinset α m ↔ ∑ k, l k = m := by
  induction α generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [tupleSumFinset, Finset.mem_singleton]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, iff_true]
      ext i
      exact Fin.elim0 i
    | succ m =>
      simp [tupleSumFinset]
  | succ α ih =>
    rw [tupleSumFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_map] at hl
      rcases hl with ⟨l', hl', rfl⟩
      rw [finConsEmb_apply, Fin.sum_univ_succ, Fin.cons_zero]
      have htail : (∑ i : Fin α, Fin.cons (α := fun _ : Fin (α + 1) ↦ ℕ) j l' i.succ) =
          ∑ i : Fin α, l' i := Finset.sum_congr rfl fun i _ ↦ rfl
      rw [htail, ih.mp hl']
      omega
    · intro hsum
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨l 0, Finset.mem_range.mpr (by omega), Finset.mem_map.mpr ?_⟩
      refine ⟨Fin.tail l, ih.mpr (by dsimp [Fin.tail]; omega), ?_⟩
      rw [finConsEmb_apply]
      exact Fin.cons_self_tail l

private lemma card_tupleSumFinset (k m : ℕ) :
    (tupleSumFinset (k + 1) m).card = (m + k).choose k := by
  induction k generalizing m with
  | zero =>
    rw [tupleSumFinset, add_zero, Nat.choose_zero_right, Finset.card_biUnion]
    · have hsum : ∑ j ∈ Finset.range (m + 1),
          ((tupleSumFinset 0 (m - j)).map (finConsEmb 0 j)).card =
          ∑ j ∈ Finset.range (m + 1), if j = m then 1 else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.card_map]
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · simp [tupleSumFinset]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
          rw [hd]
          simp [tupleSumFinset, hlt.ne]
      rw [hsum]
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rw [Finset.mem_map] at hl1 hl2
      rcases hl1 with ⟨l1, _, rfl⟩
      rcases hl2 with ⟨l2, _, heq⟩
      have h0 := congr_fun heq 0
      rw [finConsEmb_apply, finConsEmb_apply, Fin.cons_zero, Fin.cons_zero] at h0
      exact hij h0.symm
  | succ k ih =>
    rw [tupleSumFinset, Finset.card_biUnion]
    · have hcards :
          (∑ j ∈ Finset.range (m + 1),
            ((tupleSumFinset (k + 1) (m - j)).map (finConsEmb (k + 1) j)).card) =
          ∑ i ∈ Finset.range (m + 1), (i + k).choose k := by
        rw [← Finset.sum_flip]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.card_map, Nat.sub_sub_self hjm, ih j]
      rw [hcards, Nat.sum_range_add_choose, show m + k + 1 = m + (k + 1) by omega]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      rw [Finset.mem_map] at hl1 hl2
      rcases hl1 with ⟨l1, _, rfl⟩
      rcases hl2 with ⟨l2, _, heq⟩
      have h0 := congr_fun heq 0
      rw [finConsEmb_apply, finConsEmb_apply, Fin.cons_zero, Fin.cons_zero] at h0
      exact hij h0.symm

private noncomputable def fiberTupleEquiv (α m : ℕ) :
    {l : Fin α → ℕ // ∑ k, l k = m} ≃ tupleSumFinset α m where
  toFun x := ⟨x.1, mem_tupleSumFinset.mpr x.2⟩
  invFun y := ⟨y.1, mem_tupleSumFinset.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma hasSum_fiber_const {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (k m : ℕ) (c : M) :
    HasSum (fun _ : {l : Fin (k + 1) → ℕ // ∑ i, l i = m} ↦ c) (((m + k).choose k) • c) := by
  have hf : HasSum (fun _ : tupleSumFinset (k + 1) m ↦ c) (((m + k).choose k) • c) := by
    have hf0 := hasSum_fintype (fun _ : tupleSumFinset (k + 1) m ↦ c)
    simpa [Finset.sum_const, card_tupleSumFinset] using hf0
  exact (fiberTupleEquiv (k + 1) m).hasSum_iff.mpr hf

/-- Absolute summability of the multi-index alternating Hurwitz series
$\sum_{l \in \mathbb{N}^\alpha} (-1)^{\sum_k l_k} (x + \sum_k l_k)^{-z}$ for $\mathrm{Re}(z) >
\alpha$ and $x > 0$. -/
theorem summable_norm_altMultipleHurwitzZeta_multi (α : ℕ) {z : ℂ} (hz : (α : ℝ) < z.re)
    {x : ℝ} (hx : 0 < x) :
    Summable fun l : Fin α → ℕ ↦
      ‖(-1 : ℂ) ^ (∑ k, l k) / ((x : ℂ) + ∑ k, (l k : ℂ)) ^ z‖ := by
  cases α with
  | zero => exact Summable.of_finite
  | succ k =>
    refine (Equiv.sigmaFiberEquiv (fun l : Fin (k + 1) → ℕ ↦ ∑ i, l i)).summable_iff.mp ?_
    have hnn : ∀ p : Σ m : ℕ, {l : Fin (k + 1) → ℕ // ∑ i, l i = m},
        0 ≤ ((fun l : Fin (k + 1) → ℕ ↦
          ‖(-1 : ℂ) ^ (∑ j, l j) / ((x : ℂ) + ∑ j, (l j : ℂ)) ^ z‖) ∘
            (Equiv.sigmaFiberEquiv (fun l : Fin (k + 1) → ℕ ↦ ∑ i, l i))) p :=
      fun _ ↦ norm_nonneg _
    rw [summable_sigma_of_nonneg hnn]
    have hfiber : ∀ m : ℕ, HasSum
        (fun y : {l : Fin (k + 1) → ℕ // ∑ i, l i = m} ↦
          ‖(-1 : ℂ) ^ (∑ i, y.1 i) / ((x : ℂ) + ∑ i, (y.1 i : ℂ)) ^ z‖)
        (‖(-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖) := by
      intro m
      have hcast_sum : ∀ y : {l : Fin (k + 1) → ℕ // ∑ i, l i = m},
          (∑ i, (y.1 i : ℂ)) = (m : ℂ) := fun y ↦ by exact_mod_cast y.2
      have hconst := hasSum_fiber_const k m (‖(1 : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖)
      have heq_val : ((m + k).choose k) • ‖(1 : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖ =
          ‖(-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z‖ := by
        rw [nsmul_eq_mul, norm_div (1 : ℂ), norm_one,
          norm_div ((-1 : ℂ) ^ m * ((m + k).choose k : ℂ)),
          norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, mul_one_div]
      rw [heq_val] at hconst
      refine hconst.congr_fun fun y ↦ ?_
      rw [y.2, hcast_sum y, norm_div (1 : ℂ), norm_one, norm_div ((-1 : ℂ) ^ m),
        norm_pow, norm_neg, norm_one, one_pow]
    refine ⟨fun m ↦ (hfiber m).summable, ?_⟩
    refine (summable_norm_choose_div_cpow k (by push_cast at hz ⊢; exact hz) hx).congr fun m ↦ ?_
    exact (hfiber m).tsum_eq.symm

/-- Multi-index Dirichlet series representation of `altMultipleHurwitzZeta`: for all $\alpha \ge
1$, $x > 0$, and $\mathrm{Re}(z) > \alpha$,
$\zeta_E^{(\alpha)}(z, x) = \sum_{l \in \mathbb{N}^\alpha} \frac{(-1)^{\sum_k l_k}}{(x + \sum_k
l_k)^z}$. -/
theorem altMultipleHurwitzZeta_eq_tsum {α : ℕ} (hα : 1 ≤ α) {z : ℂ} (hz : (α : ℝ) < z.re)
    {x : ℝ} (hx : 0 < x) :
    altMultipleHurwitzZeta α z x =
      ∑' l : Fin α → ℕ, (-1 : ℂ) ^ (∑ k, l k) / ((x : ℂ) + ∑ k, (l k : ℂ)) ^ z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  rw [altMultipleHurwitzZeta_eq_tsum_nat (Nat.succ_pos k) hz hx]
  have hsub : ∀ m : ℕ, (m + (k + 1) - 1).choose (k + 1 - 1) = (m + k).choose k := fun m ↦ by
    rw [show m + (k + 1) - 1 = m + k by omega, Nat.add_sub_cancel]
  simp_rw [hsub]
  let F : (Fin (k + 1) → ℕ) → ℂ := fun l ↦
    (-1 : ℂ) ^ (∑ i, l i) / ((x : ℂ) + ∑ i, (l i : ℂ)) ^ z
  let eqv := Equiv.sigmaFiberEquiv (fun l : Fin (k + 1) → ℕ ↦ ∑ i, l i)
  have hsum_multi : Summable F :=
    (summable_norm_altMultipleHurwitzZeta_multi (k + 1) hz hx).of_norm
  have hsigma : Summable (F ∘ eqv) := eqv.summable_iff.mpr hsum_multi
  change _ = ∑' l, F l
  have htsum_eq : (∑' p, (F ∘ eqv) p) = ∑' l, F l := eqv.tsum_eq F
  rw [← htsum_eq, hsigma.tsum_sigma' (fun m ↦ hsigma.sigma_factor m)]
  refine tsum_congr fun m ↦ ?_
  have hfiber : HasSum (fun y : {l : Fin (k + 1) → ℕ // ∑ i, l i = m} ↦ (F ∘ eqv) ⟨m, y⟩)
      ((-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z) := by
    have hconst := hasSum_fiber_const k m ((-1 : ℂ) ^ m / ((x : ℂ) + (m : ℂ)) ^ z)
    have hval : ((m + k).choose k) • ((-1 : ℂ) ^ m / ((x : ℂ) + (m : ℂ)) ^ z) =
        (-1 : ℂ) ^ m * ((m + k).choose k : ℂ) / ((x : ℂ) + (m : ℂ)) ^ z := by
      rw [nsmul_eq_mul]
      ring
    rw [hval] at hconst
    refine hconst.congr_fun fun y ↦ ?_
    change (-1 : ℂ) ^ (∑ i, y.1 i) / ((x : ℂ) + ∑ i, (y.1 i : ℂ)) ^ z =
      (-1 : ℂ) ^ m / ((x : ℂ) + (m : ℂ)) ^ z
    have hcast_sum : (∑ i, (y.1 i : ℂ)) = (m : ℂ) := by exact_mod_cast y.2
    rw [y.2, hcast_sum]
  exact hfiber.tsum_eq.symm

/-- Negative-integer interpolation of `altMultipleHurwitzZeta`: for all $\alpha \ge 1$, $x > 0$,
and $n \ge 1$, $\zeta_E^{(\alpha)}(-n, x) = 2^{-\alpha} E_n^{(\alpha)}(x)$. -/
theorem altMultipleHurwitzZeta_neg_nat {α : ℕ} (hα : 1 ≤ α) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 < x) :
    altMultipleHurwitzZeta α (-(n : ℂ)) x =
      (1 / 2 : ℂ) ^ α * Polynomial.aeval (x : ℂ) (higherEulerPoly α n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  clear hα
  induction k generalizing n with
  | zero =>
    simp only [zero_add, pow_one, altMultipleHurwitzZeta_one, higherEulerPoly_one]
    exact altHurwitzZeta_neg_nat hn hx
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hsub : -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [altMultipleHurwitzZeta_succ hk1, hsub, ih (Nat.succ_pos n), ih hn]
    have hrec := congr_arg (Polynomial.aeval (x : ℂ)) (higherEulerPoly_succ_order (k + 1) n)
    rw [map_smul, map_smul, map_add, map_mul, map_sub, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.smul_def, Algebra.smul_def, map_natCast, map_ofNat] at hrec
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := mod_cast Nat.succ_ne_zero k
    rw [pow_succ (1 / 2 : ℂ) (k + 1)]
    apply mul_left_cancel₀ hk_ne
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
    linear_combination -((1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ)) * hrec

/-- The $q$-Hurwitz-Zeta type function $\Im_q(z, x : \alpha) = [2]_q^\alpha q^{-z}
\zeta_E^{(\alpha)}(z, x)$, continuing the multiple alternating Hurwitz-type series to all
$z \in \mathbb{C}$. -/
@[expose] noncomputable def qHurwitzZeta (q : ℝ) (z : ℂ) (x : ℝ) (α : ℕ) : ℂ :=
  (QAnalogue.qInt (q : ℂ) 2) ^ α * (q : ℂ) ^ (-z) * altMultipleHurwitzZeta α z x

/-- Definitional formula for `Papers.arxiv_1205_2854.qHurwitzZeta`. -/
theorem qHurwitzZeta_def (q : ℝ) (z : ℂ) (x : ℝ) (α : ℕ) :
    qHurwitzZeta q z x α =
      (QAnalogue.qInt (q : ℂ) 2) ^ α * (q : ℂ) ^ (-z) * altMultipleHurwitzZeta α z x := rfl

/-- Multi-index Dirichlet series representation of `qHurwitzZeta`: for all $q > 0$, $x > 0$,
$\alpha \ge 1$, and $\mathrm{Re}(z) > \alpha$,
$\Im_q(z, x : \alpha) = [2]_q^\alpha \sum_{l \in \mathbb{N}^\alpha} \frac{(-1)^{\sum_k l_k}}{(q x +
q \sum_k l_k)^z}$. -/
theorem qHurwitzZeta_eq_tsum {q : ℝ} (hq : 0 < q) {z : ℂ} {x : ℝ} (hx : 0 < x) {α : ℕ}
    (hα : 1 ≤ α) (hz : (α : ℝ) < z.re) :
    qHurwitzZeta q z x α =
      (QAnalogue.qInt (q : ℂ) 2) ^ α *
        ∑' l : Fin α → ℕ,
          (-1 : ℂ) ^ (∑ k, l k) / ((q : ℂ) * (x : ℂ) + (q : ℂ) * ∑ k, (l k : ℂ)) ^ z := by
  rw [qHurwitzZeta_def, altMultipleHurwitzZeta_eq_tsum hα hz hx, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun l ↦ ?_
  have hsum_nonneg : 0 ≤ x + ∑ k, (l k : ℝ) :=
    add_nonneg hx.le (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _)
  have hbase : (q : ℂ) * (x : ℂ) + (q : ℂ) * ∑ k, (l k : ℂ) =
      (q : ℂ) * ((x + ∑ k, (l k : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  have hbase' : ((x + ∑ k, (l k : ℝ) : ℝ) : ℂ) = (x : ℂ) + ∑ k, (l k : ℂ) := by push_cast; rfl
  have hcpow : ((q : ℂ) * ((x + ∑ k, (l k : ℝ) : ℝ) : ℂ)) ^ z =
      (q : ℂ) ^ z * ((x + ∑ k, (l k : ℝ) : ℝ) : ℂ) ^ z :=
    mul_cpow_ofReal_nonneg hq.le hsum_nonneg z
  rw [hbase, hcpow, hbase', cpow_neg]
  ring

/-- Negative-integer interpolation formula for `qHurwitzZeta` in terms of the classical
higher-order Genocchi polynomial: for all $q \in \mathbb{R}$, $x > 0$, $\alpha \ge 1$, and
$n \ge 1$, $\Im_q(-n, x : \alpha) = \left(\frac{[2]_q}{2}\right)^\alpha q^n
\frac{G_{n+\alpha}^{(\alpha)}(x)}{\alpha! \binom{n+\alpha}{\alpha}}$. -/
theorem qHurwitzZeta_neg_nat (q : ℝ) {x : ℝ} (hx : 0 < x) {α : ℕ} (hα : 1 ≤ α)
    {n : ℕ} (hn : 1 ≤ n) :
    qHurwitzZeta q (-(n : ℂ)) x α =
      (QAnalogue.qInt (q : ℂ) 2 / 2) ^ α * (q : ℂ) ^ n *
        Polynomial.aeval (x : ℂ) (higherGenocchiPoly α (n + α)) /
          ((α.factorial : ℂ) * ((n + α).choose α : ℂ)) := by
  rw [qHurwitzZeta_def, neg_neg, cpow_natCast, altMultipleHurwitzZeta_neg_nat hα hn hx,
    higherGenocchiPoly_add, map_smul, Algebra.smul_def, map_natCast, Nat.cast_mul]
  have hfac_ne : (α.factorial : ℂ) ≠ 0 := mod_cast Nat.factorial_ne_zero α
  have hch_ne : ((n + α).choose α : ℂ) ≠ 0 :=
    mod_cast (Nat.choose_pos (Nat.le_add_left α n)).ne'
  have h2pow : (QAnalogue.qInt (q : ℂ) 2 / 2) ^ α =
      QAnalogue.qInt (q : ℂ) 2 ^ α * (1 / 2 : ℂ) ^ α := by
    rw [div_eq_mul_one_div, mul_pow]
  rw [h2pow]
  field_simp [hfac_ne, hch_ne]

/-- Explicit evaluation $\Im_q(-1, 1 : 1) = \frac{q(1 + q)}{4}$ for every $q \in \mathbb{R}$. -/
theorem qHurwitzZeta_neg_one_one (q : ℝ) :
    qHurwitzZeta q (-1) 1 1 = (q : ℂ) * (1 + (q : ℂ)) / 4 := by
  have h := qHurwitzZeta_neg_nat q zero_lt_one le_rfl (n := 1) le_rfl
  simp only [Nat.cast_one, pow_one, Nat.factorial_one, one_mul, higherGenocchiPoly_one] at h
  have hc2 : ((Nat.choose (1 + 1) 1 : ℕ) : ℂ) = 2 := by norm_num
  have hq2 : QAnalogue.qInt (q : ℂ) 2 = 1 + (q : ℂ) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  rw [h, hc2, hq2, Polynomial.genocchi_two]
  simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, map_one, ofReal_one]
  ring

/-- Explicit evaluation $\Im_q(-2, 1 : 1) = 0$ for every $q \in \mathbb{R}$. -/
theorem qHurwitzZeta_neg_two_one (q : ℝ) :
    qHurwitzZeta q (-2) 1 1 = 0 := by
  have h := qHurwitzZeta_neg_nat q zero_lt_one le_rfl (n := 2) (by decide)
  have hcast : (-(2 : ℕ) : ℂ) = -2 := by norm_num
  rw [hcast, higherGenocchiPoly_one] at h
  have hg3 : Polynomial.aeval (1 : ℂ) (Polynomial.genocchi 3) = 0 := by
    have h1 := Polynomial.eval_genocchi_one_add_genocchiNumber 3
    simp only [genocchiNumber_three, add_zero, (by decide : (3 : ℕ) ≠ 1), ite_false] at h1
    have h2 : Polynomial.aeval (algebraMap ℚ ℂ 1) (Polynomial.genocchi 3) =
        algebraMap ℚ ℂ ((Polynomial.genocchi 3).eval 1) :=
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (1 : ℚ) (Polynomial.genocchi 3)
    rw [map_one] at h2
    rw [h2, h1, map_zero]
  rw [h, ofReal_one, hg3]
  ring

end MultipleAndQHurwitzZeta

end Papers.arxiv_1205_2854

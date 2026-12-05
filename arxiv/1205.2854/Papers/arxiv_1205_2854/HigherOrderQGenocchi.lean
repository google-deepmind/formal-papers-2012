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
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi

/-!
# Higher-Order $q$-Genocchi Numbers, Polynomials, and Rubin's $q$-Differential Operator

This module formalizes the core definitions and algebraic theorems of Section 2 of
Araci--Acikgoz--Seo, *"A new family of $q$-analogue of Genocchi numbers and polynomials of
higher order"* (`arXiv:1205.2854v1`):

* Formal $q$-exponential series `formalQExp`, generating series `qGenocchiGenSeries`
  $S_q(t:\alpha) = ([2]_q t / (e_q(t) + 1))^\alpha$ and `qGenocchiPolyGenSeries`
  $S_q(x, t:\alpha) = S_q(t:\alpha) e_q(x t)$, higher-order $q$-Genocchi numbers
  `higherQGenocchiNumber` $G_{n,q}^{(\alpha)}$, evaluations `higherQGenocchiEval`
  $G_{n,q}^{(\alpha)}(x)$, polynomials `higherQGenocchiPoly`, and non-commutative algebra
  evaluations `evalHigherQGenocchiAlg`, together with $q = 1$ specializations and $q \to 1^-$
  limits;
* Operator evaluation identity (`sum_div_qFactorial_mul_iterate_qDeriv_pow`), the binomial
  representation of $G_{j,q}^{(\alpha)}(x)$ (`higherQGenocchiEval_eq_sum`), and the Appell-type
  Jackson $q$-derivative rule (`qDeriv_higherQGenocchiEval`);
* The $q$-commuting addition law (`evalHigherQGenocchiAlg_add_of_qComm` and its reversed-order
  dual `evalHigherQGenocchiAlg_add_of_qComm_symm`) together with a $2 \times 2$ matrix
  counterexample to the factor ordering stated in the source;
* Order-additivity convolution (`higherQGenocchiEval_add_order`);
* Rubin's $q$-differential operator `rubinQDeriv` $\partial_q$, its classical limit
  $\lim_{q \to 1} \partial_q f(x) = f'(x)$ (`tendsto_rubinQDeriv_of_hasDerivAt`), the repaired
  action on $G_{n,q}^{(\alpha)}(x)$ and even/odd splitting (`rubinQDeriv_higherQGenocchiEval`,
  `rubinQDeriv_higherQGenocchiEval_even_odd`, `sum_qBinom_rubinCoeff_eq_even_odd`), compiling
  counterexamples to the un-repaired source formulas, and the limit formula
  $\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n-1, 1}^{(\alpha)}(x)$
  (`tendsto_rubinQDeriv_higherQGenocchiEval_nhdsLT_one`).

## Main declarations

- `Papers.arxiv_1205_2854.formalQExp`, `Papers.arxiv_1205_2854.qGenocchiGenSeries`,
  `Papers.arxiv_1205_2854.qGenocchiPolyGenSeries`, `Papers.arxiv_1205_2854.higherQGenocchiNumber`,
  `Papers.arxiv_1205_2854.higherQGenocchiEval`, `Papers.arxiv_1205_2854.higherQGenocchiPoly`,
  `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg`: generating series, numbers, polynomials, and
  algebra evaluations of higher-order $q$-Genocchi families.
- `Papers.arxiv_1205_2854.higherQGenocchiNumber_one_left_one`,
  `Papers.arxiv_1205_2854.higherQGenocchiEval_one_left_one`,
  `Papers.arxiv_1205_2854.tendsto_higherQGenocchiNumber_nhdsLT_one`,
  `Papers.arxiv_1205_2854.tendsto_higherQGenocchiEval_nhdsLT_one`: classical $q = 1$ bridges and
  $q \to 1^-$ limits.
- `Papers.arxiv_1205_2854.sum_div_qFactorial_mul_iterate_qDeriv_pow`,
  `Papers.arxiv_1205_2854.higherQGenocchiEval_eq_sum`,
  `Papers.arxiv_1205_2854.qDeriv_higherQGenocchiEval`: operator expansion, $q$-binomial expansion,
  and Jackson $q$-derivative Appell law.
- `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm`,
  `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm_symm`,
  `Papers.arxiv_1205_2854.erratum_thm23_qComm_order_counterexample`: $q$-commuting addition
  theorems and counterexample to the reversed factor order under $y x = q x y$.
- `Papers.arxiv_1205_2854.higherQGenocchiEval_add_order`: order-additivity convolution for
  $G_{l,q}^{(\alpha + \beta)}(x)$.
- `Papers.arxiv_1205_2854.rubinQDeriv`, `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_of_hasDerivAt`,
  `Papers.arxiv_1205_2854.rubinCoeffPaper`, `Papers.arxiv_1205_2854.rubinCoeff`,
  `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval`,
  `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval_even_odd`,
  `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeff_eq_even_odd`,
  `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_nhdsLT_one`,
  `Papers.arxiv_1205_2854.erratum_thm25_rubin_sign_counterexample`,
  `Papers.arxiv_1205_2854.erratum_thm26_even_odd_counterexample`,
  `Papers.arxiv_1205_2854.erratum_cor27_identity_counterexample`: Rubin's $q$-differential
  operator, repaired formulas, classical limits, and counterexamples.

## Source correspondence

- `main.tex` (`arXiv:1205.2854v1`, Section 2):
  - Eqs. (9) and (11): `Papers.arxiv_1205_2854.formalQExp`,
    `Papers.arxiv_1205_2854.qGenocchiGenSeries`, `Papers.arxiv_1205_2854.qGenocchiPolyGenSeries`,
    `Papers.arxiv_1205_2854.higherQGenocchiNumber`, `Papers.arxiv_1205_2854.higherQGenocchiEval`,
    `Papers.arxiv_1205_2854.higherQGenocchiPoly`,
    `Papers.arxiv_1205_2854.higherQGenocchiNumber_one_left_one`,
    `Papers.arxiv_1205_2854.higherQGenocchiEval_one_left_one`,
    `Papers.arxiv_1205_2854.tendsto_higherQGenocchiNumber_nhdsLT_one`,
    `Papers.arxiv_1205_2854.tendsto_higherQGenocchiEval_nhdsLT_one`.
  - Eq. (10): `Papers.arxiv_1205_2854.sum_div_qFactorial_mul_iterate_qDeriv_pow`.
  - Theorem 2.1: `Papers.arxiv_1205_2854.higherQGenocchiEval_eq_sum`,
    `Papers.arxiv_1205_2854.eval_higherQGenocchiPoly`.
  - Theorem 2.2: `Papers.arxiv_1205_2854.qDeriv_higherQGenocchiEval`.
  - Theorem 2.3: `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm`,
    `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg_add_of_qComm_symm`,
    `Papers.arxiv_1205_2854.erratum_thm23_qComm_order_counterexample`.
  - Theorem 2.4 (Eqs. (12) and (13)):
    `Papers.arxiv_1205_2854.higherQGenocchiEval_add_order`.
  - Eqs. (18) and (19): `Papers.arxiv_1205_2854.rubinQDeriv`,
    `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_of_hasDerivAt`.
  - Theorem 2.5 (Eq. (20)): `Papers.arxiv_1205_2854.rubinCoeffPaper`,
    `Papers.arxiv_1205_2854.rubinCoeff`, `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval`,
    `Papers.arxiv_1205_2854.erratum_thm25_rubin_sign_counterexample`.
  - Theorem 2.6 (Eq. (21)): `Papers.arxiv_1205_2854.rubinQDeriv_higherQGenocchiEval_even_odd`,
    `Papers.arxiv_1205_2854.erratum_thm26_even_odd_counterexample`.
  - Corollary 2.7: `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeff_eq_even_odd`,
    `Papers.arxiv_1205_2854.sum_qBinom_rubinCoeffPaper_eq_even_odd`,
    `Papers.arxiv_1205_2854.erratum_cor27_identity_counterexample`.
  - Corollary 2.8: `Papers.arxiv_1205_2854.tendsto_rubinQDeriv_higherQGenocchiEval_nhdsLT_one`.

## Implementation notes

- **Theorem 2.3 (`arXiv:1205.2854v1`, Section 2)**: Under the stated commutation law
  $y x = q x y$, one has $e_q(z(x+y)) = e_q(zx) e_q(zy)$ (not $e_q(zy) e_q(zx)$), giving
  $G_{n,q}^{(\alpha)}(x + y) = \sum_{j=0}^n \binom{n}{j}_q G_{j,q}^{(\alpha)}(x) y^{n-j}$. The
  factor ordering $y^{n-j} G_{j,q}^{(\alpha)}(x)$ holds under $x y = q y x$
  (`evalHigherQGenocchiAlg_add_of_qComm_symm`) and fails under $y x = q x y$
  (`erratum_thm23_qComm_order_counterexample`).
- **Theorem 2.5 (`arXiv:1205.2854v1`, Eq. (20))**: From
  $\partial_q(t^l)(x) = \frac{1}{2(1-q)} (q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l -
  2(-1)^l) x^{l-1}$, the final term in $T_q(l)$ carries $-2(-1)^l$ rather than $+2(-1)^l$
  (`rubinQDeriv_higherQGenocchiEval`, `erratum_thm25_rubin_sign_counterexample`).
- **Theorem 2.6 (`arXiv:1205.2854v1`, Eq. (21)) and Corollary 2.7**: In the
  even/odd split, the $x^{2l-1}$ and $x^{2l}$ factors were omitted and the constant-term and
  odd-sum signs do not match $\partial_q G_{n,q}^{(\alpha)}(x)$. The repaired statements and
  counterexamples are in `rubinQDeriv_higherQGenocchiEval_even_odd`,
  `sum_qBinom_rubinCoeff_eq_even_odd`, `sum_qBinom_rubinCoeffPaper_eq_even_odd`,
  `erratum_thm26_even_odd_counterexample`, and `erratum_cor27_identity_counterexample`.
-/

public section

namespace Papers.arxiv_1205_2854

open Filter Finset
open scoped Topology

/-! ### Formal $q$-exponential and generating series of higher-order $q$-Genocchi families -/

section GeneratingSeries

variable {K : Type*} [Field K]

/-- Formal $q$-exponential power series $e_q(t) = \sum_{n=0}^\infty ([n]_q!)^{-1} t^n$. -/
@[expose] noncomputable def formalQExp (q : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ (QAnalogue.qFactorial q n)⁻¹

/-- Explicit power-series definition of `Papers.arxiv_1205_2854.formalQExp`. -/
theorem formalQExp_def (q : K) :
    formalQExp q = PowerSeries.mk fun n ↦ (QAnalogue.qFactorial q n)⁻¹ := rfl

@[simp, grind =] theorem coeff_formalQExp (q : K) (n : ℕ) :
    PowerSeries.coeff n (formalQExp q) = (QAnalogue.qFactorial q n)⁻¹ :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_formalQExp (q : K) :
    PowerSeries.constantCoeff (formalQExp q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalQExp, QAnalogue.qFactorial_zero,
    inv_one]

/-- The power series $e_q(t) + 1$ is a unit whenever $2 \neq 0$ in `K`. -/
theorem isUnit_formalQExp_add_one (q : K) (h2 : (2 : K) ≠ 0) :
    IsUnit (formalQExp q + 1) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, constantCoeff_formalQExp, map_one,
    one_add_one_eq_two]
  exact isUnit_iff_ne_zero.mpr h2

/-- Over any field of characteristic zero, $e_q(t) + 1$ is a unit in $K\llbracket t \rrbracket$. -/
theorem isUnit_formalQExp_add_one_of_charZero [CharZero K] (q : K) :
    IsUnit (formalQExp q + 1) :=
  isUnit_formalQExp_add_one q two_ne_zero

/-- At $q = 1$ over a field with `[Algebra ℚ K]`, `Papers.arxiv_1205_2854.formalQExp 1` coincides
with `PowerSeries.exp K`. -/
theorem formalQExp_one_left [Algebra ℚ K] :
    formalQExp (1 : K) = PowerSeries.exp K := by
  ext n
  rw [coeff_formalQExp, QAnalogue.qFactorial_one_left, PowerSeries.coeff_exp,
    one_div, map_inv₀, map_natCast]

/-- Formal generating series
$S_q(t:\alpha) = \bigl(\frac{[2]_q t}{e_q(t) + 1}\bigr)^\alpha \in K\llbracket t \rrbracket$. -/
@[expose] noncomputable def qGenocchiGenSeries (q : K) (α : ℕ) : PowerSeries K :=
  (PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X * (formalQExp q + 1)⁻¹) ^ α

/-- Explicit definition of `Papers.arxiv_1205_2854.qGenocchiGenSeries`. -/
theorem qGenocchiGenSeries_def (q : K) (α : ℕ) :
    qGenocchiGenSeries q α =
      (PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X * (formalQExp q + 1)⁻¹) ^ α := rfl

@[simp, grind =] theorem qGenocchiGenSeries_zero (q : K) :
    qGenocchiGenSeries q 0 = 1 := by
  rw [qGenocchiGenSeries_def, pow_zero]

/-- Multiplicativity of $S_q(t:\alpha)$ in the order parameter:
$S_q(t:\alpha + \beta) = S_q(t:\alpha) S_q(t:\beta)$. -/
theorem qGenocchiGenSeries_add (q : K) (α β : ℕ) :
    qGenocchiGenSeries q (α + β) = qGenocchiGenSeries q α * qGenocchiGenSeries q β := by
  rw [qGenocchiGenSeries_def, pow_add, qGenocchiGenSeries_def, qGenocchiGenSeries_def]

/-- Functional equation $(e_q(t) + 1) S_q(t:1) = [2]_q t$ whenever $2 \neq 0$ in `K`. -/
theorem formalQExp_add_one_mul_qGenocchiGenSeries_one (q : K) (h2 : (2 : K) ≠ 0) :
    (formalQExp q + 1) * qGenocchiGenSeries q 1 =
      PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X := by
  have hcu : PowerSeries.constantCoeff (formalQExp q + 1) ≠ 0 := by
    rw [map_add, constantCoeff_formalQExp, map_one, one_add_one_eq_two]; exact h2
  rw [qGenocchiGenSeries_def, pow_one, mul_comm (PowerSeries.C (QAnalogue.qInt q 2) *
      PowerSeries.X), ← mul_assoc, mul_comm (formalQExp q + 1),
    PowerSeries.inv_mul_cancel _ hcu, one_mul]

/-- Formal generating series $S_q(x, t:\alpha) = S_q(t:\alpha) e_q(x t)$. -/
@[expose] noncomputable def qGenocchiPolyGenSeries (q : K) (α : ℕ) (x : K) : PowerSeries K :=
  qGenocchiGenSeries q α * PowerSeries.rescale x (formalQExp q)

/-- Explicit definition of `Papers.arxiv_1205_2854.qGenocchiPolyGenSeries`. -/
theorem qGenocchiPolyGenSeries_def (q : K) (α : ℕ) (x : K) :
    qGenocchiPolyGenSeries q α x =
      qGenocchiGenSeries q α * PowerSeries.rescale x (formalQExp q) := rfl

@[simp, grind =] theorem qGenocchiPolyGenSeries_zero_right (q : K) (α : ℕ) :
    qGenocchiPolyGenSeries q α 0 = qGenocchiGenSeries q α := by
  rw [qGenocchiPolyGenSeries_def, PowerSeries.rescale_zero, RingHom.comp_apply,
    constantCoeff_formalQExp, map_one, mul_one]

/-- Order-splitting factorization $S_q(x, t:\alpha + \beta) = S_q(t:\alpha) S_q(x, t:\beta)$. -/
theorem qGenocchiPolyGenSeries_add (q : K) (α β : ℕ) (x : K) :
    qGenocchiPolyGenSeries q (α + β) x =
      qGenocchiGenSeries q α * qGenocchiPolyGenSeries q β x := by
  rw [qGenocchiPolyGenSeries_def, qGenocchiGenSeries_add, mul_assoc, qGenocchiPolyGenSeries_def]

/-- Higher-order $q$-Genocchi number $G_{n,q}^{(\alpha)} = [n]_q! \cdot [t^n] S_q(t:\alpha)$. -/
@[expose] noncomputable def higherQGenocchiNumber (q : K) (α n : ℕ) : K :=
  QAnalogue.qFactorial q n * PowerSeries.coeff n (qGenocchiGenSeries q α)

/-- Explicit definition of `Papers.arxiv_1205_2854.higherQGenocchiNumber`. -/
theorem higherQGenocchiNumber_def (q : K) (α n : ℕ) :
    higherQGenocchiNumber q α n =
      QAnalogue.qFactorial q n * PowerSeries.coeff n (qGenocchiGenSeries q α) := rfl

/-- Higher-order $q$-Genocchi polynomial evaluation
$G_{n,q}^{(\alpha)}(x) = [n]_q! \cdot [t^n] S_q(x, t:\alpha)$. -/
@[expose] noncomputable def higherQGenocchiEval (q : K) (α n : ℕ) (x : K) : K :=
  QAnalogue.qFactorial q n * PowerSeries.coeff n (qGenocchiPolyGenSeries q α x)

/-- Explicit definition of `Papers.arxiv_1205_2854.higherQGenocchiEval`. -/
theorem higherQGenocchiEval_def (q : K) (α n : ℕ) (x : K) :
    higherQGenocchiEval q α n x =
      QAnalogue.qFactorial q n * PowerSeries.coeff n (qGenocchiPolyGenSeries q α x) := rfl

@[simp, grind =] theorem higherQGenocchiEval_zero (q : K) (α n : ℕ) :
    higherQGenocchiEval q α n 0 = higherQGenocchiNumber q α n := by
  rw [higherQGenocchiEval_def, qGenocchiPolyGenSeries_zero_right, higherQGenocchiNumber_def]

/-- The $n$-th higher-order $q$-Genocchi polynomial
$G_{n,q}^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k}_q G_{k,q}^{(\alpha)} X^{n-k} \in K[X]$. -/
@[expose] noncomputable def higherQGenocchiPoly (q : K) (α n : ℕ) : Polynomial K :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial (n - k) (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k)

/-- Explicit definition of `Papers.arxiv_1205_2854.higherQGenocchiPoly`. -/
theorem higherQGenocchiPoly_def (q : K) (α n : ℕ) :
    higherQGenocchiPoly q α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k) := rfl

/-- Evaluation of the higher-order $q$-Genocchi polynomial at an element $a$ of a `K`-algebra
`A`. -/
@[expose] noncomputable def evalHigherQGenocchiAlg {A : Type*} [Ring A] [Algebra K A]
    (q : K) (α n : ℕ) (a : A) : A :=
  ∑ k ∈ Finset.range (n + 1),
    (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k) • a ^ (n - k)

/-- Explicit definition of `Papers.arxiv_1205_2854.evalHigherQGenocchiAlg`. -/
theorem evalHigherQGenocchiAlg_def {A : Type*} [Ring A] [Algebra K A]
    (q : K) (α n : ℕ) (a : A) :
    evalHigherQGenocchiAlg q α n a =
      ∑ k ∈ Finset.range (n + 1),
        (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k) • a ^ (n - k) := rfl

/-- In `K` itself, `evalHigherQGenocchiAlg` agrees with evaluating `higherQGenocchiPoly`. -/
theorem evalHigherQGenocchiAlg_self (q : K) (α n : ℕ) (x : K) :
    evalHigherQGenocchiAlg q α n x = (higherQGenocchiPoly q α n).eval x := by
  rw [evalHigherQGenocchiAlg_def, higherQGenocchiPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, smul_eq_mul]

@[simp, grind =] theorem evalHigherQGenocchiAlg_zero {A : Type*} [Ring A] [Algebra K A]
    (q : K) (α n : ℕ) :
    evalHigherQGenocchiAlg q α n (0 : A) = higherQGenocchiNumber q α n • (1 : A) := by
  rw [evalHigherQGenocchiAlg_def, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    QAnalogue.qBinom_self, one_mul]
  have hzero :
      ∑ k ∈ Finset.range n,
        (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k) • (0 : A) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), smul_zero]
  rw [hzero, zero_add]

@[simp, grind =] theorem higherQGenocchiNumber_zero_left (q : K) (n : ℕ) :
    higherQGenocchiNumber q 0 n = if n = 0 then 1 else 0 := by
  rw [higherQGenocchiNumber_def, qGenocchiGenSeries_zero, PowerSeries.coeff_one]
  split_ifs with hn <;> simp [hn]

/-- Vanishing below the order: $G_{n,q}^{(\alpha)} = 0$ whenever $n < \alpha$. -/
theorem higherQGenocchiNumber_eq_zero_of_lt (q : K) {α n : ℕ} (h : n < α) :
    higherQGenocchiNumber q α n = 0 := by
  rw [higherQGenocchiNumber_def, qGenocchiGenSeries_def]
  have hpow :
      (PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.X * (formalQExp q + 1)⁻¹) ^ α =
        PowerSeries.X ^ α * (PowerSeries.C (QAnalogue.qInt q 2) * (formalQExp q + 1)⁻¹) ^ α := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hzero :
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (PowerSeries.X ^ α) *
          PowerSeries.coeff (n - k)
            ((PowerSeries.C (QAnalogue.qInt q 2) * (formalQExp q + 1)⁻¹) ^ α) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hka : k < α := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hk) h
      rw [PowerSeries.coeff_X_pow]; simp only [hka.ne, ↓reduceIte, zero_mul]
  rw [hzero, mul_zero]

@[simp, grind =] theorem higherQGenocchiNumber_succ_zero (q : K) (α : ℕ) :
    higherQGenocchiNumber q (α + 1) 0 = 0 :=
  higherQGenocchiNumber_eq_zero_of_lt q (Nat.succ_pos α)

/-- Coefficient recurrence for $S_q(t:1)$ when $2 \neq 0$:
$\sum_{k=0}^n ([n - k]_q!)^{-1} [t^k] S_q(t:1) + [t^n] S_q(t:1) = \delta_{n, 1} [2]_q$. -/
theorem coeff_qGenocchiGenSeries_one_recurrence (q : K) (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (QAnalogue.qFactorial q (n - k))⁻¹ * PowerSeries.coeff k (qGenocchiGenSeries q 1)) +
      PowerSeries.coeff n (qGenocchiGenSeries q 1) =
    if n = 1 then QAnalogue.qInt q 2 else 0 := by
  have h := congr_arg (PowerSeries.coeff n) (formalQExp_add_one_mul_qGenocchiGenSeries_one q h2)
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (formalQExp q) * PowerSeries.coeff (n - k) (qGenocchiGenSeries q 1) =
        ∑ k ∈ Finset.range (n + 1),
          (QAnalogue.qFactorial q (n - k))⁻¹ * PowerSeries.coeff k (qGenocchiGenSeries q 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_formalQExp, Nat.add_sub_cancel, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk)]
  rw [hsum] at h
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> simp

/-- Explicit recurrence for the coefficients of $S_q(t:1)$ when $2 \neq 0$. -/
theorem coeff_qGenocchiGenSeries_one_succ (q : K) (h2 : (2 : K) ≠ 0) (m : ℕ) :
    PowerSeries.coeff (m + 1) (qGenocchiGenSeries q 1) =
      (2 : K)⁻¹ * ((if m = 0 then QAnalogue.qInt q 2 else 0) -
        ∑ k ∈ Finset.range (m + 1),
          (QAnalogue.qFactorial q (m + 1 - k))⁻¹ *
            PowerSeries.coeff k (qGenocchiGenSeries q 1)) := by
  have h := coeff_qGenocchiGenSeries_one_recurrence q h2 (m + 1)
  rw [Finset.sum_range_succ, Nat.sub_self, QAnalogue.qFactorial_zero, inv_one, one_mul] at h
  have hite : (if m + 1 = 1 then QAnalogue.qInt q 2 else 0) =
      if m = 0 then QAnalogue.qInt q 2 else 0 := by
    rcases eq_or_ne m 0 with rfl | hm <;> simp [*]
  rw [hite] at h
  apply mul_left_cancel₀ h2
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  linear_combination h

/-- Explicit value $G_{1,q}^{(1)} = [2]_q / 2$ whenever $2 \neq 0$ in `K`. -/
theorem higherQGenocchiNumber_one_one (q : K) (h2 : (2 : K) ≠ 0) :
    higherQGenocchiNumber q 1 1 = QAnalogue.qInt q 2 / 2 := by
  have hc0 : PowerSeries.coeff 0 (qGenocchiGenSeries q 1) = 0 := by
    simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_succ_zero q 0
  rw [higherQGenocchiNumber_def, QAnalogue.qFactorial_one_right, one_mul,
    coeff_qGenocchiGenSeries_one_succ q h2 0]
  simp [hc0, div_eq_inv_mul]

/-- Explicit value $G_{2,q}^{(1)} = -[2]_q^2 / 4$ whenever $2 \neq 0$ in `K`. -/
theorem higherQGenocchiNumber_one_two (q : K) (h2 : (2 : K) ≠ 0) :
    higherQGenocchiNumber q 1 2 = -(QAnalogue.qInt q 2) ^ 2 / 4 := by
  have hc0 : PowerSeries.coeff 0 (qGenocchiGenSeries q 1) = 0 := by
    simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_succ_zero q 0
  have hc1 : PowerSeries.coeff 1 (qGenocchiGenSeries q 1) = QAnalogue.qInt q 2 / 2 := by
    simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_one_one q h2
  have hfac2 : QAnalogue.qFactorial q 2 = QAnalogue.qInt q 2 := by
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, one_mul]
  rw [higherQGenocchiNumber_def, hfac2, coeff_qGenocchiGenSeries_one_succ q h2 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1, mul_zero,
    show 1 + 1 - 1 = 1 by decide, QAnalogue.qFactorial_one_right, inv_one, one_mul,
    show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  rw [show (4 : K) = 2 * 2 by ring, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Explicit value $G_{3,q}^{(1)} = (q - 1)(1 + q)(1 + q + q^2) / 8$ whenever $2 \neq 0$ and
$[2]_q \neq 0$ in `K`. -/
theorem higherQGenocchiNumber_one_three (q : K) (h2 : (2 : K) ≠ 0)
    (hq2 : QAnalogue.qInt q 2 ≠ 0) :
    higherQGenocchiNumber q 1 3 = (q - 1) * (1 + q) * (1 + q + q ^ 2) / 8 := by
  have hc0 : PowerSeries.coeff 0 (qGenocchiGenSeries q 1) = 0 := by
    simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_succ_zero q 0
  have hc1 : PowerSeries.coeff 1 (qGenocchiGenSeries q 1) = QAnalogue.qInt q 2 / 2 := by
    simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_one_one q h2
  have hfac2 : QAnalogue.qFactorial q 2 = QAnalogue.qInt q 2 := by
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, one_mul]
  have hc2 : PowerSeries.coeff 2 (qGenocchiGenSeries q 1) = -QAnalogue.qInt q 2 / 4 := by
    have h := higherQGenocchiNumber_one_two q h2
    rw [higherQGenocchiNumber_def, hfac2] at h
    apply mul_left_cancel₀ hq2; rw [h]; ring
  have hqInt2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hqInt3 : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by rw [QAnalogue.qInt_succ, hqInt2]
  have hfac3 : QAnalogue.qFactorial q 3 = (1 + q) * (1 + q + q ^ 2) := by
    rw [QAnalogue.qFactorial_succ, hfac2, hqInt2, hqInt3]
  rw [higherQGenocchiNumber_def, hfac3, coeff_qGenocchiGenSeries_one_succ q h2 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1, hc2, mul_zero,
    show 2 + 1 - 1 = 2 by decide, show 2 + 1 - 2 = 1 by decide, hfac2,
    QAnalogue.qFactorial_one_right, inv_one, one_mul, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
  rw [hqInt2] at hq2 ⊢
  rw [show (4 : K) = 2 * 2 by ring, show (8 : K) = 2 * 2 * 2 by ring]
  field_simp [h2, hq2]; ring

end GeneratingSeries

/-! ### $q$-Binomial expansion and polynomial evaluation -/

section BinomialExpansion

variable {K : Type*} [Field K]

/-- For any field `K` and $q \in K$ with $[k]_q! \neq 0$ for all $k \le j$,
$G_{j,q}^{(\alpha)}(x) = \sum_{n=0}^j \binom{j}{n}_q x^{j-n} G_{n,q}^{(\alpha)}$. -/
theorem higherQGenocchiEval_eq_sum {q : K} {j : ℕ}
    (hq : ∀ k ≤ j, QAnalogue.qFactorial q k ≠ 0) (α : ℕ) (x : K) :
    higherQGenocchiEval q α j x =
      ∑ n ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j n * x ^ (j - n) * higherQGenocchiNumber q α n := by
  rw [higherQGenocchiEval_def, qGenocchiPolyGenSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnj : n ≤ j := Finset.mem_range_succ_iff.mp hn
  have hfnj : QAnalogue.qFactorial q (j - n) ≠ 0 := hq (j - n) (Nat.sub_le j n)
  rw [PowerSeries.coeff_rescale, coeff_formalQExp, higherQGenocchiNumber_def]
  calc
    QAnalogue.qFactorial q j * (PowerSeries.coeff n (qGenocchiGenSeries q α) *
        (x ^ (j - n) * (QAnalogue.qFactorial q (j - n))⁻¹))
        = (QAnalogue.qBinom q j n * (QAnalogue.qFactorial q n * QAnalogue.qFactorial q (j - n))) *
            (PowerSeries.coeff n (qGenocchiGenSeries q α) *
              (x ^ (j - n) * (QAnalogue.qFactorial q (j - n))⁻¹)) := by
          rw [QAnalogue.qBinom_mul_qFactorial q hnj]
    _ = QAnalogue.qBinom q j n * x ^ (j - n) *
          (QAnalogue.qFactorial q n * PowerSeries.coeff n (qGenocchiGenSeries q α)) *
          (QAnalogue.qFactorial q (j - n) * (QAnalogue.qFactorial q (j - n))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hfnj, mul_one]

/-- Complex specialization of the $q$-binomial expansion for $\lVert q \rVert < 1$:
$G_{j,q}^{(\alpha)}(x) = \sum_{n=0}^j \binom{j}{n}_q x^{j-n} G_{n,q}^{(\alpha)}$. -/
theorem higherQGenocchiEval_eq_sum_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (α j : ℕ) (x : ℂ) :
    higherQGenocchiEval q α j x =
      ∑ n ∈ Finset.range (j + 1),
        QAnalogue.qBinom q j n * x ^ (j - n) * higherQGenocchiNumber q α n :=
  higherQGenocchiEval_eq_sum (fun k _ ↦ QCalculus.qFactorial_ne_zero_of_norm_lt_one hq k) α x

/-- Evaluating `higherQGenocchiPoly q α j` at $x \in K$ agrees with `higherQGenocchiEval q α j x`
whenever $[k]_q! \neq 0$ for all $k \le j$. -/
theorem eval_higherQGenocchiPoly {q : K} {j : ℕ}
    (hq : ∀ k ≤ j, QAnalogue.qFactorial q k ≠ 0) (α : ℕ) (x : K) :
    (higherQGenocchiPoly q α j).eval x = higherQGenocchiEval q α j x := by
  rw [higherQGenocchiPoly_def, higherQGenocchiEval_eq_sum hq,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]; ring

/-- Explicit evaluation $G_{2,q}^{(1)}(x) = [2]_q^2 x / 2 - [2]_q^2 / 4$ when $2 \neq 0$ and
$[2]_q \neq 0$. -/
theorem higherQGenocchiEval_one_two (q : K) (h2 : (2 : K) ≠ 0)
    (hq2 : QAnalogue.qInt q 2 ≠ 0) (x : K) :
    higherQGenocchiEval q 1 2 x =
      (QAnalogue.qInt q 2) ^ 2 * x / 2 - (QAnalogue.qInt q 2) ^ 2 / 4 := by
  have hfac : ∀ k ≤ 2, QAnalogue.qFactorial q k ≠ 0 := by
    intro k hk
    interval_cases k
    · simp
    · simp
    · simpa [QAnalogue.qFactorial_succ] using hq2
  rw [higherQGenocchiEval_eq_sum hfac 1 x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    higherQGenocchiNumber_succ_zero, mul_zero, QAnalogue.qBinom_one_right,
    QAnalogue.qBinom_self, one_mul, higherQGenocchiNumber_one_one q h2,
    higherQGenocchiNumber_one_two q h2]
  ring

/-- Explicit evaluation of $G_{3,q}^{(1)}(x)$ when $2 \neq 0$, $[2]_q \neq 0$, and
$[3]_q \neq 0$. -/
theorem higherQGenocchiEval_one_three (q : K) (h2 : (2 : K) ≠ 0)
    (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0) (x : K) :
    higherQGenocchiEval q 1 3 x =
      QAnalogue.qInt q 3 * QAnalogue.qInt q 2 * x ^ 2 / 2 -
        QAnalogue.qInt q 3 * (QAnalogue.qInt q 2) ^ 2 * x / 4 +
        (q - 1) * (1 + q) * (1 + q + q ^ 2) / 8 := by
  have hfac : ∀ k ≤ 3, QAnalogue.qFactorial q k ≠ 0 := by
    intro k hk
    interval_cases k
    · simp
    · simp
    · simpa [QAnalogue.qFactorial_succ] using hq2
    · rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right,
        one_mul]
      exact mul_ne_zero hq2 hq3
  have hb2 : QAnalogue.qBinom q 3 2 = QAnalogue.qInt q 3 := by
    rw [← QAnalogue.qBinom_sub_self q (by decide : 2 ≤ 3), show 3 - 2 = 1 by decide,
      QAnalogue.qBinom_one_right]
  rw [higherQGenocchiEval_eq_sum hfac 1 x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    higherQGenocchiNumber_succ_zero, mul_zero, QAnalogue.qBinom_one_right, hb2,
    QAnalogue.qBinom_self, one_mul, higherQGenocchiNumber_one_one q h2,
    higherQGenocchiNumber_one_two q h2, higherQGenocchiNumber_one_three q h2 hq2]
  ring

end BinomialExpansion

/-! ### Classical $q = 1$ bridges and $q \to 1^-$ limits -/

section ClassicalLimit

/-- At $q = 1$ and $\alpha = 1$ over a field with `[Algebra ℚ K]`, the generating series
`qGenocchiGenSeries 1 1` coincides with `PowerSeries.genocchi K`. -/
theorem qGenocchiGenSeries_one_left_one {K : Type*} [Field K] [Algebra ℚ K] :
    qGenocchiGenSeries (1 : K) 1 = PowerSeries.genocchi K := by
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  have hu : IsUnit (PowerSeries.exp K + 1) := by
    rw [← formalQExp_one_left]
    exact isUnit_formalQExp_add_one (1 : K) h2
  apply hu.mul_left_cancel
  rw [← formalQExp_one_left, formalQExp_add_one_mul_qGenocchiGenSeries_one (1 : K) h2,
    formalQExp_one_left, PowerSeries.exp_add_one_mul_genocchi K, QAnalogue.qInt_one_left,
    Nat.cast_ofNat, two_smul, map_ofNat, two_mul]

/-- At $q = 1$ and $\alpha = 1$ over a field with `[Algebra ℚ K]`, $G_{n,1}^{(1)}$ equals the
classical Genocchi number $G_n$. -/
theorem higherQGenocchiNumber_one_left_one {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) :
    higherQGenocchiNumber (1 : K) 1 n = algebraMap ℚ K (genocchiNumber n) := by
  rw [higherQGenocchiNumber_def, QAnalogue.qFactorial_one_left, qGenocchiGenSeries_one_left_one,
    PowerSeries.coeff_genocchi, ← map_natCast (algebraMap ℚ K), ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At $q = 1$ and $\alpha = 1$ over a field with `[Algebra ℚ K]`, $G_{n,1}^{(1)}(x)$ equals
`Polynomial.aeval x (Polynomial.genocchi n)`. -/
theorem higherQGenocchiEval_one_left_one {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) (x : K) :
    higherQGenocchiEval (1 : K) 1 n x = Polynomial.aeval x (Polynomial.genocchi n) := by
  have hfac : ∀ k ≤ n, QAnalogue.qFactorial (1 : K) k ≠ 0 := fun k _ ↦ by
    rw [QAnalogue.qFactorial_one_left, ← map_natCast (algebraMap ℚ K), ← map_zero (algebraMap ℚ K)]
    exact (algebraMap ℚ K).injective.ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [higherQGenocchiEval_eq_sum hfac 1 x, Polynomial.aeval_genocchi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QAnalogue.qBinom_one_left, higherQGenocchiNumber_one_left_one]
  ring

private lemma tendsto_coeff_qGenocchiGenSeries_one_nhdsLT_one (n : ℕ) :
    Tendsto (fun q : ℝ ↦ PowerSeries.coeff n (qGenocchiGenSeries (q : ℂ) 1))
      (𝓝[<] 1) (𝓝 (PowerSeries.coeff n (qGenocchiGenSeries (1 : ℂ) 1))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h0 : ∀ q : ℂ, PowerSeries.coeff 0 (qGenocchiGenSeries q 1) = 0 := fun q ↦ by
        simpa [higherQGenocchiNumber_def] using higherQGenocchiNumber_succ_zero q 0
      simp [h0]
    | succ m =>
      have hsum :
          Tendsto (fun q : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qFactorial (q : ℂ) (m + 1 - k))⁻¹ *
                PowerSeries.coeff k (qGenocchiGenSeries (q : ℂ) 1)) (𝓝[<] 1)
            (𝓝 (∑ k ∈ Finset.range (m + 1),
              (QAnalogue.qFactorial (1 : ℂ) (m + 1 - k))⁻¹ *
                PowerSeries.coeff k (qGenocchiGenSeries (1 : ℂ) 1))) := by
        refine tendsto_finsetSum _ fun k hk ↦ ?_
        have hfac :
            Tendsto (fun q : ℝ ↦ (QAnalogue.qFactorial (q : ℂ) (m + 1 - k))⁻¹)
              (𝓝[<] 1) (𝓝 ((QAnalogue.qFactorial (1 : ℂ) (m + 1 - k))⁻¹)) := by
          rw [QAnalogue.qFactorial_one_left]
          exact (QCalculus.tendsto_qFactorial_nhdsLT_one (m + 1 - k)).inv₀
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - k)))
        exact hfac.mul (ih k (Finset.mem_range.mp hk))
      have hite :
          Tendsto (fun q : ℝ ↦ if m = 0 then QAnalogue.qInt (q : ℂ) 2 else 0)
            (𝓝[<] 1) (𝓝 (if m = 0 then QAnalogue.qInt (1 : ℂ) 2 else 0)) := by
        split_ifs
        · simpa [QAnalogue.qInt_one_left] using QCalculus.tendsto_qInt_nhdsLT_one 2
        · exact tendsto_const_nhds
      have hlim := (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul (hite.sub hsum)
      rw [← coeff_qGenocchiGenSeries_one_succ (1 : ℂ) two_ne_zero m] at hlim
      exact hlim.congr fun q ↦ (coeff_qGenocchiGenSeries_one_succ (q : ℂ) two_ne_zero m).symm

private lemma tendsto_coeff_qGenocchiGenSeries_nhdsLT_one (α n : ℕ) :
    Tendsto (fun q : ℝ ↦ PowerSeries.coeff n (qGenocchiGenSeries (q : ℂ) α))
      (𝓝[<] 1) (𝓝 (PowerSeries.coeff n (qGenocchiGenSeries (1 : ℂ) α))) := by
  induction α generalizing n with
  | zero => simp
  | succ α ih =>
    have hfun : ∀ q : ℂ, PowerSeries.coeff n (qGenocchiGenSeries q (α + 1)) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (qGenocchiGenSeries q α) *
          PowerSeries.coeff (n - k) (qGenocchiGenSeries q 1) := fun q ↦ by
      rw [qGenocchiGenSeries_add, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [hfun]
    exact tendsto_finsetSum _ fun k _ ↦
      (ih k).mul (tendsto_coeff_qGenocchiGenSeries_one_nhdsLT_one (n - k))

/-- Classical $q \to 1^-$ limit for higher-order $q$-Genocchi numbers:
$\lim_{q \to 1^-} G_{n,q}^{(\alpha)} = G_{n,1}^{(\alpha)}$. -/
theorem tendsto_higherQGenocchiNumber_nhdsLT_one (α n : ℕ) :
    Tendsto (fun q : ℝ ↦ higherQGenocchiNumber (q : ℂ) α n)
      (𝓝[<] 1) (𝓝 (higherQGenocchiNumber (1 : ℂ) α n)) := by
  have hfac : Tendsto (fun q : ℝ ↦ QAnalogue.qFactorial (q : ℂ) n)
      (𝓝[<] 1) (𝓝 (QAnalogue.qFactorial (1 : ℂ) n)) := by
    rw [QAnalogue.qFactorial_one_left]; exact QCalculus.tendsto_qFactorial_nhdsLT_one n
  simpa only [higherQGenocchiNumber_def] using
    hfac.mul (tendsto_coeff_qGenocchiGenSeries_nhdsLT_one α n)

/-- Classical $q \to 1^-$ limit for higher-order $q$-Genocchi polynomials:
$\lim_{q \to 1^-} G_{n,q}^{(\alpha)}(x) = G_{n,1}^{(\alpha)}(x)$. -/
theorem tendsto_higherQGenocchiEval_nhdsLT_one (α n : ℕ) (x : ℂ) :
    Tendsto (fun q : ℝ ↦ higherQGenocchiEval (q : ℂ) α n x)
      (𝓝[<] 1) (𝓝 (higherQGenocchiEval (1 : ℂ) α n x)) := by
  have hfac : ∀ k ≤ n, QAnalogue.qFactorial (1 : ℂ) k ≠ 0 := fun k _ ↦ by
    rw [QAnalogue.qFactorial_one_left]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [higherQGenocchiEval_eq_sum hfac]
  have hsum :
      Tendsto (fun q : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom (q : ℂ) n k * x ^ (n - k) * higherQGenocchiNumber (q : ℂ) α k)
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom (1 : ℂ) n k * x ^ (n - k) * higherQGenocchiNumber (1 : ℂ) α k)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hbin : Tendsto (fun q : ℝ ↦ QAnalogue.qBinom (q : ℂ) n k)
        (𝓝[<] 1) (𝓝 (QAnalogue.qBinom (1 : ℂ) n k)) := by
      rw [QAnalogue.qBinom_one_left]; exact QCalculus.tendsto_qBinom_nhdsLT_one n k
    exact (hbin.mul tendsto_const_nhds).mul (tendsto_higherQGenocchiNumber_nhdsLT_one α k)
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2
  exact (higherQGenocchiEval_eq_sum_of_norm_lt_one hqnorm α n x).symm

/-- At $\alpha = 1$, $\lim_{q \to 1^-} G_{n,q}^{(1)}(x) = G_n(x)$, recovering the classical
Genocchi polynomial evaluation. -/
theorem tendsto_higherQGenocchiEval_one_nhdsLT_one (n : ℕ) (x : ℂ) :
    Tendsto (fun q : ℝ ↦ higherQGenocchiEval (q : ℂ) 1 n x)
      (𝓝[<] 1) (𝓝 (Polynomial.aeval x (Polynomial.genocchi n))) := by
  simpa only [higherQGenocchiEval_one_left_one] using
    tendsto_higherQGenocchiEval_nhdsLT_one 1 n x

end ClassicalLimit

/-! ### Operator identity and Jackson $q$-derivative of $G_{n,q}^{(\alpha)}(x)$ -/

section JacksonQDeriv

private lemma iterate_qDeriv_const_mul_pow {q : ℂ} (hq : q ≠ 1) (n k : ℕ) (c x : ℂ) :
    (QCalculus.qDeriv q)^[n] (fun t : ℂ ↦ c * t ^ k) x =
      if n ≤ k then
        c * (QAnalogue.qBinom q k n * QAnalogue.qFactorial q n * x ^ (k - n))
      else 0 := by
  induction n generalizing k c x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hfun : QCalculus.qDeriv q (fun t : ℂ ↦ c * t ^ k) =
        fun t ↦ (c * QAnalogue.qInt q k) * t ^ (k - 1) := by
      ext t
      by_cases ht : t = 0
      · subst ht
        rw [QCalculus.qDeriv_zero, deriv_const_mul _ (differentiableAt_pow _), deriv_pow_field]
        rcases k with _ | _ | m <;> simp
      · rw [QCalculus.qDeriv_const_mul _ _ _ ht, QCalculus.qDeriv_pow hq, mul_assoc]
    rw [hfun, ih (k - 1) (c * QAnalogue.qInt q k) x]
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      by_cases hnm : n ≤ m
      · have hnm' : n + 1 ≤ m + 1 := Nat.succ_le_succ hnm
        simp only [hnm, ↓reduceIte, hnm', Nat.succ_sub_succ]
        rw [QAnalogue.qFactorial_succ]
        calc
          c * QAnalogue.qInt q (m + 1) *
              (QAnalogue.qBinom q m n * QAnalogue.qFactorial q n * x ^ (m - n))
              = c * ((QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m n) *
                  QAnalogue.qFactorial q n * x ^ (m - n)) := by ring
          _ = c * ((QAnalogue.qBinom q (m + 1) (n + 1) * QAnalogue.qInt q (n + 1)) *
                QAnalogue.qFactorial q n * x ^ (m - n)) := by
              rw [QAnalogue.qBinom_succ_mul_qInt]
          _ = _ := by ring
      · have hnm' : ¬ (n + 1 ≤ m + 1) := fun h ↦ hnm (Nat.le_of_succ_le_succ h)
        simp only [hnm, ↓reduceIte, hnm']

/-- For $\lVert q \rVert < 1$, applying the operator series $S_q(D_q : \alpha)$ to $x^k$ gives
$\sum_{n=0}^k \frac{G_{n,q}^{(\alpha)}}{[n]_q!} D_q^n(x^k) = G_{k,q}^{(\alpha)}(x)$. -/
theorem sum_div_qFactorial_mul_iterate_qDeriv_pow {q : ℂ} (hq : ‖q‖ < 1) (α k : ℕ) (x : ℂ) :
    ∑ n ∈ Finset.range (k + 1),
        (higherQGenocchiNumber q α n / QAnalogue.qFactorial q n) *
          (QCalculus.qDeriv q)^[n] (fun t : ℂ ↦ t ^ k) x =
      higherQGenocchiEval q α k x := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  rw [higherQGenocchiEval_eq_sum_of_norm_lt_one hq α k x]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : n ≤ k := Finset.mem_range_succ_iff.mp hn
  have hfn : QAnalogue.qFactorial q n ≠ 0 := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq n
  have hpow : (QCalculus.qDeriv q)^[n] (fun t : ℂ ↦ t ^ k) x =
      QAnalogue.qBinom q k n * QAnalogue.qFactorial q n * x ^ (k - n) := by
    simpa [hnk] using iterate_qDeriv_const_mul_pow hq1 n k 1 x
  rw [hpow]
  field_simp [hfn]

/-- Appell-type Jackson $q$-derivative identity: for $\lVert q \rVert < 1$,
$\alpha, n \in \mathbb{N}$, and $x \in \mathbb{C}$,
$D_q G_{n,q}^{(\alpha)}(x) = [n]_q G_{n-1,q}^{(\alpha)}(x)$. -/
theorem qDeriv_higherQGenocchiEval {q : ℂ} (hq : ‖q‖ < 1) (α n : ℕ) (x : ℂ) :
    QCalculus.qDeriv q (fun t ↦ higherQGenocchiEval q α n t) x =
      QAnalogue.qInt q n * higherQGenocchiEval q α (n - 1) x := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have hpoly : (fun t ↦ higherQGenocchiEval q α n t) =
      fun t ↦ ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * higherQGenocchiNumber q α k * t ^ (n - k) := by
    ext t; rw [higherQGenocchiEval_eq_sum_of_norm_lt_one hq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hpoly]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, higherQGenocchiEval_eq_sum_of_norm_lt_one hq]
    by_cases hx : x = 0
    · subst hx
      rw [QCalculus.qDeriv_zero, deriv_fun_sum fun k _ ↦ (differentiableAt_pow _).const_mul _]
      rw [Finset.sum_congr rfl fun k _ ↦ by
        rw [deriv_const_mul _ (differentiableAt_pow _), deriv_pow_field]]
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
        add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rw [Nat.sub_self, pow_zero, show k + 1 - k = 1 by omega, Nat.cast_one, mul_one,
          Nat.sub_self, pow_zero, mul_one, QAnalogue.qBinom_self,
          ← QAnalogue.qBinom_sub_self q (Nat.le_succ k), show k + 1 - k = 1 by omega,
          QAnalogue.qBinom_one_right]
        ring
      · rw [zero_pow (by omega), zero_pow (by omega)]; ring
    · rw [QCalculus.qDeriv_fun_sum (Finset.range (m + 2)) q _ hx, Finset.sum_range_succ]
      have hlast :
          QCalculus.qDeriv q (fun t : ℂ ↦
            QAnalogue.qBinom q (m + 1) (m + 1) * higherQGenocchiNumber q α (m + 1) *
              t ^ (m + 1 - (m + 1))) x = 0 := by simp
      rw [hlast, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [QCalculus.qDeriv_const_mul _ _ _ hx, QCalculus.qDeriv_pow hq1,
        show m + 1 - k - 1 = m - k by omega]
      calc
        QAnalogue.qBinom q (m + 1) k * higherQGenocchiNumber q α k *
            (QAnalogue.qInt q (m + 1 - k) * x ^ (m - k))
            = (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) *
                x ^ (m - k) * higherQGenocchiNumber q α k := by ring
        _ = QAnalogue.qInt q (m + 1) *
              (QAnalogue.qBinom q m k * x ^ (m - k) * higherQGenocchiNumber q α k) := by
            rw [QAnalogue.qBinom_mul_qInt_sub]; ring

end JacksonQDeriv

/-! ### Non-commutative $q$-commuting addition law and counterexample -/

section QCommAddition

private lemma add_pow_of_qComm_aux {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {q : K} {x y : A} (hxy : y * x = q • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k)) := by
  have hmul : ∀ m : ℕ, y * x ^ m = q ^ m • (x ^ m * y) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        y * x ^ (m + 1) = (y * x ^ m) * x := by rw [pow_succ, mul_assoc]
        _ = (q ^ m • (x ^ m * y)) * x := by rw [ih]
        _ = q ^ m • (x ^ m * (y * x)) := by rw [smul_mul_assoc, mul_assoc]
        _ = q ^ m • (x ^ m * (q • (x * y))) := by rw [hxy]
        _ = (q ^ m * q) • ((x ^ m * x) * y) := by
            rw [mul_smul_comm, smul_smul, mul_assoc]
        _ = q ^ (m + 1) • (x ^ (m + 1) * y) := by rw [← pow_succ, ← pow_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 :
        ∑ k ∈ Finset.range (n + 1), x * (QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k • (x ^ (k + 1) * y ^ (n + 1 - (k + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.succ_sub_succ]
    have h2 :
        ∑ k ∈ Finset.range (n + 1), y * (QAnalogue.qBinom q n k • (x ^ k * y ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1),
            (q ^ k * QAnalogue.qBinom q n k) • (x ^ k * y ^ (n + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      rw [mul_smul_comm, ← mul_assoc, hmul k, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ',
        show n - k + 1 = n + 1 - k by omega, mul_comm (QAnalogue.qBinom q n k)]
    rw [h1, h2]
    have htop :
        ∑ k ∈ Finset.range n,
            QAnalogue.qBinom q n k • (x ^ (k + 1) * y ^ (n + 1 - (k + 1))) +
          ∑ k ∈ Finset.range n,
            (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) • (x ^ (k + 1) * y ^ (n + 1 - (k + 1))) =
          ∑ k ∈ Finset.range n,
            QAnalogue.qBinom q (n + 1) (k + 1) • (x ^ (k + 1) * y ^ (n + 1 - (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, add_comm, ← QAnalogue.qBinom_succ_succ]
    rw [Finset.sum_range_succ' (fun k ↦
        QAnalogue.qBinom q (n + 1) k • (x ^ k * y ^ (n + 1 - k))),
      Finset.sum_range_succ' (fun k ↦
        (q ^ k * QAnalogue.qBinom q n k) • (x ^ k * y ^ (n + 1 - k))),
      Finset.sum_range_succ (fun k ↦
        QAnalogue.qBinom q n k • (x ^ (k + 1) * y ^ (n + 1 - (k + 1)))),
      Finset.sum_range_succ (fun k ↦
        QAnalogue.qBinom q (n + 1) (k + 1) • (x ^ (k + 1) * y ^ (n + 1 - (k + 1))))]
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self,
      Nat.sub_zero, Nat.sub_self, mul_one]
    rw [← htop]
    abel

private lemma qBinom_mul_qBinom_eq {K : Type*} [Field K] (q : K) {n k j : ℕ}
    (hkj : k ≤ j) (hjn : j ≤ n) :
    QAnalogue.qBinom q n k * QAnalogue.qBinom q (n - k) (j - k) =
      QAnalogue.qBinom q n j * QAnalogue.qBinom q j k := by
  have hpoly :
      QAnalogue.polyQBinom K n k * QAnalogue.polyQBinom K (n - k) (j - k) =
        QAnalogue.polyQBinom K n j * QAnalogue.polyQBinom K j k := by
    have hreg :
        IsRegular (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k) *
          QAnalogue.polyQFactorial K (n - j)) :=
      ((QAnalogue.isRegular_polyQFactorial K k).mul
        (QAnalogue.isRegular_polyQFactorial K (j - k))).mul
        (QAnalogue.isRegular_polyQFactorial K (n - j))
    apply hreg.right
    have hkn : k ≤ n := hkj.trans hjn
    have hjk : j - k ≤ n - k := Nat.sub_le_sub_right hjn k
    have hsub : n - k - (j - k) = n - j := by omega
    have h1 :
        QAnalogue.polyQBinom K n k * QAnalogue.polyQBinom K (n - k) (j - k) *
            (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k) *
              QAnalogue.polyQFactorial K (n - j)) =
          QAnalogue.polyQFactorial K n := by
      have ha :
          QAnalogue.polyQBinom K (n - k) (j - k) *
              (QAnalogue.polyQFactorial K (j - k) * QAnalogue.polyQFactorial K (n - j)) =
            QAnalogue.polyQFactorial K (n - k) := by
        simpa only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, hsub] using
          QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial K) hjk
      have hb :
          QAnalogue.polyQBinom K n k *
              (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (n - k)) =
            QAnalogue.polyQFactorial K n := by
        simpa only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
          QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial K) hkn
      calc
        QAnalogue.polyQBinom K n k * QAnalogue.polyQBinom K (n - k) (j - k) *
              (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k) *
                QAnalogue.polyQFactorial K (n - j))
            = QAnalogue.polyQBinom K n k * (QAnalogue.polyQFactorial K k *
                (QAnalogue.polyQBinom K (n - k) (j - k) *
                  (QAnalogue.polyQFactorial K (j - k) * QAnalogue.polyQFactorial K (n - j)))) := by
              ring
        _ = QAnalogue.polyQBinom K n k *
              (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (n - k)) := by rw [ha]
        _ = QAnalogue.polyQFactorial K n := hb
    have h2 :
        QAnalogue.polyQBinom K n j * QAnalogue.polyQBinom K j k *
            (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k) *
              QAnalogue.polyQFactorial K (n - j)) =
          QAnalogue.polyQFactorial K n := by
      have ha :
          QAnalogue.polyQBinom K j k *
              (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k)) =
            QAnalogue.polyQFactorial K j := by
        simpa only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
          QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial K) hkj
      have hb :
          QAnalogue.polyQBinom K n j *
              (QAnalogue.polyQFactorial K j * QAnalogue.polyQFactorial K (n - j)) =
            QAnalogue.polyQFactorial K n := by
        simpa only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
          QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial K) hjn
      calc
        QAnalogue.polyQBinom K n j * QAnalogue.polyQBinom K j k *
              (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k) *
                QAnalogue.polyQFactorial K (n - j))
            = QAnalogue.polyQBinom K n j * ((QAnalogue.polyQBinom K j k *
                (QAnalogue.polyQFactorial K k * QAnalogue.polyQFactorial K (j - k))) *
                QAnalogue.polyQFactorial K (n - j)) := by ring
        _ = QAnalogue.polyQBinom K n j *
              (QAnalogue.polyQFactorial K j * QAnalogue.polyQFactorial K (n - j)) := by rw [ha]
        _ = QAnalogue.polyQFactorial K n := hb
    exact h1.trans h2.symm
  have hev := congr_arg (Polynomial.eval q) hpoly
  simpa only [Polynomial.eval_mul, QAnalogue.eval_polyQBinom] using hev

/-- For $q$-commuting elements $x, y$ in a `K`-algebra `A` satisfying $y x = q \cdot (x y)$,
$G_{n,q}^{(\alpha)}(x + y) = \sum_{j=0}^n \binom{n}{j}_q G_{j,q}^{(\alpha)}(x) y^{n-j}$. -/
theorem evalHigherQGenocchiAlg_add_of_qComm {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {q : K} {x y : A} (hxy : y * x = q • (x * y)) (α n : ℕ) :
    evalHigherQGenocchiAlg q α n (x + y) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j • (evalHigherQGenocchiAlg q α j x * y ^ (n - j)) := by
  rw [evalHigherQGenocchiAlg_def]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k) • (x + y) ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
            QAnalogue.qBinom q (n - k) r) • (x ^ r * y ^ (n - k - r)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [add_pow_of_qComm_aux hxy (n - k), Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
  have h2 :
      ∑ j ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n j • (evalHigherQGenocchiAlg q α j x * y ^ (n - j)) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
          (QAnalogue.qBinom q n j * QAnalogue.qBinom q j k * higherQGenocchiNumber q α k) •
            (x ^ (j - k) * y ^ (n - j)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [evalHigherQGenocchiAlg_def, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, smul_smul, mul_assoc]
  rw [h1, h2]
  have h3 :
      ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - k + 1),
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
            QAnalogue.qBinom q (n - k) r) • (x ^ r * y ^ (n - k - r)) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc k n,
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
            QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      exact Finset.sum_bij (fun r _ ↦ k + r)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun r _ ↦ by rw [Nat.add_sub_cancel_left, show n - k - r = n - (k + r) by omega])
  rw [h3]
  have hswap :
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc k n,
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
            QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) =
        ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
          (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
            QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) := by
    have hf1 : ∀ k ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.Icc k n,
            (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
              QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) =
          ∑ j ∈ Finset.range (n + 1), if k ≤ j then
            (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
              QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) else 0 :=
      fun k _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    have hf2 : ∀ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (j + 1),
            (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
              QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) =
          ∑ k ∈ Finset.range (n + 1), if k ≤ j then
            (QAnalogue.qBinom q n k * higherQGenocchiNumber q α k *
              QAnalogue.qBinom q (n - k) (j - k)) • (x ^ (j - k) * y ^ (n - j)) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hf1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj ↦ (hf2 j hj).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have hkj : k ≤ j := Finset.mem_range_succ_iff.mp hk
  congr 1; linear_combination higherQGenocchiNumber q α k * qBinom_mul_qBinom_eq q hkj hjn

/-- Reversed-commutation form: when $x y = q \cdot (y x)$ in a `K`-algebra `A`,
$G_{n,q}^{(\alpha)}(x + y) = \sum_{j=0}^n \binom{n}{j}_q y^{n-j} G_{j,q}^{(\alpha)}(x)$. -/
theorem evalHigherQGenocchiAlg_add_of_qComm_symm {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {q : K} {x y : A} (hxy : x * y = q • (y * x)) (α n : ℕ) :
    evalHigherQGenocchiAlg q α n (x + y) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j • (y ^ (n - j) * evalHigherQGenocchiAlg q α j x) := by
  have hop : (MulOpposite.op y) * (MulOpposite.op x) =
      q • ((MulOpposite.op x) * (MulOpposite.op y)) := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hxy, MulOpposite.op_smul]
  have h := evalHigherQGenocchiAlg_add_of_qComm (A := MulOpposite A) hop α n
  have hmap : ∀ (m : ℕ) (a : A), evalHigherQGenocchiAlg q α m (MulOpposite.op a) =
      MulOpposite.op (evalHigherQGenocchiAlg q α m a) := fun m a ↦ by
    rw [evalHigherQGenocchiAlg_def, evalHigherQGenocchiAlg_def]
    induction Finset.range (m + 1) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ih, MulOpposite.op_add,
        MulOpposite.op_smul, MulOpposite.op_pow]
  rw [← MulOpposite.op_add, hmap n (x + y)] at h
  apply MulOpposite.op_injective
  have hunop : ∑ j ∈ Finset.range (n + 1), QAnalogue.qBinom q n j •
        (evalHigherQGenocchiAlg q α j (MulOpposite.op x) * MulOpposite.op y ^ (n - j)) =
      MulOpposite.op (∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n j • (y ^ (n - j) * evalHigherQGenocchiAlg q α j x)) := by
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, MulOpposite.op_add,
        MulOpposite.op_smul, MulOpposite.op_mul, MulOpposite.op_pow, hmap]
  exact h.trans hunop

/-- Counterexample in $M_2(\mathbb{C})$ at $q = 1/2$, $\alpha = 1$, $n = 3$ refuting the reversed
factor ordering $y^{n-j} G_{j,q}^{(\alpha)}(x)$ under $y x = q x y$. -/
theorem erratum_thm23_qComm_order_counterexample :
    ∃ (x y : Matrix (Fin 2) (Fin 2) ℂ), y * x = (1 / 2 : ℂ) • (x * y) ∧
      evalHigherQGenocchiAlg (1 / 2 : ℂ) 1 3 (x + y) ≠ ∑ j ∈ Finset.range 4,
        QAnalogue.qBinom (1 / 2 : ℂ) 3 j •
          (y ^ (3 - j) * evalHigherQGenocchiAlg (1 / 2 : ℂ) 1 j x) := by
  let x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let y : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℂ) else if i = 1 ∧ j = 1 then 1 else 0
  have hcomm : y * x = (1 / 2 : ℂ) • (x * y) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, Matrix.mul_apply]
  refine ⟨x, y, hcomm, ?_⟩
  intro heq
  rw [evalHigherQGenocchiAlg_add_of_qComm hcomm 1 3] at heq
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  have hq2 : QAnalogue.qInt (1 / 2 : ℂ) 2 = 3 / 2 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; norm_num
  have hq3 : QAnalogue.qInt (1 / 2 : ℂ) 3 = 7 / 4 := by rw [QAnalogue.qInt_succ, hq2]; norm_num
  have hb32 : QAnalogue.qBinom (1 / 2 : ℂ) 3 2 = 7 / 4 := by
    rw [← QAnalogue.qBinom_sub_self (1 / 2 : ℂ) (by decide : 2 ≤ 3), show 3 - 2 = 1 by decide,
      QAnalogue.qBinom_one_right, hq3]
  have hG1 : higherQGenocchiNumber (1 / 2 : ℂ) 1 1 = 3 / 4 := by
    rw [higherQGenocchiNumber_one_one _ two_ne_zero, hq2]; norm_num
  have hG2 : higherQGenocchiNumber (1 / 2 : ℂ) 1 2 = -9 / 16 := by
    rw [higherQGenocchiNumber_one_two _ two_ne_zero, hq2]; norm_num
  have hG3 : higherQGenocchiNumber (1 / 2 : ℂ) 1 3 = -21 / 128 := by
    rw [higherQGenocchiNumber_one_three _ two_ne_zero (by rw [hq2]; norm_num)]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, evalHigherQGenocchiAlg_def,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, QAnalogue.qBinom_self, hb32, hq2, hq3,
    higherQGenocchiNumber_succ_zero, hG1, hG2, hG3] at h01
  norm_num [x, y, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h01

end QCommAddition

/-! ### Order-additivity convolution -/

section OrderAdditivity

variable {K : Type*} [Field K]

/-- Order-additivity convolution: for any field `K` and $q \in K$,
$G_{l,q}^{(\alpha + \beta)}(x) = \sum_{n=0}^l \binom{l}{n}_q G_{n,q}^{(\alpha)}
G_{l-n,q}^{(\beta)}(x)$. -/
theorem higherQGenocchiEval_add_order (q : K) (α β l : ℕ) (x : K) :
    higherQGenocchiEval q (α + β) l x =
      ∑ n ∈ Finset.range (l + 1), QAnalogue.qBinom q l n *
        higherQGenocchiNumber q α n * higherQGenocchiEval q β (l - n) x := by
  rw [higherQGenocchiEval_def, qGenocchiPolyGenSeries_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnl : n ≤ l := Finset.mem_range_succ_iff.mp hn
  rw [higherQGenocchiNumber_def, higherQGenocchiEval_def,
    ← QAnalogue.qBinom_mul_qFactorial q hnl]; ring

end OrderAdditivity

/-! ### Rubin's $q$-differential operator $\partial_q$, monomial action, and classical limits -/

section RubinOperator

/-- Rubin's $q$-differential operator
$\partial_q(f)(x) = \frac{f(q^{-1} x) + f(-q^{-1} x) - f(q x) + f(-q x) - 2 f(-x)}{2 (1 - q) x}$. -/
@[expose] noncomputable def rubinQDeriv (q : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (f (q⁻¹ * x) + f (-(q⁻¹ * x)) - f (q * x) + f (-(q * x)) - 2 * f (-x)) / (2 * (1 - q) * x)

/-- Unfolding of `Papers.arxiv_1205_2854.rubinQDeriv`. -/
theorem rubinQDeriv_def (q : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    rubinQDeriv q f x =
      (f (q⁻¹ * x) + f (-(q⁻¹ * x)) - f (q * x) + f (-(q * x)) - 2 * f (-x)) /
        (2 * (1 - q) * x) := rfl

/-- Constant functions have zero Rubin $q$-derivative. -/
theorem rubinQDeriv_const (q c x : ℂ) : rubinQDeriv q (fun _ ↦ c) x = 0 := by
  rw [rubinQDeriv_def, show c + c - c + c - 2 * c = 0 by ring, zero_div]

/-- Additivity of `Papers.arxiv_1205_2854.rubinQDeriv`. -/
theorem rubinQDeriv_add (q : ℂ) (f g : ℂ → ℂ) (x : ℂ) :
    rubinQDeriv q (fun t ↦ f t + g t) x = rubinQDeriv q f x + rubinQDeriv q g x := by
  simp only [rubinQDeriv_def, ← add_div]; congr 1; ring

/-- Left scalar linearity of `Papers.arxiv_1205_2854.rubinQDeriv`. -/
theorem rubinQDeriv_const_mul (q c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    rubinQDeriv q (fun t ↦ c * f t) x = c * rubinQDeriv q f x := by
  simp only [rubinQDeriv_def, mul_div_assoc']; congr 1; ring

/-- Finite-sum linearity of `Papers.arxiv_1205_2854.rubinQDeriv`. -/
theorem rubinQDeriv_fun_sum {ι : Type*} (s : Finset ι) (q : ℂ) (f : ι → ℂ → ℂ) (x : ℂ) :
    rubinQDeriv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, rubinQDeriv q (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rubinQDeriv_def]
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [rubinQDeriv_add, ih]

/-- Un-repaired Rubin monomial factor (with `+ 2 * (-1)^l`):
$T_q^{\mathrm{paper}}(l) = q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l + 2 (-1)^l$. -/
@[expose] noncomputable def rubinCoeffPaper (q : ℂ) (l : ℕ) : ℂ :=
  q ^ (-(l : ℤ)) + (-1) ^ l * q ^ (-(l : ℤ)) - q ^ l + (-1) ^ l * q ^ l + 2 * (-1) ^ l

/-- Explicit unfolding of `Papers.arxiv_1205_2854.rubinCoeffPaper`. -/
theorem rubinCoeffPaper_def (q : ℂ) (l : ℕ) :
    rubinCoeffPaper q l =
      q ^ (-(l : ℤ)) + (-1) ^ l * q ^ (-(l : ℤ)) - q ^ l + (-1) ^ l * q ^ l + 2 * (-1) ^ l := rfl

/-- Repaired Rubin monomial factor (with `- 2 * (-1)^l`):
$T_q(l) = q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l - 2 (-1)^l$. -/
@[expose] noncomputable def rubinCoeff (q : ℂ) (l : ℕ) : ℂ :=
  q ^ (-(l : ℤ)) + (-1) ^ l * q ^ (-(l : ℤ)) - q ^ l + (-1) ^ l * q ^ l - 2 * (-1) ^ l

/-- Explicit unfolding of `Papers.arxiv_1205_2854.rubinCoeff`. -/
theorem rubinCoeff_def (q : ℂ) (l : ℕ) :
    rubinCoeff q l =
      q ^ (-(l : ℤ)) + (-1) ^ l * q ^ (-(l : ℤ)) - q ^ l + (-1) ^ l * q ^ l - 2 * (-1) ^ l := rfl

/-- On even indices $2 l$, `rubinCoeff q (2 * l) = 2 * (q ^ (-(2 * l : ℤ)) - 1)`. -/
theorem rubinCoeff_even (q : ℂ) (l : ℕ) :
    rubinCoeff q (2 * l) = 2 * (q ^ (-(2 * l : ℤ)) - 1) := by
  rw [rubinCoeff_def, show (-1 : ℂ) ^ (2 * l) = 1 by rw [pow_mul, neg_one_sq, one_pow],
    show ((2 * l : ℕ) : ℤ) = (2 * l : ℤ) by push_cast; rfl]; ring

/-- On odd indices $2 l + 1$, `rubinCoeff q (2 * l + 1) = 2 * (1 - q ^ (2 * l + 1))`. -/
theorem rubinCoeff_odd (q : ℂ) (l : ℕ) :
    rubinCoeff q (2 * l + 1) = 2 * (1 - q ^ (2 * l + 1)) := by
  rw [rubinCoeff_def, show (-1 : ℂ) ^ (2 * l + 1) = -1 by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring]; ring

/-- On even indices $2 l$, `rubinCoeffPaper q (2 * l) = 2 * (q ^ (-(2 * l : ℤ)) + 1)`. -/
theorem rubinCoeffPaper_even (q : ℂ) (l : ℕ) :
    rubinCoeffPaper q (2 * l) = 2 * (q ^ (-(2 * l : ℤ)) + 1) := by
  rw [rubinCoeffPaper_def, show (-1 : ℂ) ^ (2 * l) = 1 by rw [pow_mul, neg_one_sq, one_pow],
    show ((2 * l : ℕ) : ℤ) = (2 * l : ℤ) by push_cast; rfl]; ring

/-- On odd indices $2 l + 1$, `rubinCoeffPaper q (2 * l + 1) = -2 * (q ^ (2 * l + 1) + 1)`. -/
theorem rubinCoeffPaper_odd (q : ℂ) (l : ℕ) :
    rubinCoeffPaper q (2 * l + 1) = -2 * (q ^ (2 * l + 1) + 1) := by
  rw [rubinCoeffPaper_def, show (-1 : ℂ) ^ (2 * l + 1) = -1 by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring]; ring

/-- Action of Rubin's operator on monomials $t \mapsto t^l$ for $x \neq 0$:
$\partial_q(t^l)(x) = (2(1-q))^{-1} T_q(l) x^{l - 1}$. -/
theorem rubinQDeriv_pow (q : ℂ) (l : ℕ) {x : ℂ} (hx : x ≠ 0) :
    rubinQDeriv q (fun t ↦ t ^ l) x = (2 * (1 - q))⁻¹ * rubinCoeff q l * x ^ ((l : ℤ) - 1) := by
  rw [rubinQDeriv_def, rubinCoeff_def]
  have hneg : ∀ a : ℂ, (-a) ^ l = (-1 : ℂ) ^ l * a ^ l := fun a ↦ by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hinv : (q⁻¹) ^ l = q ^ (-(l : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hxz : x ^ l / x = x ^ ((l : ℤ) - 1) := by rw [zpow_sub_one₀ hx, zpow_natCast, div_eq_mul_inv]
  rw [hneg (q⁻¹ * x), hneg (q * x), hneg x, mul_pow, mul_pow, hinv]
  calc
    (q ^ (-(l : ℤ)) * x ^ l + (-1) ^ l * (q ^ (-(l : ℤ)) * x ^ l) - q ^ l * x ^ l +
          (-1) ^ l * (q ^ l * x ^ l) - 2 * ((-1) ^ l * x ^ l)) / (2 * (1 - q) * x)
        = (2 * (1 - q))⁻¹ * (q ^ (-(l : ℤ)) + (-1) ^ l * q ^ (-(l : ℤ)) - q ^ l +
            (-1) ^ l * q ^ l - 2 * (-1) ^ l) * (x ^ l / x) := by rw [div_mul_eq_div_div]; ring
    _ = _ := by rw [hxz]

/-- Classical limit $\lim_{q \to 1} \partial_q(f)(x) = f'(x)$ for $x \neq 0$ whenever `f` has
derivative `f'` at `x` and is differentiable at `-x`. -/
theorem tendsto_rubinQDeriv_of_hasDerivAt {f : ℂ → ℂ} {f' x : ℂ} (hx : x ≠ 0)
    (hf : HasDerivAt f f' x) (hfneg : DifferentiableAt ℂ f (-x)) :
    Tendsto (fun q : ℂ ↦ rubinQDeriv q f x) (𝓝[≠] 1) (𝓝 f') := by
  let g' : ℂ := deriv f (-x)
  have hs_pos : Tendsto (fun z : ℂ ↦ (f z - f x) / (z - x)) (𝓝[≠] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).congr fun _ ↦ by simp [slope_def_field]
  have hs_neg : Tendsto (fun z : ℂ ↦ (f z - f (-x)) / (z - (-x))) (𝓝[≠] (-x)) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.mp hfneg.hasDerivAt).congr fun _ ↦ by simp [slope_def_field]
  have harg : ∀ (c : ℂ) (g : ℂ → ℂ), ContinuousAt g 1 → g 1 = c →
      (∀ q : ℂ, q ≠ 1 → g q ≠ c) → Tendsto g (𝓝[≠] 1) (𝓝[≠] c) := fun c g hc hg1 hne ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hg1 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with q hq; exact hne q hq)
  have hA := hs_pos.comp (harg x (fun q ↦ q⁻¹ * x)
    ((continuousAt_inv₀ one_ne_zero).mul continuousAt_const) (by simp)
    fun q hq h ↦ hq (inv_eq_one.mp (mul_right_cancel₀ hx (by simpa using h))))
  have hB := hs_pos.comp (harg x (fun q ↦ q * x)
    (continuousAt_id.mul continuousAt_const) (by simp)
    fun q hq h ↦ hq (mul_right_cancel₀ hx (by simpa using h)))
  have hC := hs_neg.comp (harg (-x) (fun q ↦ -(q⁻¹ * x))
    ((continuousAt_inv₀ one_ne_zero).mul continuousAt_const).neg (by simp)
    fun q hq h ↦ hq (inv_eq_one.mp (mul_right_cancel₀ hx (by simpa using neg_inj.mp h))))
  have hD := hs_neg.comp (harg (-x) (fun q ↦ -(q * x))
    (continuousAt_id.mul continuousAt_const).neg (by simp)
    fun q hq h ↦ hq (mul_right_cancel₀ hx (by simpa using neg_inj.mp h)))
  have hinv_t : Tendsto (fun q : ℂ ↦ q⁻¹) (𝓝[≠] 1) (𝓝 (1 : ℂ)) := by
    simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun q : ℂ ↦ (1 / 2 : ℂ) *
      (q⁻¹ * ((f (q⁻¹ * x) - f x) / (q⁻¹ * x - x)) + (f (q * x) - f x) / (q * x - x) -
        q⁻¹ * ((f (-(q⁻¹ * x)) - f (-x)) / (-(q⁻¹ * x) - (-x))) +
        (f (-(q * x)) - f (-x)) / (-(q * x) - (-x)))) (𝓝[≠] 1) (𝓝 f') := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul
      ((((hinv_t.mul hA).add hB).sub (hinv_t.mul hC)).add hD)
    rwa [show (1 / 2 : ℂ) * (1 * f' + f' - 1 * g' + g') = f' by ring] at h
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)]
    with q hq1 hq0
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have eA : q⁻¹ * ((f (q⁻¹ * x) - f x) / (q⁻¹ * x - x)) =
      (f (q⁻¹ * x) - f x) / ((1 - q) * x) := by
    rw [show q⁻¹ * x - x = ((1 - q) / q) * x by field_simp [hq0], mul_comm q⁻¹]
    field_simp [hq0, h1q, hx]
  have eB : (f (q * x) - f x) / (q * x - x) = -(f (q * x) - f x) / ((1 - q) * x) := by
    rw [show q * x - x = -((1 - q) * x) by ring, div_neg, neg_div]
  have eC : q⁻¹ * ((f (-(q⁻¹ * x)) - f (-x)) / (-(q⁻¹ * x) - (-x))) =
      -(f (-(q⁻¹ * x)) - f (-x)) / ((1 - q) * x) := by
    rw [show -(q⁻¹ * x) - (-x) = -(((1 - q) / q) * x) by field_simp [hq0]; ring]
    field_simp [hq0, h1q, hx]
  have eD : (f (-(q * x)) - f (-x)) / (-(q * x) - (-x)) =
      (f (-(q * x)) - f (-x)) / ((1 - q) * x) := by
    rw [show -(q * x) - (-x) = (1 - q) * x by ring]
  rw [eA, eB, eC, eD, rubinQDeriv_def]
  have hden : (2 * (1 - q) * x) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h1q) hx
  have hden1 : (1 - q) * x ≠ 0 := mul_ne_zero h1q hx
  field_simp [hden, hden1]; ring

/-- Real-parameter $q \to 1^-$ specialization of the Rubin classical derivative limit. -/
theorem tendsto_rubinQDeriv_of_hasDerivAt_nhdsLT_one {f : ℂ → ℂ} {f' x : ℂ} (hx : x ≠ 0)
    (hf : HasDerivAt f f' x) (hfneg : DifferentiableAt ℂ f (-x)) :
    Tendsto (fun q : ℝ ↦ rubinQDeriv (q : ℂ) f x) (𝓝[<] 1) (𝓝 f') := by
  have hmap : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with q hq; exact Complex.ofReal_ne_one.mpr hq.ne)
  exact (tendsto_rubinQDeriv_of_hasDerivAt hx hf hfneg).comp hmap

/-- Repaired action of Rubin's $q$-differential operator on higher-order $q$-Genocchi polynomials:
for $\lVert q \rVert < 1$ and $x \neq 0$,
$\partial_q G_{n,q}^{(\alpha)}(x) = \frac{1}{2(1-q)} \sum_{l=0}^n \binom{n}{l}_q T_q(l)
x^{l-1} G_{n-l,q}^{(\alpha)}$
with $T_q(l) = q^{-l} + (-1)^l q^{-l} - q^l + (-1)^l q^l - 2(-1)^l$. -/
theorem rubinQDeriv_higherQGenocchiEval {q : ℂ} (hq : ‖q‖ < 1)
    (α n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    rubinQDeriv q (fun t ↦ higherQGenocchiEval q α n t) x =
      (2 * (1 - q))⁻¹ * ∑ l ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n l * rubinCoeff q l * x ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber q α (n - l) := by
  have hpoly : (fun t ↦ higherQGenocchiEval q α n t) = fun t ↦ ∑ l ∈ Finset.range (n + 1),
      (QAnalogue.qBinom q n l * higherQGenocchiNumber q α (n - l)) * t ^ l := by
    ext t; rw [higherQGenocchiEval_eq_sum_of_norm_lt_one hq, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Finset.mem_range_succ_iff.mp hl
    rw [Nat.add_sub_cancel, QAnalogue.qBinom_sub_self q hln, Nat.sub_sub_self hln]; ring
  rw [hpoly, rubinQDeriv_fun_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rubinQDeriv_const_mul, rubinQDeriv_pow q l hx]; ring

private lemma sum_range_split_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), f l =
      (∑ l ∈ Finset.range (n / 2 + 1), f (2 * l)) +
        ∑ l ∈ Finset.range ((n + 1) / 2), f (2 * l + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        Finset.sum_range_succ (fun l ↦ f (2 * l + 1)), add_assoc]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show (k + 1 + 1) = (k + 1) + 1 by omega, Finset.sum_range_succ (fun l ↦ f (2 * l)) k,
        Finset.sum_range_succ (fun l ↦ f (2 * l)) (k + 1),
        Finset.sum_range_succ (fun l ↦ f (2 * l)) k]
      abel

/-- Splitting the repaired Rubin coefficient sum into even and odd indices. -/
theorem sum_qBinom_rubinCoeff_eq_even_odd (q : ℂ) (α n : ℕ) (x : ℂ) :
    ∑ l ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n l * rubinCoeff q l * x ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber q α (n - l) =
      (∑ l ∈ Finset.range (n / 2 + 1),
          QAnalogue.qBinom q n (2 * l) * (2 * (q ^ (-(2 * l : ℤ)) - 1)) *
            x ^ ((2 * l : ℤ) - 1) * higherQGenocchiNumber q α (n - 2 * l)) +
        ∑ l ∈ Finset.range ((n + 1) / 2),
          QAnalogue.qBinom q n (2 * l + 1) * (2 * (1 - q ^ (2 * l + 1))) *
            x ^ (2 * l) * higherQGenocchiNumber q α (n - 1 - 2 * l) := by
  rw [sum_range_split_even_odd]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rubinCoeff_even, show ((2 * l : ℕ) : ℤ) = (2 * l : ℤ) by push_cast; rfl]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rubinCoeff_odd, show ((2 * l + 1 : ℕ) : ℤ) - 1 = ((2 * l : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show n - (2 * l + 1) = n - 1 - 2 * l by omega]

/-- Exact even/odd splitting of the `rubinCoeffPaper` sum, retaining the $x^{l-1}$ powers and
the minus sign on the odd terms. -/
theorem sum_qBinom_rubinCoeffPaper_eq_even_odd (q : ℂ) (α n : ℕ) (x : ℂ) :
    ∑ l ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n l * rubinCoeffPaper q l * x ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber q α (n - l) =
      (∑ l ∈ Finset.range (n / 2 + 1),
          QAnalogue.qBinom q n (2 * l) * (2 * q ^ (-(2 * l : ℤ)) + 2) *
            x ^ ((2 * l : ℤ) - 1) * higherQGenocchiNumber q α (n - 2 * l)) -
        ∑ l ∈ Finset.range ((n + 1) / 2),
          QAnalogue.qBinom q n (2 * l + 1) * (2 * q ^ (2 * l + 1) + 2) *
            x ^ (2 * l) * higherQGenocchiNumber q α (n - 1 - 2 * l) := by
  rw [sum_range_split_even_odd, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rubinCoeffPaper_even, show ((2 * l : ℕ) : ℤ) = (2 * l : ℤ) by push_cast; rfl]; ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rubinCoeffPaper_odd,
      show ((2 * l + 1 : ℕ) : ℤ) - 1 = ((2 * l : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show n - (2 * l + 1) = n - 1 - 2 * l by omega]; ring

/-- Repaired even/odd decomposition of $\partial_q G_{n,q}^{(\alpha)}(x)$ for $\lVert q \rVert < 1$
and $x \neq 0$. -/
theorem rubinQDeriv_higherQGenocchiEval_even_odd {q : ℂ} (hq : ‖q‖ < 1)
    (α n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    rubinQDeriv q (fun t ↦ higherQGenocchiEval q α n t) x =
      (1 - q)⁻¹ * (∑ l ∈ Finset.range (n / 2 + 1),
          QAnalogue.qBinom q n (2 * l) * (q ^ (-(2 * l : ℤ)) - 1) *
            x ^ ((2 * l : ℤ) - 1) * higherQGenocchiNumber q α (n - 2 * l)) +
        (1 - q)⁻¹ * (∑ l ∈ Finset.range ((n + 1) / 2),
          QAnalogue.qBinom q n (2 * l + 1) * (1 - q ^ (2 * l + 1)) *
            x ^ (2 * l) * higherQGenocchiNumber q α (n - 1 - 2 * l)) := by
  rw [rubinQDeriv_higherQGenocchiEval hq α n hx, sum_qBinom_rubinCoeff_eq_even_odd,
    mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [mul_inv]; ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [mul_inv]; ring

private lemma qInt_two_one_half : QAnalogue.qInt (1 / 2 : ℂ) 2 = 3 / 2 := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; norm_num

private lemma higherQGenocchiNumber_one_half_one :
    higherQGenocchiNumber (1 / 2 : ℂ) 1 1 = 3 / 4 := by
  rw [higherQGenocchiNumber_one_one _ two_ne_zero, qInt_two_one_half]; norm_num

private lemma higherQGenocchiNumber_one_half_two :
    higherQGenocchiNumber (1 / 2 : ℂ) 1 2 = -9 / 16 := by
  rw [higherQGenocchiNumber_one_two _ two_ne_zero, qInt_two_one_half]; norm_num

private lemma qBinom_two_one_one_half : QAnalogue.qBinom (1 / 2 : ℂ) 2 1 = 3 / 2 := by
  rw [QAnalogue.qBinom_one_right, qInt_two_one_half]

/-- Counterexample refuting the un-repaired `+ 2 * (-1)^l` sign in `rubinCoeffPaper` at
$q = 1/2$, $\alpha = 1$, $n = 2$, $x = 1$. -/
theorem erratum_thm25_rubin_sign_counterexample :
    let q : ℂ := 1 / 2
    rubinQDeriv q (fun t ↦ higherQGenocchiEval q 1 2 t) 1 ≠
      (2 * (1 - q))⁻¹ * ∑ l ∈ Finset.range 3,
        QAnalogue.qBinom q 2 l * rubinCoeffPaper q l * (1 : ℂ) ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber q 1 (2 - l) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  rw [rubinQDeriv_higherQGenocchiEval hq 1 2 one_ne_zero]
  simp only [q, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qBinom_two_one_one_half,
    rubinCoeff_def, rubinCoeffPaper_def, one_zpow]
  rw [higherQGenocchiNumber_one_half_one, higherQGenocchiNumber_one_half_two]
  norm_num

/-- Counterexample refuting the un-repaired even/odd splitting (omitting $x$ powers and reversing
signs) at $q = 1/2$, $\alpha = 1$, $n = 1$, $x = 2$. -/
theorem erratum_thm26_even_odd_counterexample :
    let q : ℂ := 1 / 2
    rubinQDeriv q (fun t ↦ higherQGenocchiEval q 1 1 t) 2 ≠
      (1 - q)⁻¹ * (∑ l ∈ Finset.range (1 / 2 + 1),
          QAnalogue.qBinom q 1 (2 * l) * (q ^ (-(2 * l : ℤ)) + 1) *
            higherQGenocchiNumber q 1 (1 - 2 * l)) +
        (1 - q)⁻¹ * (∑ l ∈ Finset.range ((1 + 1) / 2),
          QAnalogue.qBinom q 1 (2 * l + 1) * (q ^ (2 * l + 1) + 1) *
            higherQGenocchiNumber q 1 (1 - 1 - 2 * l)) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  rw [rubinQDeriv_higherQGenocchiEval_even_odd hq 1 1 (by norm_num)]
  simp only [q, show 1 / 2 + 1 = 1 by decide, show (1 + 1) / 2 = 1 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, QAnalogue.qBinom_self]
  rw [QAnalogue.qBinom_zero_right, higherQGenocchiNumber_one_half_one,
    higherQGenocchiNumber_succ_zero]
  norm_num

/-- Counterexample refuting the un-repaired even/odd coefficient identity at $q = 1/2$,
$\alpha = 1$, $n = 2$, $x = 2$. -/
theorem erratum_cor27_identity_counterexample :
    let q : ℂ := 1 / 2
    ∑ l ∈ Finset.range 3,
        QAnalogue.qBinom q 2 l * rubinCoeffPaper q l * (2 : ℂ) ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber q 1 (2 - l) ≠
      (∑ l ∈ Finset.range (2 / 2 + 1),
          QAnalogue.qBinom q 2 (2 * l) * (2 * q ^ (-(2 * l : ℤ)) + 2) *
            higherQGenocchiNumber q 1 (2 - 2 * l)) +
        ∑ l ∈ Finset.range ((2 + 1) / 2),
          QAnalogue.qBinom q 2 (2 * l + 1) * (2 * q ^ (2 * l + 1) + 2) *
            higherQGenocchiNumber q 1 (2 - 1 - 2 * l) := by
  intro q
  simp only [q, show 2 / 2 + 1 = 2 by decide, show (2 + 1) / 2 = 1 by decide,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    QAnalogue.qBinom_self, rubinCoeffPaper_def]
  rw [QAnalogue.qBinom_zero_right, qBinom_two_one_one_half,
    higherQGenocchiNumber_one_half_one, higherQGenocchiNumber_one_half_two]
  norm_num

private lemma tendsto_rubinCoeff_div_two_one_sub_nhdsLT_one (l : ℕ) :
    Tendsto (fun q : ℝ ↦ (2 * (1 - (q : ℂ)))⁻¹ * rubinCoeff (q : ℂ) l)
      (𝓝[<] 1) (𝓝 (l : ℂ)) := by
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ (z ^ (2 * k))⁻¹) 1 :=
      (continuousAt_id.pow (2 * k)).inv₀ (by simp)
    have hpow : Tendsto (fun q : ℝ ↦ ((q : ℂ) ^ (2 * k))⁻¹) (𝓝[<] 1)
        (𝓝 (((1 : ℂ) ^ (2 * k))⁻¹)) :=
      hc.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
    have hlim :
        Tendsto (fun q : ℝ ↦ ((q : ℂ) ^ (2 * k))⁻¹ * QAnalogue.qInt (q : ℂ) (2 * k))
          (𝓝[<] 1) (𝓝 ((2 * k : ℕ) : ℂ)) := by
      simpa using hpow.mul (QCalculus.tendsto_qInt_nhdsLT_one (2 * k))
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.1.ne'
    have hq1 : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq.2.ne
    have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    rw [rubinCoeff_even, QCalculus.qInt_eq_one_sub_pow_div hq1,
      show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    field_simp [hq0, h1q]
  · refine (QCalculus.tendsto_qInt_nhdsLT_one (2 * k + 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hq1 : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq.2.ne
    have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    rw [rubinCoeff_odd, QCalculus.qInt_eq_one_sub_pow_div hq1]
    field_simp [h1q]

/-- Classical $q \to 1^-$ limit of Rubin's $q$-derivative on $G_{n,q}^{(\alpha)}(x)$:
for any $x \neq 0$ and $\alpha, n \in \mathbb{N}$,
$\lim_{q \to 1^-} \partial_q G_{n,q}^{(\alpha)}(x) = n G_{n-1, 1}^{(\alpha)}(x)$. -/
theorem tendsto_rubinQDeriv_higherQGenocchiEval_nhdsLT_one (α n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    Tendsto (fun q : ℝ ↦ rubinQDeriv (q : ℂ) (fun t ↦ higherQGenocchiEval (q : ℂ) α n t) x)
      (𝓝[<] 1) (𝓝 ((n : ℂ) * higherQGenocchiEval (1 : ℂ) α (n - 1) x)) := by
  have hterm :
      Tendsto
        (fun q : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
          QAnalogue.qBinom (q : ℂ) n l *
            ((2 * (1 - (q : ℂ)))⁻¹ * rubinCoeff (q : ℂ) l) *
            x ^ ((l : ℤ) - 1) * higherQGenocchiNumber (q : ℂ) α (n - l))
        (𝓝[<] 1)
        (𝓝 (∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * (l : ℂ) * x ^ ((l : ℤ) - 1) *
            higherQGenocchiNumber (1 : ℂ) α (n - l))) := by
    refine tendsto_finsetSum _ fun l _ ↦ ?_
    exact (((QCalculus.tendsto_qBinom_nhdsLT_one n l).mul
      (tendsto_rubinCoeff_div_two_one_sub_nhdsLT_one l)).mul tendsto_const_nhds).mul
      (tendsto_higherQGenocchiNumber_nhdsLT_one α (n - l))
  have htarget :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * (l : ℂ) * x ^ ((l : ℤ) - 1) *
          higherQGenocchiNumber (1 : ℂ) α (n - l) =
        (n : ℂ) * higherQGenocchiEval (1 : ℂ) α (n - 1) x := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hfac : ∀ k ≤ m, QAnalogue.qFactorial (1 : ℂ) k ≠ 0 := fun k _ ↦ by
        rw [QAnalogue.qFactorial_one_left]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [higherQGenocchiEval_eq_sum hfac, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ m := Finset.mem_range_succ_iff.mp hl
      rw [show m + 1 - 1 - l = m - l by omega, QAnalogue.qBinom_one_left,
        show ((m - l + 1 : ℕ) : ℤ) - 1 = ((m - l : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, show m + 1 - (m - l + 1) = l by omega]
      have habs : ((m + 1).choose (m - l + 1) : ℂ) * ((m - l + 1 : ℕ) : ℂ) =
          ((m + 1 : ℕ) : ℂ) * (m.choose (m - l) : ℂ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m (m - l)).symm.trans (by ring)
      rw [habs, Nat.choose_symm hlm]; ring
  rw [htarget] at hterm
  refine hterm.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq.1.le]; exact hq.2
  rw [rubinQDeriv_higherQGenocchiEval hqnorm α n hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; ring

end RubinOperator

end Papers.arxiv_1205_2854

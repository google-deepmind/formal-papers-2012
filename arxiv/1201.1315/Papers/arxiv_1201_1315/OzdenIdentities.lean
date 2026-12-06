module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_1201_1315.OzdenSeries

/-!
# Algebraic Identities, Dirichlet-Twisted Series, and Multinomial Convolutions

This module develops the Section 1 and Section 2 formal algebraic identities for the Ozden
unification over any characteristic-zero field `K`, building on `OzdenSeries.lean` and following
`main.tex` (`arXiv:1201.1315v1`).

## Main declarations

- Section 1 algebraic identities and hypothesis sharpness:
  `multiTwistedOzdenPolyVal_shift_div_choose_eq_sum`,
  `ozdenPolyVal_add_div_choose_eq_sum`,
  `ozdenPolyVal_add_div_choose_ne_sum_bernoulli`,
  `rescale_neg_one_ozdenGenSeries_one_sub_inv`,
  `ozdenPolyVal_one_sub_inv`, `ozdenGenSeries_distribution`,
  `ozdenPolyVal_distribution`,
  `constantCoeff_ozdenDenom_pow_two_euler_eq_zero`,
  `ozdenPolyVal_distribution_counterexample_d_two`.
- Dirichlet-character Ozden generating series, polynomials, and Theorem 8:
  `dirichletOzdenGenSeries`, `dirichletOzdenPolyVal`,
  `dirichletOzdenNumber`, `dirichletOzdenPoly`,
  `mul_dirichletOzdenGenSeries`,
  `dirichletOzdenGenSeries_eq_Icc_of_two_le`,
  `dirichletOzdenGenSeries_Icc_one_ne_range_one`,
  `dirichletOzdenPolyVal_distribution`.
- Section 2 repaired multinomial convolutions and counterexamples to literal superscript formulas:
  `multiTwistedOzdenNumber_eq_sum_piAntidiag`,
  `multiTwistedOzdenPolyVal_eq_sum_piAntidiag`,
  `multiTwistedOzdenNumber_literal_printed_ne`,
  `multiTwistedOzdenPolyVal_literal_printed_ne`.

## Source correspondence

- `main.tex` (`arXiv:1201.1315v1`):
  - Theorem 4 (lines 555–561): `ozdenPolyVal_add_div_choose_eq_sum`,
    `multiTwistedOzdenPolyVal_shift_div_choose_eq_sum`,
    `ozdenPolyVal_add_div_choose_ne_sum_bernoulli`.
  - Theorem 5 (lines 587–593): `ozdenPolyVal_one_sub_inv`.
  - Theorem 6 (lines 628–635): `ozdenPolyVal_distribution`,
    `constantCoeff_ozdenDenom_pow_two_euler_eq_zero`,
    `ozdenPolyVal_distribution_counterexample_d_two`.
  - Definition 2 (`Eq. (1.7)`) and Theorem 8 (lines 680–714, 796–857):
    `dirichletOzdenGenSeries`, `dirichletOzdenPolyVal`,
    `dirichletOzdenNumber`, `dirichletOzdenPoly`,
    `mul_dirichletOzdenGenSeries`,
    `dirichletOzdenGenSeries_eq_Icc_of_two_le`,
    `dirichletOzdenGenSeries_Icc_one_ne_range_one`,
    `dirichletOzdenPolyVal_distribution`.
  - Theorems 9 and 11 (lines 999–1067, 1129–1197):
    `multiTwistedOzdenNumber_eq_sum_piAntidiag`,
    `multiTwistedOzdenPolyVal_eq_sum_piAntidiag`,
    `multiTwistedOzdenNumber_literal_printed_ne`,
    `multiTwistedOzdenPolyVal_literal_printed_ne`.

## Formalization notes

- In Theorem 4 (lines 555–561) and Theorems 9 and 11 (lines 999–1197), dropping the bottom $k$
  (or $k h$) index terms relies on the fermionic non-singular condition $B \ne A$ ($w B \ne A$),
  under which $y_m = 0$ for $m < k$ ($m < k h$); at the Bernoulli locus $B = A = 1, k = 1$,
  $y_0 = B_0 = 1 \ne 0$ contributes an omitted $x^{n+1} / (n + 1)$ term
  (`ozdenPolyVal_add_div_choose_ne_sum_bernoulli`).
- In Theorem 6 (lines 628–635), $d^{n-k}$ is formalized using exact integer exponentiation
  `(d : K) ^ ((n : ℤ) - (k : ℤ))` (rather than truncated natural subtraction), and when $k = 0$
  the non-singularity of the $d$-fold denominator requires $B^d \ne A^d$ (not merely $B \ne A$, as
  illustrated at $k = 0, A = 1, B = -1, d = 2$ by `constantCoeff_ozdenDenom_pow_two_euler_eq_zero`
  and `ozdenPolyVal_distribution_counterexample_d_two`).
- In Definition 2 (Eq. (1.7), lines 690–696), the printed middle sum omits the parameter $b$ on
  $(\beta / a)^j$ and omits $e^{x t}$ while indexing $j = 1, \dots, d$; following Eq. (1.9) and
  the proof of Theorem 8 (lines 822–854), `dirichletOzdenGenSeries` uses
  $(\beta^b / a^b)^j = (B / A)^j$, includes $e^{x t}$, and sums over $j \in \{0, \dots, d - 1\}$
  (agreeing with $j \in \{1, \dots, d\}$ for every $d \ge 2$ via
  `dirichletOzdenGenSeries_eq_Icc_of_two_le`, while differing at $d = 1$ via
  `dirichletOzdenGenSeries_Icc_one_ne_range_one`).
- In Theorems 9 and 11 (lines 1016–1022, 1146–1153), each single-integral factor in the proof has
  order $1$ and index shift $k$, whereas the printed right-hand sides carry superscript $(h)$ and
  shift $k h$ (and loop product variable $j$ with body index $l_i$). The valid order-$1$ / shift-$k$
  identities are proved in `multiTwistedOzdenNumber_eq_sum_piAntidiag` and
  `multiTwistedOzdenPolyVal_eq_sum_piAntidiag`, and concrete counterexamples to the literal printed
  right-hand sides at $(h, n, k, w, A, B) = (2, 1, 1, 1, 1, 2)$ are proved in
  `multiTwistedOzdenNumber_literal_printed_ne` and `multiTwistedOzdenPolyVal_literal_printed_ne`.
-/

public section

open Finset
open PowerSeries (C X coeff constantCoeff exp mk rescale)
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1201_1315

/-! ### Internal combinatorial and power-series helpers -/

private lemma rescale_C_apply {R : Type*} [CommRing R] (a c : R) : rescale a (C c) = C c := by
  ext n; cases n <;> simp

private lemma rescale_C_mul_X_pow {R : Type*} [CommRing R] (a c : R) (k : ℕ) :
    rescale a (C c * X ^ k : R⟦X⟧) = C (c * a ^ k) * X ^ k := by
  rw [map_mul, rescale_C_apply, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, ← mul_assoc,
    ← map_mul]

private lemma geom_sum_sub_pow {R : Type*} [CommRing R] (u v : R) (d : ℕ) :
    (u - v) * ∑ j ∈ range d, u ^ j * v ^ (d - 1 - j) = u ^ d - v ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ m =>
      have ih' : (u - v) * ∑ j ∈ range (m + 1), u ^ j * v ^ (m - j) =
          u ^ (m + 1) - v ^ (m + 1) := ih
      have h1 : ∑ j ∈ range (m + 2), u ^ j * v ^ (m + 1 - j) =
          v * (∑ j ∈ range (m + 1), u ^ j * v ^ (m - j)) + u ^ (m + 1) := by
        rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
        congr 1; refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.mp hj
        rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ]; ring
      change (u - v) * ∑ j ∈ range (m + 2), u ^ j * v ^ (m + 1 - j) = u ^ (m + 2) - v ^ (m + 2)
      rw [h1]; linear_combination v * ih'

private lemma fact_coeff_pow_eq_sum_piAntidiag {R : Type*} [CommRing R] (f : R⟦X⟧) (h n : ℕ) :
    (n.factorial : R) * coeff n (f ^ h) = ∑ l ∈ piAntidiag (univ : Finset (Fin h)) n,
      (Nat.multinomial univ l : R) * ∏ i : Fin h, ((l i).factorial : R) * coeff (l i) f := by
  rw [show f ^ h = ∏ _i ∈ (univ : Finset (Fin h)), f by simp, PowerSeries.coeff_prod, mul_sum]
  refine sum_bij (fun l _ ↦ (l : Fin h → ℕ))
    (fun l hl ↦ mem_piAntidiag.mpr ⟨(mem_finsuppAntidiag.mp hl).1, fun _ _ ↦ mem_univ _⟩)
    (fun _ _ _ _ h' ↦ DFunLike.coe_injective h')
    (fun l hl ↦ ⟨Finsupp.equivFunOnFinite.symm l,
      mem_finsuppAntidiag.mpr ⟨(mem_piAntidiag.mp hl).1, fun i _ ↦ mem_univ i⟩, rfl⟩)
    (fun l hl ↦ ?_)
  have hs := Nat.multinomial_spec (univ : Finset (Fin h)) (fun i ↦ l i)
  rw [show ∑ i : Fin h, l i = n from (mem_finsuppAntidiag.mp hl).1] at hs
  rw [show (n.factorial : R) = (Nat.multinomial univ (fun i : Fin h ↦ l i) : R) *
      ∏ i : Fin h, ((l i).factorial : R) by rw [← hs, Nat.cast_mul, Nat.cast_prod, mul_comm],
    mul_assoc, ← prod_mul_distrib]

private lemma fact_coeff_pow_mul_eq_sum_piAntidiag {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (m n : ℕ) :
    (n.factorial : R) * coeff n (f ^ m * g) = ∑ l ∈ piAntidiag (univ : Finset (Fin (m + 1))) n,
      (Nat.multinomial univ l : R) *
        (((l (Fin.last m)).factorial : R) * coeff (l (Fin.last m)) g) *
        ∏ j : Fin m, ((l j.castSucc).factorial : R) * coeff (l j.castSucc) f := by
  let factors : Fin (m + 1) → R⟦X⟧ := Fin.snoc (fun _ : Fin m ↦ f) g
  have hprod : ∏ i ∈ (univ : Finset (Fin (m + 1))), factors i = f ^ m * g := by
    rw [Fin.prod_univ_castSucc]; simp [factors]
  rw [← hprod, PowerSeries.coeff_prod, mul_sum]
  refine sum_bij (fun l _ ↦ (l : Fin (m + 1) → ℕ))
    (fun l hl ↦ mem_piAntidiag.mpr ⟨(mem_finsuppAntidiag.mp hl).1, fun _ _ ↦ mem_univ _⟩)
    (fun _ _ _ _ h' ↦ DFunLike.coe_injective h')
    (fun l hl ↦ ⟨Finsupp.equivFunOnFinite.symm l,
      mem_finsuppAntidiag.mpr ⟨(mem_piAntidiag.mp hl).1, fun i _ ↦ mem_univ i⟩, rfl⟩)
    (fun l hl ↦ ?_)
  have hs := Nat.multinomial_spec (univ : Finset (Fin (m + 1))) (fun i ↦ l i)
  rw [show ∑ i : Fin (m + 1), l i = n from (mem_finsuppAntidiag.mp hl).1] at hs
  have hfact : (n.factorial : R) = (Nat.multinomial univ (fun i : Fin (m + 1) ↦ l i) : R) *
      ∏ i : Fin (m + 1), ((l i).factorial : R) := by
    rw [← hs, Nat.cast_mul, Nat.cast_prod, mul_comm]
  rw [hfact, mul_assoc, ← prod_mul_distrib, Fin.prod_univ_castSucc]
  simp only [factors, Fin.snoc_last, Fin.snoc_castSucc]; ring

section LocalFieldHelpers

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_ne_zero_cast (n : ℕ) : (n.factorial : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma choose_ne_zero_cast {n k : ℕ} (hkn : k ≤ n) : (n.choose k : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'

private lemma exp_mul_rescale_neg_one_exp : exp K * rescale (-1 : K) (exp K) = 1 := by
  simpa [PowerSeries.rescale_one] using
    (PowerSeries.exp_mul_exp_eq_exp_add (1 : K) (-1 : K)).trans
      (by simp [PowerSeries.rescale_zero])

private lemma map_rescale_exp {L : Type*} [Field L] [CharZero L] (f : K →+* L) (a : K) :
    PowerSeries.map f (rescale a (exp K)) = rescale (f a) (exp L) := by
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow, RingHom.map_rat_algebraMap]

end LocalFieldHelpers

section Section1Identities

variable {K : Type*} [Field K] [CharZero K]

/-! ### Section 1 algebraic identities (Theorems 4, 5, 6, Definition 2, Theorem 8) -/

/-- Shifted binomial convolution for multiple twisted Ozden polynomials in the non-singular
regime $w B \ne A$ (generalizing the $h = 1, w = 1$ binomial identity to arbitrary $h, w$). -/
theorem multiTwistedOzdenPolyVal_shift_div_choose_eq_sum (n h : ℕ) {w : K} (x : K) (k : ℕ)
    {A B : K} (hne : w * B ≠ A) :
    multiTwistedOzdenPolyVal (n + k * h) h w x k A B / ((n + k * h).choose (k * h) : K) =
      ∑ m ∈ range (n + 1),
        ((n.choose m : K) / ((m + k * h).choose (k * h) : K)) *
          multiTwistedOzdenNumber (m + k * h) h w k A B * x ^ (n - m) := by
  have hpow : ozdenFactorSeries w k A B ^ h = X ^ (k * h) * ozdenReducedSeries w k A B ^ h := by
    rw [ozdenFactorSeries_of_ne k hne, mul_pow, ← pow_mul]
  have hval : ∀ r y, multiTwistedOzdenPolyVal (r + k * h) h w y k A B /
      ((r + k * h).choose (k * h) : K) =
      ((k * h).factorial : K) *
        ((r.factorial : K) * coeff r (ozdenReducedSeries w k A B ^ h * rescale y (exp K))) := by
    intro r y
    have hc : coeff (r + k * h) (multiTwistedOzdenGenSeries h w y k A B) =
        coeff r (ozdenReducedSeries w k A B ^ h * rescale y (exp K)) := by
      rw [multiTwistedOzdenGenSeries_def, hpow, mul_assoc, PowerSeries.coeff_X_pow_mul',
        ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
    have hfact := fact_div_fact_mul_choose (K := K) r (k * h)
    have hch := choose_ne_zero_cast (K := K) (Nat.le_add_left (k * h) r)
    rw [div_eq_iff (mul_ne_zero (factorial_ne_zero_cast (k * h)) hch)] at hfact
    rw [multiTwistedOzdenPolyVal_def, hc, div_eq_iff hch, hfact]; ring
  rw [hval n x, fact_coeff_mul_rescale_exp, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hm0 := hval m 0
  rw [PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one,
    mul_one, multiTwistedOzdenPolyVal_zero_x] at hm0
  rw [show ((k * h).factorial : K) *
        ((n.choose m : K) * ((m.factorial : K) * coeff m (ozdenReducedSeries w k A B ^ h)) *
          x ^ (n - m)) =
      (n.choose m : K) *
        (((k * h).factorial : K) *
          ((m.factorial : K) * coeff m (ozdenReducedSeries w k A B ^ h))) * x ^ (n - m) by ring,
    ← hm0]; ring

/-- Shifted binomial expansion for single Ozden polynomials (Theorem 4, `main.tex:555–583`) under
the non-singular condition $B \ne A$:
$\frac{y_{n+k}(x : k, A, B)}{\binom{n+k}{k}} =
  \sum_{m=0}^n \frac{\binom{n}{m}}{\binom{m+k}{k}} y_{m+k}(k, A, B) x^{n-m}$. -/
theorem ozdenPolyVal_add_div_choose_eq_sum (n : ℕ) (x : K) (k : ℕ) {A B : K} (hne : B ≠ A) :
    ozdenPolyVal (n + k) x k A B / ((n + k).choose k : K) =
      ∑ m ∈ range (n + 1),
        ((n.choose m : K) / ((m + k).choose k : K)) * ozdenNumber (m + k) k A B * x ^ (n - m) := by
  simpa only [ozdenPolyVal_eq_multiTwisted, ozdenNumber_eq_multiTwisted, mul_one] using
    multiTwistedOzdenPolyVal_shift_div_choose_eq_sum n 1 x k (show (1 : K) * B ≠ A by simpa)

/-- Sharpness of $B \ne A$ in `ozdenPolyVal_add_div_choose_eq_sum`: at the Bernoulli locus
$B = A = 1, k = 1$ with $n = 0$ and $x = 1$, $y_0(1, 1, 1) = B_0 = 1 \ne 0$ so the shifted sum
differs from $y_1(1 : 1, 1, 1) / \binom{1}{1}$ by $1$. -/
theorem ozdenPolyVal_add_div_choose_ne_sum_bernoulli :
    ozdenPolyVal (0 + 1) (1 : K) 1 1 1 / ((0 + 1).choose 1 : K) ≠
      ∑ m ∈ range (0 + 1),
        ((Nat.choose 0 m : K) / ((m + 1).choose 1 : K)) * ozdenNumber (m + 1) 1 1 1 *
          (1 : K) ^ (0 - m) := by
  rw [sum_range_one, ozdenPolyVal_bernoulli, ozdenNumber_bernoulli]
  simp only [zero_add, Nat.choose_self, Nat.cast_one, div_one, mul_one, Nat.sub_self, pow_zero,
    Polynomial.bernoulli_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    _root_.bernoulli_one]
  have hmap : algebraMap ℚ K (2⁻¹ : ℚ) = (2 : K)⁻¹ := by simp
  have hmapneg : algebraMap ℚ K (-1 / 2 : ℚ) = -(2 : K)⁻¹ := by
    rw [neg_div, map_neg, map_div₀, map_one, map_ofNat, one_div]
  rw [hmap, hmapneg]; intro h
  field_simp [two_ne_zero (α := K)] at h; norm_num at h

/-- Reflection / symmetric property for single Ozden generating series ($A, B \ne 0$,
$B \ne A \lor 1 \le k$). -/
theorem rescale_neg_one_ozdenGenSeries_one_sub_inv (x : K) {k : ℕ} {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hk : B ≠ A ∨ 1 ≤ k) :
    rescale (-1 : K) (ozdenGenSeries (1 - x) k A⁻¹ B⁻¹) =
      C ((-1 : K) ^ (k + 1) * B * A) * ozdenGenSeries x k A B := by
  have hinv_cond : (1 : K) * B⁻¹ ≠ A⁻¹ ∨ (1 ≤ k ∧ A⁻¹ ≠ 0) :=
    hk.imp (fun hne heq ↦ hne (inv_injective (by simpa using heq))) fun hk1 ↦ ⟨hk1, inv_ne_zero hA⟩
  have hcond : (1 : K) * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0) :=
    hk.imp (fun hne ↦ by simpa using hne) fun hk1 ↦ ⟨hk1, hA⟩
  have hF : rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹) =
      C ((-1 : K) ^ (k + 1) * B * A) * ozdenFactorSeries 1 k A B * exp K := by
    have hm := congr_arg (rescale (-1 : K)) (mul_ozdenFactorSeries hinv_cond)
    rw [map_mul, map_sub, map_mul, rescale_C_apply, rescale_C_apply, rescale_C_mul_X_pow] at hm
    have hdenom : C (-B * A) * exp K * (C (1 * B⁻¹) * rescale (-1 : K) (exp K) - C A⁻¹) =
        C (1 * B) * exp K - C A := by
      have ht1 : C (-B * A) * exp K * (C (1 * B⁻¹) * rescale (-1 : K) (exp K)) = -C A := by
        calc C (-B * A) * exp K * (C (1 * B⁻¹) * rescale (-1 : K) (exp K))
            = (C (-B * A) * C (1 * B⁻¹)) * (exp K * rescale (-1 : K) (exp K)) := by ring
          _ = C (-B * A * (1 * B⁻¹)) * 1 := by rw [← map_mul, exp_mul_rescale_neg_one_exp]
          _ = -C A := by rw [mul_one, show -B * A * (1 * B⁻¹) = -A by field_simp [hB], map_neg]
      have ht2 : C (-B * A) * exp K * C A⁻¹ = -C (1 * B) * exp K := by
        calc C (-B * A) * exp K * C A⁻¹
            = (C (-B * A) * C A⁻¹) * exp K := by ring
          _ = -C (1 * B) * exp K := by
              rw [← map_mul, show -B * A * A⁻¹ = -(1 * B) by field_simp [hA], map_neg]
      rw [mul_sub, ht1, ht2]; ring
    have hsign_ne : (-1 : K) ^ (k + 1) * B * A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hB) hA
    have hlhs : (C (1 * B) * exp K - C A) *
        (rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹) * rescale (-1 : K) (exp K) *
          C (((-1 : K) ^ (k + 1) * B * A)⁻¹)) =
        C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by
      have hsc : ((-1 : K) ^ (k + 1) * B * A)⁻¹ * (-B * A) *
          (2 * (2 : K)⁻¹ ^ k * (-1 : K) ^ k) = 2 * (2 : K)⁻¹ ^ k := by
        have hpm : (-B * A) * (2 * (2 : K)⁻¹ ^ k * (-1 : K) ^ k) =
            ((-1 : K) ^ (k + 1) * B * A) * (2 * (2 : K)⁻¹ ^ k) := by
          have hp : (-1 : K) ^ (k + 1) = -((-1 : K) ^ k) := by rw [pow_succ]; ring
          rw [hp]; ring
        rw [mul_assoc, hpm, inv_mul_cancel_left₀ hsign_ne]
      calc (C (1 * B) * exp K - C A) *
              (rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹) * rescale (-1 : K) (exp K) *
                C (((-1 : K) ^ (k + 1) * B * A)⁻¹))
          = C (((-1 : K) ^ (k + 1) * B * A)⁻¹) * (exp K * rescale (-1 : K) (exp K)) * C (-B * A) *
              ((C (1 * B⁻¹) * rescale (-1 : K) (exp K) - C A⁻¹) *
                rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹)) := by rw [← hdenom]; ring
        _ = (C (((-1 : K) ^ (k + 1) * B * A)⁻¹) * C (-B * A) *
              C (2 * (2 : K)⁻¹ ^ k * (-1 : K) ^ k)) * X ^ k := by
              rw [exp_mul_rescale_neg_one_exp, hm]; ring
        _ = C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by rw [← map_mul, ← map_mul, hsc]
    have heqF := eq_ozdenFactorSeries_of_mul_eq hcond hlhs
    calc rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹)
        = rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹) *
            (exp K * rescale (-1 : K) (exp K)) *
            (C (((-1 : K) ^ (k + 1) * B * A)⁻¹) * C ((-1 : K) ^ (k + 1) * B * A)) := by
            rw [exp_mul_rescale_neg_one_exp, ← map_mul, inv_mul_cancel₀ hsign_ne, map_one,
              mul_one, mul_one]
      _ = C ((-1 : K) ^ (k + 1) * B * A) *
            (rescale (-1 : K) (ozdenFactorSeries 1 k A⁻¹ B⁻¹) * rescale (-1 : K) (exp K) *
              C (((-1 : K) ^ (k + 1) * B * A)⁻¹)) * exp K := by ring
      _ = C ((-1 : K) ^ (k + 1) * B * A) * ozdenFactorSeries 1 k A B * exp K := by rw [heqF]
  rw [ozdenGenSeries_def, ozdenGenSeries_def, map_mul, hF, PowerSeries.rescale_rescale,
    show (1 - x) * (-1 : K) = x - 1 by ring]
  have hexp : exp K * rescale (x - 1) (exp K) = rescale x (exp K) := by
    simpa [PowerSeries.rescale_one] using
      (PowerSeries.exp_mul_exp_eq_exp_add (1 : K) (x - 1)).trans (by ring_nf)
  rw [mul_assoc (_ * _), hexp, mul_assoc]

/-- Symmetric reflection identity for single Ozden polynomials (Theorem 5, `main.tex:587–617`;
$A, B \ne 0$, $B \ne A \lor 1 \le k$):
$y_n(1 - x : k, A^{-1}, B^{-1}) = (-1)^{k + n + 1} B A \, y_n(x : k, A, B)$. -/
theorem ozdenPolyVal_one_sub_inv (n : ℕ) (x : K) {k : ℕ} {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hk : B ≠ A ∨ 1 ≤ k) :
    ozdenPolyVal n (1 - x) k A⁻¹ B⁻¹ =
      (-1 : K) ^ (k + n + 1) * B * A * ozdenPolyVal n x k A B := by
  have hc := congr_arg (fun f : K⟦X⟧ ↦ (n.factorial : K) * coeff n f)
    (rescale_neg_one_ozdenGenSeries_one_sub_inv x hA hB hk)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul] at hc
  have h1 : (-1 : K) ^ n * ozdenPolyVal n (1 - x) k A⁻¹ B⁻¹ =
      (-1 : K) ^ (k + 1) * B * A * ozdenPolyVal n x k A B := by
    rw [ozdenPolyVal_def, ozdenPolyVal_def]; linear_combination hc
  calc ozdenPolyVal n (1 - x) k A⁻¹ B⁻¹
      = (-1 : K) ^ n * ((-1 : K) ^ n * ozdenPolyVal n (1 - x) k A⁻¹ B⁻¹) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    _ = (-1 : K) ^ n * ((-1 : K) ^ (k + 1) * B * A * ozdenPolyVal n x k A B) := by rw [h1]
    _ = (-1 : K) ^ (k + n + 1) * B * A * ozdenPolyVal n x k A B := by
          rw [show k + n + 1 = n + (k + 1) by omega, pow_add]; ring

/-- Generating-series distribution / multiplication formula for `ozdenGenSeries`
($1 \le d$, $A \ne 0$, $B^d \ne A^d \lor 1 \le k$). -/
theorem ozdenGenSeries_distribution {d : ℕ} (hd : 1 ≤ d) (x : K) {k : ℕ} {A B : K}
    (hA : A ≠ 0) (hk : B ^ d ≠ A ^ d ∨ 1 ≤ k) :
    ozdenGenSeries x k A B =
      C (A ^ (d - 1) * (d : K)⁻¹ ^ k) *
        ∑ j ∈ range d,
          C ((B / A) ^ j) *
            rescale (d : K)
              (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d)) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcond_d : (1 : K) * B ^ d ≠ A ^ d ∨ (1 ≤ k ∧ A ^ d ≠ 0) :=
    hk.imp (fun hne ↦ by simpa using hne) fun hk1 ↦ ⟨hk1, pow_ne_zero d hA⟩
  have hcond_1 : (1 : K) * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0) :=
    hk.imp (fun hne heq ↦ hne (by rw [show B = A by simpa using heq])) fun hk1 ↦ ⟨hk1, hA⟩
  have hF_d : (C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d)) *
      rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) =
      C (2 * (2 : K)⁻¹ ^ k * (d : K) ^ k) * X ^ k := by
    have hm := congr_arg (rescale (d : K)) (mul_ozdenFactorSeries hcond_d)
    rwa [map_mul, map_sub, map_mul, one_mul, rescale_C_apply, rescale_C_apply,
      rescale_C_mul_X_pow] at hm
  have hgeom : (C B * exp K - C A) *
      ∑ j ∈ range d, C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K) =
      C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d) := by
    have hg := geom_sum_sub_pow (C B * exp K) (C A) d
    have hsum_eq : ∑ j ∈ range d, (C B * exp K) ^ j * C A ^ (d - 1 - j) =
        ∑ j ∈ range d, C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d - 1 := by have := mem_range.mp hj; omega
      have hscalar : B ^ j * A ^ (d - 1 - j) = A ^ (d - 1) * (B / A) ^ j := by
        have hA_pow : A ^ (d - 1) = A ^ j * A ^ (d - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjd]
        rw [div_pow, hA_pow]; field_simp [pow_ne_zero j hA]
      rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp,
        mul_right_comm, ← map_mul, hscalar]
    rw [← hsum_eq, hg, mul_pow, ← map_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp]
  have hfactor : ozdenFactorSeries 1 k A B =
      C (A ^ (d - 1) * (d : K)⁻¹ ^ k) *
        ∑ j ∈ range d,
          C ((B / A) ^ j) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
            rescale (j : K) (exp K) := by
    symm; refine eq_ozdenFactorSeries_of_mul_eq hcond_1 ?_
    rw [one_mul, show C (A ^ (d - 1) * (d : K)⁻¹ ^ k) *
          ∑ j ∈ range d,
            C ((B / A) ^ j) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
              rescale (j : K) (exp K) =
        C ((d : K)⁻¹ ^ k) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
          ∑ j ∈ range d, C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K) by
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
      have hC : C (A ^ (d - 1) * (d : K)⁻¹ ^ k) * C ((B / A) ^ j) =
          C ((d : K)⁻¹ ^ k) * C (A ^ (d - 1) * (B / A) ^ j) := by
        rw [← map_mul, ← map_mul]; congr 1; ring
      calc C (A ^ (d - 1) * (d : K)⁻¹ ^ k) *
              (C ((B / A) ^ j) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
                rescale (j : K) (exp K))
          = (C (A ^ (d - 1) * (d : K)⁻¹ ^ k) * C ((B / A) ^ j)) *
              rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
              rescale (j : K) (exp K) := by ring
        _ = C ((d : K)⁻¹ ^ k) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
              (C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K)) := by rw [hC]; ring]
    calc (C B * exp K - C A) *
            (C ((d : K)⁻¹ ^ k) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
              ∑ j ∈ range d, C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K))
        = C ((d : K)⁻¹ ^ k) *
            (((C B * exp K - C A) *
                ∑ j ∈ range d, C (A ^ (d - 1) * (B / A) ^ j) * rescale (j : K) (exp K)) *
              rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d))) := by ring
      _ = C ((d : K)⁻¹ ^ k) * (C (2 * (2 : K)⁻¹ ^ k * (d : K) ^ k) * X ^ k) := by rw [hgeom, hF_d]
      _ = C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by
            rw [← mul_assoc, ← map_mul]; congr 2; rw [inv_pow]; field_simp [pow_ne_zero k hd_ne]
  rw [ozdenGenSeries_def, hfactor, mul_assoc, sum_mul]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  rw [ozdenGenSeries_def, map_mul, PowerSeries.rescale_rescale,
    div_mul_cancel₀ _ hd_ne, ← PowerSeries.exp_mul_exp_eq_exp_add x (j : K)]; ring

/-- Distribution / multiplication formula for single Ozden polynomials (Theorem 6,
`main.tex:628–673`; $1 \le d$, $A \ne 0$, $B^d \ne A^d \lor 1 \le k$):
$y_n(x : k, A, B) = A^{d - 1} d^{n - k} \sum_{j=0}^{d-1} (B / A)^j y_n((x + j) / d : k, A^d, B^d)$,
with exact integer exponent $(d : K)^{(n : \mathbb{Z}) - (k : \mathbb{Z})}$. -/
theorem ozdenPolyVal_distribution {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x : K) {k : ℕ} {A B : K}
    (hA : A ≠ 0) (hk : B ^ d ≠ A ^ d ∨ 1 ≤ k) :
    ozdenPolyVal n x k A B =
      A ^ (d - 1) * (d : K) ^ ((n : ℤ) - (k : ℤ)) *
        ∑ j ∈ range d,
          (B / A) ^ j * ozdenPolyVal n ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := congr_arg (fun f : K⟦X⟧ ↦ (n.factorial : K) * coeff n f)
    (ozdenGenSeries_distribution hd x hA hk)
  rw [← ozdenPolyVal_def, PowerSeries.coeff_C_mul, map_sum, mul_left_comm, mul_sum, mul_sum] at hc
  rw [hc, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, zpow_sub₀ hd_ne, zpow_natCast,
    zpow_natCast, ozdenPolyVal_def, div_eq_mul_inv, inv_pow]; ring

/-- Sharpness of $B^d \ne A^d$ when $k = 0$: at the Euler specialization
$k = 0, A = 1, B = -1, d = 2$, $B \ne A$ holds while $B^2 = A^2 = 1$, causing the $d$-fold
denominator $B^2 \exp(2 X) - A^2$ to have zero constant coefficient. -/
theorem constantCoeff_ozdenDenom_pow_two_euler_eq_zero :
    (-1 : K) ≠ 1 ∧
      constantCoeff (C ((-1 : K) ^ 2) * rescale (2 : K) (exp K) - C ((1 : K) ^ 2)) = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]; norm_num

/-- Explicit failure of the $d = 2, k = 0, A = 1, B = -1$ distribution identity: the left-hand
side evaluates to $-E_0(0) = -1 \ne 0$, the right-hand denominator $(-1)^2 \exp(X) - 1^2$ admits no
formal Maclaurin solution to $((-1)^2 \exp(X) - 1^2) \cdot S = 2 \exp(y X)$, and the totalized
right-hand side vanishes. -/
theorem ozdenPolyVal_distribution_counterexample_d_two :
    (∀ y : K, ¬ ∃ S : K⟦X⟧,
      (C ((-1 : K) ^ 2) * exp K - C ((1 : K) ^ 2)) * S = C 2 * rescale y (exp K)) ∧
    ozdenPolyVal 0 (0 : K) 0 1 (-1) ≠
      (1 : K) ^ (2 - 1) * (2 : K) ^ ((0 : ℤ) - (0 : ℤ)) *
        ∑ j ∈ range 2,
          ((-1 : K) / 1) ^ j *
            ozdenPolyVal 0 (((0 : K) + (j : K)) / (2 : K)) 0 ((1 : K) ^ 2) ((-1 : K) ^ 2) := by
  refine ⟨fun y ⟨S, hS⟩ ↦ ?_, ?_⟩
  · have hc := congr_arg constantCoeff hS
    have hcc_exp : constantCoeff (rescale y (exp K)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
    simp only [map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      hcc_exp, one_pow, neg_one_sq, mul_one, sub_self, zero_mul] at hc
    exact two_ne_zero hc.symm
  · have hlhs : ozdenPolyVal 0 (0 : K) 0 1 (-1) = -1 := by
      rw [ozdenPolyVal_euler, Polynomial.euler_zero, map_one]
    have hrhs : ∀ y : K, ozdenPolyVal 0 y 0 ((1 : K) ^ 2) ((-1 : K) ^ 2) = 0 := fun y ↦ by
      rw [ozdenPolyVal_def, ozdenGenSeries_def,
        ozdenFactorSeries_zero_of_eq (by norm_num : (1 : K) * (-1 : K) ^ 2 = (1 : K) ^ 2), zero_mul,
        map_zero, mul_zero]
    simp only [hlhs, hrhs, mul_zero, sum_const_zero]; norm_num

/-! ### Dirichlet-character Ozden generating series, polynomials, and Theorem 8 -/

/-- Formal exponential generating series
$\mathcal{F}_{\chi,\beta}(x; X; k, a, b) \in K\llbracket X \rrbracket$ of the Dirichlet-character
generalized Ozden polynomials of modulus $d$
(Definition 2, Eq. (1.7) / equation 17, `main.tex:680–714`), defined as
$d^{-k} \sum_{j=0}^{d-1} \chi(j) (B / A)^j F(0; d X; k, A^d, B^d) \exp((x + j) X)$. -/
@[expose]
noncomputable def dirichletOzdenGenSeries {d : ℕ} (χ : DirichletCharacter K d) (x : K) (k : ℕ)
    (A B : K) : K⟦X⟧ :=
  C ((d : K)⁻¹ ^ k) *
    ∑ j ∈ range d,
      C (χ j * (B / A) ^ j) *
        rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
        rescale (x + (j : K)) (exp K)

/-- Definitional formula for `dirichletOzdenGenSeries`. -/
theorem dirichletOzdenGenSeries_def {d : ℕ} (χ : DirichletCharacter K d) (x : K) (k : ℕ)
    (A B : K) :
    dirichletOzdenGenSeries χ x k A B =
      C ((d : K)⁻¹ ^ k) *
        ∑ j ∈ range d,
          C (χ j * (B / A) ^ j) *
            rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
            rescale (x + (j : K)) (exp K) := rfl

/-- Cleared-denominator identity for `dirichletOzdenGenSeries` ($1 \le d$, $A \ne 0$,
$B^d \ne A^d \lor 1 \le k$):
$(B^d \exp(d X) - A^d) \mathcal{F}_{\chi,\beta}(x; X; k, A, B) =
  2 (X / 2)^k \sum_{j=0}^{d-1} \chi(j) (B / A)^j \exp((x + j) X)$. -/
theorem mul_dirichletOzdenGenSeries {d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter K d) (x : K)
    {k : ℕ} {A B : K} (hA : A ≠ 0) (hk : B ^ d ≠ A ^ d ∨ 1 ≤ k) :
    (C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d)) * dirichletOzdenGenSeries χ x k A B =
      C (2 * (2 : K)⁻¹ ^ k) * X ^ k *
        ∑ j ∈ range d, C (χ j * (B / A) ^ j) * rescale (x + (j : K)) (exp K) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcond_d : (1 : K) * B ^ d ≠ A ^ d ∨ (1 ≤ k ∧ A ^ d ≠ 0) :=
    hk.imp (fun hne ↦ by simpa using hne) fun hk1 ↦ ⟨hk1, pow_ne_zero d hA⟩
  have hF_d : (C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d)) *
      rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) =
      C (2 * (2 : K)⁻¹ ^ k * (d : K) ^ k) * X ^ k := by
    have hm := congr_arg (rescale (d : K)) (mul_ozdenFactorSeries hcond_d)
    rwa [map_mul, map_sub, map_mul, one_mul, rescale_C_apply, rescale_C_apply,
      rescale_C_mul_X_pow] at hm
  have hc_cancel : C ((d : K)⁻¹ ^ k) * C (2 * (2 : K)⁻¹ ^ k * (d : K) ^ k) =
      C (2 * (2 : K)⁻¹ ^ k) := by
    rw [← map_mul]; congr 1; rw [inv_pow]; field_simp [pow_ne_zero k hd_ne]
  rw [dirichletOzdenGenSeries_def, ← mul_assoc, mul_comm (C (B ^ d) * _ - C (A ^ d)),
    mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  calc C ((d : K)⁻¹ ^ k) *
          ((C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d)) *
            (C (χ j * (B / A) ^ j) *
              rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
              rescale (x + (j : K)) (exp K)))
      = (C ((d : K)⁻¹ ^ k) *
          ((C (B ^ d) * rescale (d : K) (exp K) - C (A ^ d)) *
            rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)))) *
          (C (χ j * (B / A) ^ j) * rescale (x + (j : K)) (exp K)) := by ring
    _ = C (2 * (2 : K)⁻¹ ^ k) * X ^ k *
          (C (χ j * (B / A) ^ j) * rescale (x + (j : K)) (exp K)) := by
          rw [hF_d, ← mul_assoc _ _ (X ^ k), hc_cancel, mul_assoc]

/-- For every modulus $d \ge 2$, $\chi(0) = \chi(d) = 0$ in `ZMod d`, so summing `j` over
`Finset.Icc 1 d` gives the exact same generating series as summing over `Finset.range d`. -/
theorem dirichletOzdenGenSeries_eq_Icc_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (χ : DirichletCharacter K d) (x : K) (k : ℕ) (A B : K) :
    dirichletOzdenGenSeries χ x k A B =
      C ((d : K)⁻¹ ^ k) *
        ∑ j ∈ Icc 1 d,
          C (χ j * (B / A) ^ j) *
            rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
            rescale (x + (j : K)) (exp K) := by
  have : Fact (1 < d) := ⟨by omega⟩
  have hχ0 : χ (0 : ZMod d) = 0 := MulChar.map_nonunit χ not_isUnit_zero
  let term : ℕ → K⟦X⟧ := fun j ↦
    C (χ j * (B / A) ^ j) * rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
      rescale (x + (j : K)) (exp K)
  have ht0 : term 0 = 0 := by simp [term, hχ0]
  have htd : term d = 0 := by simp [term, hχ0]
  have hrange : range d = insert 0 (Ico 1 d) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  have hIcc : Icc 1 d = insert d (Ico 1 d) := by
    ext j; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [dirichletOzdenGenSeries_def]; congr 1
  change ∑ j ∈ range d, term j = ∑ j ∈ Icc 1 d, term j
  rw [hrange, hIcc, sum_insert (by simp), sum_insert (by simp), ht0, htd]

/-- At conductor $d = 1$ (primitive character $\chi = 1$ on `ZMod 1` of conductor $1$), summing
over `j ∈ Icc (1 : ℕ) 1` differs from `dirichletOzdenGenSeries` (summed over `range 1`) at
$(x, A, B) = (0, 1, 2)$ for every $k \in \mathbb{N}$ (in particular $k = 1 \ge 1$). -/
theorem dirichletOzdenGenSeries_Icc_one_ne_range_one (k : ℕ) :
    (1 : DirichletCharacter K 1).conductor = 1 ∧
      dirichletOzdenGenSeries (1 : DirichletCharacter K 1) 0 k 1 2 ≠
        C ((1 : K)⁻¹ ^ k) *
          ∑ j ∈ Icc (1 : ℕ) 1,
            C ((1 : DirichletCharacter K 1) j * ((2 : K) / 1) ^ j) *
              rescale (1 : K) (ozdenFactorSeries 1 k ((1 : K) ^ 1) ((2 : K) ^ 1)) *
              rescale ((0 : K) + (j : K)) (exp K) := by
  refine ⟨DirichletCharacter.conductor_one, fun h ↦ ?_⟩
  have hc := congr_arg (coeff k) h
  have hne : (1 : K) * 2 ≠ 1 := by norm_num
  have hchar : ∀ z : ZMod 1, (1 : DirichletCharacter K 1) z = 1 := fun z ↦ by
    rw [Subsingleton.elim z 1]; exact map_one _
  have hcc_R : constantCoeff (ozdenReducedSeries (1 : K) k 1 2) = 2 * (2 : K)⁻¹ ^ k := by
    rw [constantCoeff_ozdenReducedSeries_of_ne k hne]; ring
  have hk_lhs : coeff k (ozdenFactorSeries (1 : K) k 1 2 * rescale (0 : K) (exp K)) =
      2 * (2 : K)⁻¹ ^ k := by
    have hr0 : rescale (0 : K) (exp K) = 1 := by
      ext m; cases m <;> simp
    rw [hr0, mul_one, ozdenFactorSeries_of_ne k hne]
    simp [PowerSeries.coeff_X_pow_mul', hcc_R]
  have hk_rhs : coeff k (C (2 : K) * ozdenFactorSeries (1 : K) k 1 2 * exp K) =
      2 * (2 * (2 : K)⁻¹ ^ k) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, ozdenFactorSeries_of_ne k hne, mul_assoc]
    simp [PowerSeries.coeff_X_pow_mul', hcc_R]
  rw [dirichletOzdenGenSeries_def, range_one, Icc_self, sum_singleton, sum_singleton] at hc
  simp only [inv_one, one_pow, map_one, one_mul, hchar, Nat.cast_zero, zero_add, pow_zero,
    div_one, pow_one, Nat.cast_one, PowerSeries.rescale_one, RingHom.id_apply] at hc
  rw [hk_lhs, hk_rhs] at hc
  have hnz : (2 : K) * (2 : K)⁻¹ ^ k ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero k (inv_ne_zero two_ne_zero))
  exact hnz (by linear_combination -hc)

/-- Pointwise evaluation $y_{n,\chi,\beta}(x : k, a, b) = n! \cdot [X^n] \mathcal{F}_{\chi,\beta}$
of the Dirichlet-character Ozden polynomial at $x \in K$. -/
@[expose]
noncomputable def dirichletOzdenPolyVal {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (x : K)
    (k : ℕ) (A B : K) : K :=
  (n.factorial : K) * coeff n (dirichletOzdenGenSeries χ x k A B)

/-- Definitional formula for `dirichletOzdenPolyVal`. -/
theorem dirichletOzdenPolyVal_def {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (x : K)
    (k : ℕ) (A B : K) :
    dirichletOzdenPolyVal χ n x k A B =
      (n.factorial : K) * coeff n (dirichletOzdenGenSeries χ x k A B) := rfl

@[simp, grind =]
theorem coeff_dirichletOzdenGenSeries {d : ℕ} (χ : DirichletCharacter K d)
    (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    coeff n (dirichletOzdenGenSeries χ x k A B) =
      dirichletOzdenPolyVal χ n x k A B / (n.factorial : K) := by
  rw [dirichletOzdenPolyVal_def, mul_div_cancel_left₀ _ (factorial_ne_zero_cast n)]

/-- Dirichlet-character Ozden number $y_{n,\chi,\beta}(k, a, b)$ (evaluation at $x = 0$). -/
@[expose]
noncomputable def dirichletOzdenNumber {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (k : ℕ)
    (A B : K) : K :=
  dirichletOzdenPolyVal χ n 0 k A B

/-- Definitional formula for `dirichletOzdenNumber`. -/
theorem dirichletOzdenNumber_def {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (k : ℕ)
    (A B : K) : dirichletOzdenNumber χ n k A B = dirichletOzdenPolyVal χ n 0 k A B := rfl

@[simp, grind =]
theorem dirichletOzdenPolyVal_zero_x {d : ℕ} (χ : DirichletCharacter K d)
    (n : ℕ) (k : ℕ) (A B : K) :
    dirichletOzdenPolyVal χ n 0 k A B = dirichletOzdenNumber χ n k A B := rfl

/-- Shift identity $\mathcal{F}_{\chi,\beta}(x; X) = \mathcal{F}_{\chi,\beta}(0; X) e^{x X}$. -/
theorem dirichletOzdenGenSeries_eq_zero_mul_rescale_exp {d : ℕ} (χ : DirichletCharacter K d)
    (x : K) (k : ℕ) (A B : K) :
    dirichletOzdenGenSeries χ x k A B =
      dirichletOzdenGenSeries χ 0 k A B * rescale x (exp K) := by
  rw [dirichletOzdenGenSeries_def, dirichletOzdenGenSeries_def, mul_assoc, sum_mul]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, mul_assoc (_ * _), add_comm x (j : K),
    ← PowerSeries.exp_mul_exp_eq_exp_add (j : K) x]

/-- Genuine polynomial $y_{n,\chi,\beta}(X : k, a, b) \in K[X]$ of the Dirichlet-character Ozden
family. -/
@[expose] noncomputable def dirichletOzdenPoly {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (k : ℕ)
    (A B : K) : K[X] :=
  ∑ m ∈ range (n + 1),
    Polynomial.C ((n.choose m : K) * dirichletOzdenNumber χ m k A B) * Polynomial.X ^ (n - m)

/-- Definitional formula for `dirichletOzdenPoly`. -/
theorem dirichletOzdenPoly_def {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (k : ℕ) (A B : K) :
    dirichletOzdenPoly χ n k A B = ∑ m ∈ range (n + 1),
      Polynomial.C ((n.choose m : K) * dirichletOzdenNumber χ m k A B) *
        Polynomial.X ^ (n - m) := rfl

@[simp, grind =]
theorem eval_dirichletOzdenPoly {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ)
    (x : K) (k : ℕ) (A B : K) :
    (dirichletOzdenPoly χ n k A B).eval x = dirichletOzdenPolyVal χ n x k A B := by
  rw [dirichletOzdenPoly_def, dirichletOzdenPolyVal_def,
    dirichletOzdenGenSeries_eq_zero_mul_rescale_exp, fact_coeff_mul_rescale_exp,
    Polynomial.eval_finsetSum]
  exact sum_congr rfl fun m _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      dirichletOzdenNumber_def, dirichletOzdenPolyVal_def]

@[simp, grind =]
theorem map_dirichletOzdenGenSeries {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) {d : ℕ} (χ : DirichletCharacter K d) (x : K) (k : ℕ) (A B : K) :
    PowerSeries.map f (dirichletOzdenGenSeries χ x k A B) =
      dirichletOzdenGenSeries (χ.ringHomComp f) (f x) k (f A) (f B) := by
  rw [dirichletOzdenGenSeries_def, dirichletOzdenGenSeries_def, map_mul, PowerSeries.map_C,
    map_pow, map_inv₀, map_natCast, map_sum]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_
  have hres1 : PowerSeries.map f (rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d))) =
      rescale (d : L) (ozdenFactorSeries 1 k (f A ^ d) (f B ^ d)) := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, map_mul,
      map_pow, map_natCast, ← PowerSeries.coeff_map, map_ozdenFactorSeries, map_one, map_pow,
      map_pow]
  have hC : PowerSeries.map f (C (χ j * (B / A) ^ j)) =
      C ((χ.ringHomComp f) j * (f B / f A) ^ j) := by
    rw [PowerSeries.map_C, map_mul, MulChar.ringHomComp_apply, map_pow, map_div₀]
  have hexp : PowerSeries.map f (rescale (x + (j : K)) (exp K)) =
      rescale (f x + (j : L)) (exp L) := by rw [map_rescale_exp, map_add, map_natCast]
  rw [map_mul, map_mul, hC, hres1, hexp]

/-- Field homomorphisms preserve `dirichletOzdenPolyVal`. -/
@[simp, grind =]
theorem map_dirichletOzdenPolyVal {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) {d : ℕ} (χ : DirichletCharacter K d) (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    f (dirichletOzdenPolyVal χ n x k A B) =
      dirichletOzdenPolyVal (χ.ringHomComp f) n (f x) k (f A) (f B) := by
  have hc := congr_arg (coeff n) (map_dirichletOzdenGenSeries f χ x k A B)
  rw [PowerSeries.coeff_map] at hc
  rw [dirichletOzdenPolyVal_def, dirichletOzdenPolyVal_def, map_mul, map_natCast, hc]

/-- Distribution formula for Dirichlet-character Ozden polynomials (Theorem 8, `main.tex:796–857`;
$1 \le d$):
$y_{n,\chi,\beta}(x : k, A, B) =
  d^{n - k} \sum_{j=0}^{d-1} \chi(j) (B / A)^j y_n((x + j) / d : k, A^d, B^d)$,
with exact integer exponent $(d : K)^{(n : \mathbb{Z}) - (k : \mathbb{Z})}$. -/
theorem dirichletOzdenPolyVal_distribution {d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter K d)
    (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    dirichletOzdenPolyVal χ n x k A B =
      (d : K) ^ ((n : ℤ) - (k : ℤ)) *
        ∑ j ∈ range d,
          χ j * (B / A) ^ j * ozdenPolyVal n ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgen : dirichletOzdenGenSeries χ x k A B =
      C ((d : K)⁻¹ ^ k) *
        ∑ j ∈ range d,
          C (χ j * (B / A) ^ j) *
            rescale (d : K) (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d)) := by
    rw [dirichletOzdenGenSeries_def]; congr 1; refine sum_congr rfl fun j _ ↦ ?_
    have hresc : rescale (d : K) (ozdenGenSeries ((x + (j : K)) / (d : K)) k (A ^ d) (B ^ d)) =
        rescale (d : K) (ozdenFactorSeries 1 k (A ^ d) (B ^ d)) *
          rescale (x + (j : K)) (exp K) := by
      rw [ozdenGenSeries_def, map_mul, PowerSeries.rescale_rescale, div_mul_cancel₀ _ hd_ne]
    rw [hresc, mul_assoc]
  rw [dirichletOzdenPolyVal_def, hgen, PowerSeries.coeff_C_mul, map_sum, mul_left_comm, mul_sum,
    mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, ozdenPolyVal_def, zpow_sub₀ hd_ne,
    zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]; ring

/-! ### Section 2 repaired multinomial convolutions (Theorems 9 & 11) and counterexamples -/

/-- Repaired multinomial convolution for multiple twisted Ozden numbers (Theorem 9,
`main.tex:999–1067`; under the non-singular condition $w B \ne A$):
$\frac{y_{n + k h, w}^{(h)}(k, A, B)}{(k h)! \binom{n + k h}{k h}} =
  \sum_{\sum_i l_i = n} \mathrm{multinomial}(l) \prod_{i=0}^{h-1}
    \frac{y_{l_i + k, w}^{(1)}(k, A, B)}{k! \binom{l_i + k}{k}}$. -/
theorem multiTwistedOzdenNumber_eq_sum_piAntidiag (n h : ℕ) {w : K} (k : ℕ) {A B : K}
    (hne : w * B ≠ A) :
    multiTwistedOzdenNumber (n + k * h) h w k A B /
        (((k * h).factorial : K) * ((n + k * h).choose (k * h) : K)) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin h)) n,
        (Nat.multinomial univ l : K) *
          ∏ i : Fin h,
            multiTwistedOzdenNumber (l i + k) 1 w k A B /
              ((k.factorial : K) * ((l i + k).choose k : K)) := by
  have hnorm : ∀ r m, multiTwistedOzdenNumber (r + k * m) m w k A B /
      (((k * m).factorial : K) * ((r + k * m).choose (k * m) : K)) =
      (r.factorial : K) * coeff r (ozdenReducedSeries w k A B ^ m) := fun r m ↦ by
    rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def,
      multiTwistedOzdenGenSeries_zero_x, ozdenFactorSeries_of_ne k hne, mul_pow, ← pow_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      mul_div_right_comm, fact_div_fact_mul_choose]
  rw [hnorm n h, fact_coeff_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun l _ ↦ ?_
  congr 1; exact prod_congr rfl fun i _ ↦ by simpa [mul_one] using (hnorm (l i) 1).symm

/-- Repaired multinomial convolution for multiple twisted Ozden polynomials of positive order
$h = m + 1$ (Theorem 11, `main.tex:1129–1197`; under the non-singular condition $w B \ne A$),
factoring $h - 1 = m$ order-$1$ number factors and one order-$1$ polynomial factor at
`Fin.last m`. -/
theorem multiTwistedOzdenPolyVal_eq_sum_piAntidiag (n m : ℕ) {w : K} (x : K) (k : ℕ) {A B : K}
    (hne : w * B ≠ A) :
    multiTwistedOzdenPolyVal (n + k * (m + 1)) (m + 1) w x k A B /
        (((k * (m + 1)).factorial : K) *
          ((n + k * (m + 1)).choose (k * (m + 1)) : K)) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin (m + 1))) n,
        (Nat.multinomial univ l : K) *
          (multiTwistedOzdenPolyVal (l (Fin.last m) + k) 1 w x k A B /
            ((k.factorial : K) * ((l (Fin.last m) + k).choose k : K))) *
          ∏ j : Fin m,
            multiTwistedOzdenNumber (l j.castSucc + k) 1 w k A B /
              ((k.factorial : K) * ((l j.castSucc + k).choose k : K)) := by
  have hnorm_poly : ∀ r p, multiTwistedOzdenPolyVal (r + k * p) p w x k A B /
      (((k * p).factorial : K) * ((r + k * p).choose (k * p) : K)) =
      (r.factorial : K) * coeff r (ozdenReducedSeries w k A B ^ p * rescale x (exp K)) :=
    fun r p ↦ by
      rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_def,
        ozdenFactorSeries_of_ne k hne, mul_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
        ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_div_right_comm,
        fact_div_fact_mul_choose]
  have hnorm_num : ∀ r, multiTwistedOzdenNumber (r + k) 1 w k A B /
      ((k.factorial : K) * ((r + k).choose k : K)) =
      (r.factorial : K) * coeff r (ozdenReducedSeries w k A B) := fun r ↦ by
    rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def,
      multiTwistedOzdenGenSeries_zero_x, pow_one, ozdenFactorSeries_of_ne k hne,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      mul_div_right_comm, fact_div_fact_mul_choose]
  rw [hnorm_poly n (m + 1), pow_succ, mul_assoc,
    fact_coeff_pow_mul_eq_sum_piAntidiag (ozdenReducedSeries w k A B)
      (ozdenReducedSeries w k A B * rescale x (exp K)) m n]
  refine sum_congr rfl fun l _ ↦ ?_
  have hlast := hnorm_poly (l (Fin.last m)) 1
  simp only [mul_one, pow_one] at hlast
  rw [← hlast]; congr 1
  exact prod_congr rfl fun j _ ↦ (hnorm_num (l j.castSucc)).symm

/-- Concrete counterexample over any characteristic-zero field $K$ to the literal printed
superscript-$(h)$ / shift-$k h$ formula for multiple twisted Ozden numbers: at
$(h, n, k, w, A, B) = (2, 1, 1, 1, 1, 2)$ (with $h, n, k \ge 1$ and $w B - A = 1$), the left-hand
side equals $-4$ while the literal superscript-$(h)$ / shift-$k h$ right-hand side equals $-8$. -/
theorem multiTwistedOzdenNumber_literal_printed_ne :
    multiTwistedOzdenNumber (1 + 1 * 2) 2 (1 : K) 1 1 2 /
        (((1 * 2).factorial : K) * ((1 + 1 * 2).choose (1 * 2) : K)) ≠
      ∑ l ∈ piAntidiag (univ : Finset (Fin 2)) 1,
        (Nat.multinomial univ l : K) *
          ∏ i : Fin 2,
            multiTwistedOzdenNumber (l i + 1 * 2) 2 (1 : K) 1 1 2 /
              (((1 * 2).factorial : K) * ((l i + 1 * 2).choose (1 * 2) : K)) := by
  have hne : (1 : K) * 2 ≠ 1 := by norm_num
  have hR_mul : (C (2 : K) * exp K - 1) * ozdenReducedSeries (1 : K) 1 1 2 = 1 := by
    have hm := mul_ozdenFactorSeries (K := K) (w := 1) (k := 1) (A := 1) (B := 2) (Or.inl hne)
    rw [ozdenFactorSeries_of_ne 1 hne, one_mul, pow_one, pow_one,
      mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one, one_mul] at hm
    apply PowerSeries.X_mul_cancel
    calc (X : K⟦X⟧) * ((C (2 : K) * exp K - 1) * ozdenReducedSeries 1 1 1 2)
        = (C (2 : K) * exp K - 1) * (X * ozdenReducedSeries 1 1 1 2) := by ring
      _ = X * 1 := by rw [hm, mul_one]
  have hR0 : coeff 0 (ozdenReducedSeries (1 : K) 1 1 2) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_ozdenReducedSeries_of_ne 1 hne]
    norm_num
  have hR1 : coeff 1 (ozdenReducedSeries (1 : K) 1 1 2) = -2 := by
    have hc1 := congr_arg (coeff 1) hR_mul
    rw [PowerSeries.coeff_one, ite_eq_right one_ne_zero, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one] at hc1
    dsimp only at hc1
    simp only [Nat.sub_zero, Nat.sub_self, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, ite_eq_left, ite_eq_right one_ne_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one, sub_zero, hR0] at hc1
    linear_combination hc1
  have hR2_0 : coeff 0 (ozdenReducedSeries (1 : K) 1 1 2 ^ 2) = 1 := by
    rw [sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hR0, mul_one]
  have hR2_1 : coeff 1 (ozdenReducedSeries (1 : K) 1 1 2 ^ 2) = -4 := by
    rw [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      sum_range_one]
    dsimp only; rw [hR0, hR1]; ring
  have hval2 : ∀ r, multiTwistedOzdenNumber (r + 1 * 2) 2 (1 : K) 1 1 2 /
      (((1 * 2).factorial : K) * ((r + 1 * 2).choose (1 * 2) : K)) =
      (r.factorial : K) * coeff r (ozdenReducedSeries (1 : K) 1 1 2 ^ 2) := fun r ↦ by
    rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def,
      multiTwistedOzdenGenSeries_zero_x, ozdenFactorSeries_of_ne 1 hne, mul_pow, ← pow_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel,
      mul_div_right_comm, fact_div_fact_mul_choose]
  have hrhs_eq :
      (∑ l ∈ piAntidiag (univ : Finset (Fin 2)) 1,
        (Nat.multinomial univ l : K) *
          ∏ i : Fin 2,
            multiTwistedOzdenNumber (l i + 1 * 2) 2 (1 : K) 1 1 2 /
              (((1 * 2).factorial : K) * ((l i + 1 * 2).choose (1 * 2) : K))) =
      (Nat.factorial 1 : K) * coeff 1 ((ozdenReducedSeries (1 : K) 1 1 2 ^ 2) ^ 2) := by
    rw [fact_coeff_pow_eq_sum_piAntidiag (ozdenReducedSeries (1 : K) 1 1 2 ^ 2) 2 1]
    refine sum_congr rfl fun l _ ↦ ?_
    congr 1; exact prod_congr rfl fun i _ ↦ hval2 (l i)
  have hR4_1 : coeff 1 ((ozdenReducedSeries (1 : K) 1 1 2 ^ 2) ^ 2) = -8 := by
    rw [sq (ozdenReducedSeries (1 : K) 1 1 2 ^ 2), PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_one]
    dsimp only; rw [hR2_0, hR2_1]; ring
  rw [hval2 1, hrhs_eq, Nat.factorial_one, Nat.cast_one, one_mul, one_mul, hR2_1, hR4_1]
  norm_num

/-- Concrete counterexample over any characteristic-zero field $K$ to the literal printed
superscript-$(h)$ / shift-$k h$ formula for multiple twisted Ozden polynomials: at
$(h, n, k, w, x, A, B) = (2, 1, 1, 1, 0, 1, 2)$, the left-hand side equals $-4$ while the literal
superscript-$(h)$ / shift-$k h$ right-hand side equals $-8$. -/
theorem multiTwistedOzdenPolyVal_literal_printed_ne :
    multiTwistedOzdenPolyVal (1 + 1 * 2) 2 (1 : K) 0 1 1 2 /
        (((1 * 2).factorial : K) * ((1 + 1 * 2).choose (1 * 2) : K)) ≠
      ∑ l ∈ piAntidiag (univ : Finset (Fin 2)) 1,
        (Nat.multinomial univ l : K) *
          (multiTwistedOzdenPolyVal (l (Fin.last 1) + 1 * 2) 2 (1 : K) 0 1 1 2 /
            (((1 * 2).factorial : K) * ((l (Fin.last 1) + 1 * 2).choose (1 * 2) : K))) *
          ∏ j : Fin 1,
            multiTwistedOzdenNumber (l j.castSucc + 1 * 2) 2 (1 : K) 1 1 2 /
              (((1 * 2).factorial : K) * ((l j.castSucc + 1 * 2).choose (1 * 2) : K)) := by
  have hrew :
      (∑ l ∈ piAntidiag (univ : Finset (Fin 2)) 1,
        (Nat.multinomial univ l : K) *
          (multiTwistedOzdenPolyVal (l (Fin.last 1) + 1 * 2) 2 (1 : K) 0 1 1 2 /
            (((1 * 2).factorial : K) * ((l (Fin.last 1) + 1 * 2).choose (1 * 2) : K))) *
          ∏ j : Fin 1,
            multiTwistedOzdenNumber (l j.castSucc + 1 * 2) 2 (1 : K) 1 1 2 /
              (((1 * 2).factorial : K) * ((l j.castSucc + 1 * 2).choose (1 * 2) : K))) =
      ∑ l ∈ piAntidiag (univ : Finset (Fin 2)) 1,
        (Nat.multinomial univ l : K) *
          ∏ i : Fin 2,
            multiTwistedOzdenNumber (l i + 1 * 2) 2 (1 : K) 1 1 2 /
              (((1 * 2).factorial : K) * ((l i + 1 * 2).choose (1 * 2) : K)) := by
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Fin.prod_univ_castSucc (n := 1), Fin.prod_univ_one, multiTwistedOzdenPolyVal_zero_x]
    ring
  rw [multiTwistedOzdenPolyVal_zero_x, hrew]
  exact multiTwistedOzdenNumber_literal_printed_ne

end Section1Identities

end Papers.arxiv_1201_1315

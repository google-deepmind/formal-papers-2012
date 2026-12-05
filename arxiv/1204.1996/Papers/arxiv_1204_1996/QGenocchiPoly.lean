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

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted $q$-Genocchi Numbers and Polynomials

This module formalizes Sections 1 and 2 of Serkan Araci, Mehmet Acikgoz, and Aynur Gursul,
"Analytic Continuation of weighted $q$-Genocchi numbers and polynomials" (`arXiv:1204.1996v1`),
developing complex $q$-integers $[x : q]$, weighted $q$-integers $[x : q^\alpha]$, the exponential
generating function $\widetilde{T}_q^{(\alpha)}(x, t)$ of weighted $q$-Genocchi polynomials
$\widetilde{G}_{n,q}(x \mid \alpha)$ and numbers $\widetilde{G}_{n,q}(\alpha)$, the explicit
binomial formula, the addition/binomial expansion theorem, and the alternating $q$-power sum
identities (together with compiling counterexamples documenting the statement discrepancies in the
printed versions of the alternating-sum identities).

## Main declarations

- `Papers.arxiv_1204_1996.qInt`, `Papers.arxiv_1204_1996.weightedQInt`: complex $q$-integer
  $[x : q]$ and weighted $q$-integer $[x : q^\alpha]$ with evaluation, addition, and uniform bound
  API.
- `Papers.arxiv_1204_1996.weightedQGenocchiGenFun`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPoly`,
  `Papers.arxiv_1204_1996.weightedQGenocchiNum`: generating function, weighted $q$-Genocchi
  polynomials, and weighted $q$-Genocchi numbers, with convergence
  (`summable_weightedQGenocchiTerm`, `summable_weightedQGenocchiGenFunTerm`,
  `summable_weightedQGenocchiGenFunTerm_zero_weight`), generating-function expansion
  (`hasSum_weightedQGenocchiPoly_genFun`, `hasSum_weightedQGenocchiPoly_genFun_zero_weight`),
  uniqueness (`eq_weightedQGenocchiPoly_of_hasSum_genFun`), and scaling
  (`weightedQGenocchiGenFun_eq_mul_zero`).
- `Papers.arxiv_1204_1996.weightedQGenocchiPoly_succ_div_eq_binomial_sum`,
  `Papers.arxiv_1204_1996.weightedQGenocchiNum_succ_div_eq_binomial_sum`: explicit finite binomial
  sum representation and concrete evaluations at $q = 1/2$, $\alpha = 1$.
- `Papers.arxiv_1204_1996.weightedQGenocchiPoly_eq_sum_choose`,
  `Papers.arxiv_1204_1996.weightedQGenocchiPoly_natCast_eq_sum_choose`: binomial/addition expansion
  of weighted $q$-Genocchi polynomials in terms of weighted $q$-Genocchi numbers.
- `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum`,
  `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_even`,
  `Papers.arxiv_1204_1996.weightedQGenocchi_alternating_sum_odd`,
  `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_even`,
  `Papers.arxiv_1204_1996.weightedQGenocchi_expanded_sum_odd`: repaired alternating $q$-power sum
  identities and expanded forms, alongside counterexamples to the printed formulas
  (`printed_eq6_counterexample`, `printed_eq7_counterexample`, `printed_eq9_counterexample`,
  `printed_eq10_counterexample`).

## Source correspondence

- `main.tex` (`arXiv:1204.1996v1`, Sections 1–2):
  - Section 1 (`[x : q]`, lines 117–121): `qInt`, `weightedQInt`, and their API
  - Eqs. (2.1), (2.4), (2.5) (lines 150–192): `weightedQGenocchiGenFun`, `weightedQGenocchiPoly`,
    `weightedQGenocchiNum`, `hasSum_weightedQGenocchiPoly_genFun`,
    `hasSum_weightedQGenocchiPoly_genFun_zero_weight`, `eq_weightedQGenocchiPoly_of_hasSum_genFun`,
    `weightedQGenocchiGenFun_eq_mul_zero`
  - Eq. (2.2) (lines 160–165): `weightedQGenocchiPoly_succ_div_eq_binomial_sum`,
    `weightedQGenocchiNum_succ_div_eq_binomial_sum`
  - Eqs. (2.3), (2.8) (lines 169–173, 224–228): `weightedQGenocchiPoly_eq_sum_choose`,
    `weightedQGenocchiPoly_natCast_eq_sum_choose`
  - Eq. (2.6) (lines 203–208, repaired + counterexample):
    `weightedQGenocchi_alternating_sum_even`, `printed_eq6_counterexample`
  - Eq. (2.7) (lines 216–221, repaired + counterexample):
    `weightedQGenocchi_alternating_sum_odd`, `printed_eq7_counterexample`
  - Eq. (2.9) (lines 231–238, repaired + counterexample):
    `weightedQGenocchi_expanded_sum_even`, `printed_eq9_counterexample`
  - Eq. (2.10) (lines 242–249, repaired + counterexample):
    `weightedQGenocchi_expanded_sum_odd`, `printed_eq10_counterexample`

## Formalization Notes

- Eq. (2.6) (even $k$): the printed RHS writes
  $[2 : q] \sum_{l=0}^{k-1} (-1)^l q^{k-l-1} [l : q^\alpha]^n$, whereas telescoping the defining
  series yields $-[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$ (both the overall sign and
  the exponent of $q$ differ). Disproved at $q = 1/2$, $\alpha = 1$, $n = 1$, $k = 2$ in
  `printed_eq6_counterexample`.
- Eq. (2.7) (odd $k$): the printed RHS writes $q^{k-l-1}$ inside the sum instead of $q^l$.
  Disproved at $q = 1/2$, $\alpha = 1$, $n = 1$, $k = 3$ in `printed_eq7_counterexample`.
- Eq. (2.9) (even $k$): besides inheriting the printed LHS of Eq. (2.6), the printed RHS omits the
  leading factor $q^k$ (writing $(q^{\alpha k n} - 1)$ instead of $(q^{k + \alpha k n} - 1)$ and
  $q^{-\alpha k}$ instead of $q^k (q^{\alpha k})^{-1}$) and writes the outer parameter $k$ instead
  of the summation index $j$ inside $\widetilde{G}_{k,q}(\alpha) [k : q^\alpha]^{n+1-k}$. Disproved
  at $q = 1/2$, $\alpha = 1$, $n = 1$, $k = 2$ in `printed_eq9_counterexample`.
- Eq. (2.10) (odd $k$): carries the analogous discrepancies as Eq. (2.9) (inheriting $q^{k-l-1}$,
  omitting the leading $q^k$ factor, and printing $k$ for the summation index $j$). Disproved at
  $q = 1/2$, $\alpha = 1$, $n = 0$, $k = 1$ in `printed_eq10_counterexample`.
- Eq. (2.2) requires $\alpha \neq 0$ (and $q \neq 0$ for arbitrary $x \in \mathbb{C}$, since
  $0^{\alpha l x}$ jumps at $m + x = 0$; at $x = 0$ the formula holds for all $\|q\| < 1$ and
  $\alpha \neq 0$).
- Eqs. (2.3) and (2.8) require $q \neq 0$ because of the prefactor $q^{-\alpha x}$ and the
  complex-power addition law.
-/

public section

namespace Papers.arxiv_1204_1996

section QInt

/-- Complex $q$-integer $[x : q] = (q^x - 1) / (q - 1)$ for $q \neq 1$, totalized to $x$ at
$q = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def qInt (q x : ℂ) : ℂ :=
  if q = 1 then x else (q ^ x - 1) / (q - 1)

/-- Unfolding of `qInt`. -/
theorem qInt_def (q x : ℂ) :
    qInt q x = if q = 1 then x else (q ^ x - 1) / (q - 1) := by rfl

/-- Specialization $[x : 1] = x$ at $q = 1$. -/
@[simp, grind =] theorem qInt_one_left (x : ℂ) : qInt 1 x = x := by
  simp [qInt_def]

/-- Base case $[0 : q] = 0$. -/
@[simp, grind =] theorem qInt_zero (q : ℂ) : qInt q 0 = 0 := by
  by_cases hq : q = 1 <;> simp [qInt_def, hq]

/-- Evaluation $[1 : q] = 1$. -/
@[simp, grind =] theorem qInt_one (q : ℂ) : qInt q 1 = 1 := by
  by_cases hq : q = 1
  · simp [hq]
  · simp [qInt_def, hq, div_self (sub_ne_zero.mpr hq)]

/-- Evaluation $[2 : q] = 1 + q$ for all $q \in \mathbb{C}$. -/
@[simp, grind =] theorem qInt_two (q : ℂ) : qInt q 2 = 1 + q := by
  by_cases hq : q = 1
  · subst hq; norm_num
  · have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    simp only [qInt_def, hq, ↓reduceIte, Complex.cpow_two]
    rw [div_eq_iff hq1]
    ring

/-- Explicit rational formula $[x : q] = (q^x - 1) / (q - 1)$ for $q \neq 1$. -/
theorem qInt_of_ne_one {q : ℂ} (hq : q ≠ 1) (x : ℂ) :
    qInt q x = (q ^ x - 1) / (q - 1) := by
  simp [qInt_def, hq]

/-- On natural numbers $n \in \mathbb{N}$, `qInt q n` coincides with `qBracket q n` for every
$q \in \mathbb{C}$. -/
theorem qInt_natCast_eq_qBracket (q : ℂ) (n : ℕ) : qInt q (n : ℂ) = qBracket q n := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [qInt_of_ne_one hq, Complex.cpow_natCast, qBracket_natCast]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    rw [div_eq_iff hq1, QAnalogue.qInt_mul_sub_one]

/-- Weighted complex $q$-integer $[x : q^\alpha] = (q^{\alpha x} - 1) / (q^\alpha - 1)$ for
$\alpha \neq 0$, totalized to $x$ at $\alpha = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQInt (q : ℂ) (α : ℕ) (x : ℂ) : ℂ :=
  if α = 0 then x else (q ^ ((α : ℂ) * x) - 1) / (q ^ α - 1)

/-- Unfolding of `weightedQInt`. -/
theorem weightedQInt_def (q : ℂ) (α : ℕ) (x : ℂ) :
    weightedQInt q α x = if α = 0 then x else (q ^ ((α : ℂ) * x) - 1) / (q ^ α - 1) := by rfl

/-- Specialization $[x : q^0] = x$ at weight $\alpha = 0$. -/
@[simp, grind =] theorem weightedQInt_zero_left (q x : ℂ) : weightedQInt q 0 x = x := by
  simp [weightedQInt_def]

/-- Explicit formula $[x : q^\alpha] = (q^{\alpha x} - 1) / (q^\alpha - 1)$ for $\alpha \neq 0$. -/
theorem weightedQInt_of_ne_zero (q : ℂ) {α : ℕ} (hα : α ≠ 0) (x : ℂ) :
    weightedQInt q α x = (q ^ ((α : ℂ) * x) - 1) / (q ^ α - 1) := by
  simp [weightedQInt_def, hα]

/-- Specialization at weight $\alpha = 1$: `weightedQInt q 1 x = qInt q x` for $q \neq 1$. -/
theorem weightedQInt_one_left {q : ℂ} (hq : q ≠ 1) (x : ℂ) :
    weightedQInt q 1 x = qInt q x := by
  simp [weightedQInt_def, qInt_of_ne_one hq]

/-- Base case $[0 : q^\alpha] = 0$. -/
@[simp, grind =] theorem weightedQInt_zero (q : ℂ) (α : ℕ) : weightedQInt q α 0 = 0 := by
  by_cases hα : α = 0 <;> simp [weightedQInt_def, hα]

/-- Evaluation $[1 : q^\alpha] = 1$ when $\alpha = 0$ or $q^\alpha \neq 1$. -/
theorem weightedQInt_one {q : ℂ} {α : ℕ} (h : α = 0 ∨ q ^ α ≠ 1) :
    weightedQInt q α 1 = 1 := by
  rcases h with rfl | hqα
  · simp
  · by_cases hα : α = 0
    · subst hα; simp
    · rw [weightedQInt_of_ne_zero q hα, mul_one, Complex.cpow_natCast,
        div_self (sub_ne_zero.mpr hqα)]

private lemma pow_ne_one_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0) :
    q ^ α ≠ 1 := by
  intro h
  have hnorm : ‖q ^ α‖ = 1 := by rw [h, norm_one]
  rw [norm_pow] at hnorm
  have hlt : ‖q‖ ^ α < 1 := pow_lt_one₀ (norm_nonneg q) hq hα
  linarith

private lemma ne_one_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : q ≠ 1 := by
  intro h; rw [h, norm_one] at hq; exact lt_irrefl 1 hq

private lemma one_add_pow_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    (1 : ℂ) + q ^ k ≠ 0 := by
  intro h
  have hqneg : q ^ k = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖q ^ k‖ = 1 := by rw [hqneg, norm_neg, norm_one]
  rw [norm_pow] at hnorm
  have hlt : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq hk
  linarith

/-- On natural numbers $n \in \mathbb{N}$, `weightedQInt q α n` coincides with
`qBracket (q ^ α) n` whenever $\alpha = 0$ or $q^\alpha \neq 1$. -/
theorem weightedQInt_natCast_eq_qBracket {q : ℂ} {α : ℕ} (h : α = 0 ∨ q ^ α ≠ 1) (n : ℕ) :
    weightedQInt q α (n : ℂ) = qBracket (q ^ α) n := by
  rcases h with rfl | hqα
  · simp
  · by_cases hα : α = 0
    · subst hα; simp
    · rw [weightedQInt_of_ne_zero q hα, qBracket_natCast]
      have hpow : q ^ ((α : ℂ) * (n : ℂ)) = (q ^ α) ^ n := by
        rw [← Nat.cast_mul, Complex.cpow_natCast, pow_mul]
      rw [hpow, div_eq_iff (sub_ne_zero.mpr hqα), QAnalogue.qInt_mul_sub_one]

/-- On natural numbers $n \in \mathbb{N}$, `weightedQInt q α n = qBracket (q ^ α) n` for all
$\|q\| < 1$ and $\alpha \in \mathbb{N}$. -/
theorem weightedQInt_natCast_eq_qBracket_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (α n : ℕ) :
    weightedQInt q α (n : ℂ) = qBracket (q ^ α) n := by
  by_cases hα : α = 0
  · exact weightedQInt_natCast_eq_qBracket (Or.inl hα) n
  · exact weightedQInt_natCast_eq_qBracket (Or.inr (pow_ne_one_of_norm_lt_one hq hα)) n

/-- Branch-cut compatibility: when $\alpha \neq 0$, $q^\alpha \neq 1$, and
$\alpha \arg(q) \in (-\pi, \pi]$, we have $[x : q^\alpha] = \mathrm{qInt}(q^\alpha, x)$. -/
theorem weightedQInt_eq_qInt_pow {q : ℂ} {α : ℕ} (hα : α ≠ 0) (hqα : q ^ α ≠ 1)
    (harg : (α : ℝ) * q.arg ∈ Set.Ioc (-Real.pi) Real.pi) (x : ℂ) :
    weightedQInt q α x = qInt (q ^ α) x := by
  rw [weightedQInt_of_ne_zero q hα, qInt_of_ne_one hqα,
    Complex.cpow_nat_mul' harg.1 harg.2 x]

/-- For positive real $q > 0$ with $q^\alpha \neq 1$ and $\alpha \neq 0$,
`weightedQInt (q : ℂ) α x = qInt ((q : ℂ) ^ α) x` without any argument hypothesis. -/
theorem weightedQInt_ofReal_eq_qInt_pow {q : ℝ} (hq : 0 < q) {α : ℕ} (hα : α ≠ 0)
    (hqα : (q : ℂ) ^ α ≠ 1) (x : ℂ) :
    weightedQInt (q : ℂ) α x = qInt ((q : ℂ) ^ α) x := by
  refine weightedQInt_eq_qInt_pow hα hqα ?_ x
  rw [Complex.arg_ofReal_of_nonneg hq.le, mul_zero]
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩

/-- Addition law for weighted $q$-integers:
$[m + x : q^\alpha] = q^{\alpha x} [m : q^\alpha] + [x : q^\alpha]$ whenever $q \neq 0$ and
either $\alpha = 0$ or $q^\alpha \neq 1$. -/
theorem weightedQInt_add {q : ℂ} (hq : q ≠ 0) {α : ℕ} (h : α = 0 ∨ q ^ α ≠ 1) (m x : ℂ) :
    weightedQInt q α (m + x) =
      q ^ ((α : ℂ) * x) * weightedQInt q α m + weightedQInt q α x := by
  rcases h with rfl | hqα
  · simp
  · by_cases hα : α = 0
    · subst hα; simp
    · rw [weightedQInt_of_ne_zero q hα, weightedQInt_of_ne_zero q hα,
        weightedQInt_of_ne_zero q hα, mul_add, Complex.cpow_add _ _ hq]
      have hd : q ^ α - 1 ≠ 0 := sub_ne_zero.mpr hqα
      field_simp [hd]
      ring

/-- Addition law for weighted $q$-integers under the standing hypothesis $\|q\| < 1$ and
$q \neq 0$. -/
theorem weightedQInt_add_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α : ℕ) (m x : ℂ) :
    weightedQInt q α (m + x) =
      q ^ ((α : ℂ) * x) * weightedQInt q α m + weightedQInt q α x := by
  by_cases hα : α = 0
  · exact weightedQInt_add hq0 (Or.inl hα) m x
  · exact weightedQInt_add hq0 (Or.inr (pow_ne_one_of_norm_lt_one hq hα)) m x

/-- Non-vanishing of positive integer weighted $q$-integers: $[m + 1 : q^\alpha] \neq 0$ for all
$\|q\| < 1$ and $\alpha, m \in \mathbb{N}$. -/
theorem weightedQInt_ne_zero_of_pos {q : ℂ} (hq : ‖q‖ < 1) (α m : ℕ) :
    weightedQInt q α ((m + 1 : ℕ) : ℂ) ≠ 0 := by
  by_cases hα : α = 0
  · subst hα
    simp only [weightedQInt_zero_left]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  · rw [weightedQInt_of_ne_zero q hα]
    have hd : q ^ α - 1 ≠ 0 := sub_ne_zero.mpr (pow_ne_one_of_norm_lt_one hq hα)
    have hnum : q ^ ((α : ℂ) * ((m + 1 : ℕ) : ℂ)) - 1 ≠ 0 := by
      rw [← Nat.cast_mul, Complex.cpow_natCast]
      exact sub_ne_zero.mpr (pow_ne_one_of_norm_lt_one hq (Nat.mul_ne_zero hα (Nat.succ_ne_zero m)))
    exact div_ne_zero hnum hd

/-- Uniform norm upper bound for $[m + x : q^\alpha]$ over $m \in \mathbb{N}$ when $\|q\| < 1$
and $\alpha \neq 0$. -/
theorem norm_weightedQInt_nat_add_le {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0) (x : ℂ) (m : ℕ) :
    ‖weightedQInt q α ((m : ℂ) + x)‖ ≤
      (max 1 ‖q ^ ((α : ℂ) * x)‖ + 1) / ‖q ^ α - 1‖ := by
  rw [weightedQInt_of_ne_zero q hα, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ‖q ^ ((α : ℂ) * ((m : ℂ) + x))‖ ≤ max 1 ‖q ^ ((α : ℂ) * x)‖ := by
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hx : (α : ℂ) * ((m : ℂ) + x) = 0
      · rw [hx, Complex.cpow_zero, norm_one]; exact le_max_left _ _
      · rw [Complex.zero_cpow hx, norm_zero]
        exact le_trans zero_le_one (le_max_left _ _)
    · rw [mul_add, Complex.cpow_add _ _ hq0, norm_mul, ← Nat.cast_mul, Complex.cpow_natCast,
        norm_pow]
      have hle : ‖q‖ ^ (α * m) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      calc ‖q‖ ^ (α * m) * ‖q ^ ((α : ℂ) * x)‖
          ≤ 1 * ‖q ^ ((α : ℂ) * x)‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖q ^ ((α : ℂ) * x)‖ := one_mul _
        _ ≤ max 1 ‖q ^ ((α : ℂ) * x)‖ := le_max_right _ _
  calc ‖q ^ ((α : ℂ) * ((m : ℂ) + x)) - 1‖
      ≤ ‖q ^ ((α : ℂ) * ((m : ℂ) + x))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖q ^ ((α : ℂ) * ((m : ℂ) + x))‖ + 1 := by rw [norm_one]
    _ ≤ max 1 ‖q ^ ((α : ℂ) * x)‖ + 1 := add_le_add_left h1 1

end QInt

section GeneratingFunctionAndDefs

/-- Generating function of the weighted $q$-Genocchi polynomials:
$\widetilde{T}_q^{(\alpha)}(x, t) = [2 : q] t \sum_{m=0}^\infty (-1)^m q^m
e^{t [m + x : q^\alpha]}$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiGenFun (q : ℂ) (α : ℕ) (x t : ℂ) : ℂ :=
  qInt q 2 * t * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q α (m + x))

/-- Unfolding of `weightedQGenocchiGenFun`. -/
theorem weightedQGenocchiGenFun_def (q : ℂ) (α : ℕ) (x t : ℂ) :
    weightedQGenocchiGenFun q α x t =
      qInt q 2 * t *
        ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q α (m + x)) := by rfl

/-- Weighted $q$-Genocchi polynomials $\widetilde{G}_{n,q}(x \mid \alpha)$, defined by
$\widetilde{G}_{0,q}(x \mid \alpha) = 0$ and
$\widetilde{G}_{n+1,q}(x \mid \alpha) = (n + 1)[2 : q] \sum_{m=0}^\infty (-1)^m q^m
[m + x : q^\alpha]^n$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiPoly (q : ℂ) (α : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, x =>
    ((n + 1 : ℕ) : ℂ) * qInt q 2 *
      ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n

/-- Structural unfolding of `weightedQGenocchiPoly`. -/
theorem weightedQGenocchiPoly_def (q : ℂ) (α n : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α n x =
      match n with
      | 0 => 0
      | n + 1 =>
        ((n + 1 : ℕ) : ℂ) * qInt q 2 *
          ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n := by
  cases n <;> rfl

/-- Structural unfolding of `weightedQGenocchiPoly` at $n = 0$. -/
@[simp, grind =] theorem weightedQGenocchiPoly_zero (q : ℂ) (α : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α 0 x = 0 := by rfl

/-- Structural unfolding of `weightedQGenocchiPoly` at $n + 1$. -/
@[grind =] theorem weightedQGenocchiPoly_succ (q : ℂ) (α n : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α (n + 1) x =
      ((n + 1 : ℕ) : ℂ) * qInt q 2 *
        ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n := by rfl

/-- Weighted $q$-Genocchi numbers $\widetilde{G}_{n,q}(\alpha) =
\widetilde{G}_{n,q}(0 \mid \alpha)$. -/
@[nolint defsWithUnderscore]
noncomputable def weightedQGenocchiNum (q : ℂ) (α n : ℕ) : ℂ :=
  weightedQGenocchiPoly q α n 0

/-- Unfolding of `weightedQGenocchiNum`. -/
theorem weightedQGenocchiNum_def (q : ℂ) (α n : ℕ) :
    weightedQGenocchiNum q α n = weightedQGenocchiPoly q α n 0 := by rfl

/-- Base case $\widetilde{G}_{0,q}(\alpha) = 0$. -/
@[simp, grind =] theorem weightedQGenocchiNum_zero (q : ℂ) (α : ℕ) :
    weightedQGenocchiNum q α 0 = 0 := by rfl

/-- Divided form of the $(n + 1)$-st weighted $q$-Genocchi polynomial:
$\widetilde{G}_{n+1,q}(x \mid \alpha) / (n + 1) = [2 : q] \sum_{m=0}^\infty (-1)^m q^m
[m + x : q^\alpha]^n$. -/
theorem weightedQGenocchiPoly_succ_div (q : ℂ) (α n : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α (n + 1) x / ((n + 1 : ℕ) : ℂ) =
      qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n := by
  rw [weightedQGenocchiPoly_succ]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [mul_assoc, mul_div_cancel_left₀ _ hn]

/-- Divided form of the $(n + 1)$-st weighted $q$-Genocchi number:
$\widetilde{G}_{n+1,q}(\alpha) / (n + 1) = [2 : q] \sum_{m=0}^\infty (-1)^m q^m
[m : q^\alpha]^n$. -/
theorem weightedQGenocchiNum_succ_div (q : ℂ) (α n : ℕ) :
    weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) =
      qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ n := by
  simpa [weightedQGenocchiNum_def] using weightedQGenocchiPoly_succ_div q α n 0

/-- Evaluation $\widetilde{G}_{1,q}(x \mid \alpha) = 1$ for $\|q\| < 1$, $\alpha \in \mathbb{N}$,
and $x \in \mathbb{C}$. -/
@[simp, grind =] theorem weightedQGenocchiPoly_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α 1 x = 1 := by
  rw [weightedQGenocchiPoly_succ]
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, pow_zero, mul_one, qInt_two]
  have hgeom : ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m = (1 + q)⁻¹ := by
    have hq' : ‖-q‖ < 1 := by simpa [norm_neg] using hq
    have heq : (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m) = fun m : ℕ ↦ (-q) ^ m := by
      ext m; rw [← mul_pow, neg_one_mul]
    rw [heq, tsum_geometric_of_norm_lt_one hq', sub_neg_eq_add]
  rw [hgeom]
  have h1q : (1 : ℂ) + q ≠ 0 := by
    simpa [pow_one] using one_add_pow_ne_zero_of_norm_lt_one hq one_ne_zero
  exact mul_inv_cancel₀ h1q

/-- Evaluation $\widetilde{G}_{1,q}(\alpha) = 1$ for $\|q\| < 1$ and $\alpha \in \mathbb{N}$. -/
@[simp, grind =] theorem weightedQGenocchiNum_one {q : ℂ} (hq : ‖q‖ < 1) (α : ℕ) :
    weightedQGenocchiNum q α 1 = 1 :=
  weightedQGenocchiPoly_one hq α 0

/-- Absolute summability of the defining series of $\widetilde{G}_{n+1,q}(x \mid \alpha)$ for all
$\|q\| < 1$, $\alpha, n \in \mathbb{N}$, and $x \in \mathbb{C}$. -/
theorem summable_weightedQGenocchiTerm {q : ℂ} (hq : ‖q‖ < 1) (α n : ℕ) (x : ℂ) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n) := by
  by_cases hα : α = 0
  · subst hα
    simp only [weightedQInt_zero_left]
    have hdom : Summable (fun m : ℕ ↦ ((m : ℝ) + ‖x‖) ^ n * ‖q‖ ^ m) := by
      have hbin : (fun m : ℕ ↦ ((m : ℝ) + ‖x‖) ^ n * ‖q‖ ^ m) =
          fun m : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) * ‖x‖ ^ (n - j)) * ((m : ℝ) ^ j * ‖q‖ ^ m) := by
        ext m
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hbin]
      refine summable_sum fun j _ ↦ Summable.mul_left _ ?_
      have hq' : ‖‖q‖‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
      exact summable_pow_mul_geometric_of_norm_lt_one j hq'
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) m)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le (m : ℂ) x).trans_eq (by rw [Complex.norm_natCast])) n
  · set M : ℝ := (max 1 ‖q ^ ((α : ℂ) * x)‖ + 1) / ‖q ^ α - 1‖
    have hdom : Summable (fun m : ℕ ↦ M ^ n * ‖q‖ ^ m) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (M ^ n)
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
      mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_weightedQInt_nat_add_le hq hα x m) n)
      (pow_nonneg (norm_nonneg q) m)

/-- Absolute summability of the defining series of $\widetilde{T}_q^{(\alpha)}(x, t)$ for all
$\|q\| < 1$, $\alpha \neq 0$, and $x, t \in \mathbb{C}$. -/
theorem summable_weightedQGenocchiGenFunTerm {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0)
    (x t : ℂ) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q α (m + x))) := by
  set M : ℝ := (max 1 ‖q ^ ((α : ℂ) * x)‖ + 1) / ‖q ^ α - 1‖
  have hdom : Summable (fun m : ℕ ↦ Real.exp (‖t‖ * M) * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (Real.exp (‖t‖ * M))
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, mul_comm,
    Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) m)
  refine Real.exp_le_exp.mpr ?_
  calc (t * weightedQInt q α ((m : ℂ) + x)).re
      ≤ ‖t * weightedQInt q α ((m : ℂ) + x)‖ := Complex.re_le_norm _
    _ = ‖t‖ * ‖weightedQInt q α ((m : ℂ) + x)‖ := norm_mul _ _
    _ ≤ ‖t‖ * M :=
        mul_le_mul_of_nonneg_left (norm_weightedQInt_nat_add_le hq hα x m) (norm_nonneg t)

/-- Absolute summability of the defining series of $\widetilde{T}_q^{(0)}(x, t)$ when
$\|q\| \exp(\|t\|) < 1$. -/
theorem summable_weightedQGenocchiGenFunTerm_zero_weight {q t : ℂ} (hqt : ‖q‖ * Real.exp ‖t‖ < 1)
    (x : ℂ) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q 0 (m + x))) := by
  have hnonneg : 0 ≤ ‖q‖ * Real.exp ‖t‖ := mul_nonneg (norm_nonneg q) (Real.exp_pos _).le
  have hdom : Summable (fun m : ℕ ↦ Real.exp (‖t‖ * ‖x‖) * (‖q‖ * Real.exp ‖t‖) ^ m) :=
    (summable_geometric_of_lt_one hnonneg hqt).mul_left (Real.exp (‖t‖ * ‖x‖))
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  simp only [weightedQInt_zero_left]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Complex.norm_exp, mul_pow, ← mul_assoc, mul_comm (Real.exp (‖t‖ * ‖x‖)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg q) m)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc (t * ((m : ℂ) + x)).re
      ≤ ‖t * ((m : ℂ) + x)‖ := Complex.re_le_norm _
    _ = ‖t‖ * ‖(m : ℂ) + x‖ := norm_mul _ _
    _ ≤ ‖t‖ * ((m : ℝ) + ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
        exact (norm_add_le (m : ℂ) x).trans_eq (by rw [Complex.norm_natCast])
    _ = ‖t‖ * ‖x‖ + (m : ℝ) * ‖t‖ := by ring

/-- Helper: double-series Fubini justification for the generating function of weighted $q$-Genocchi
polynomials. -/
private lemma hasSum_weightedQGenocchi_of_double_summable {q : ℂ} {α : ℕ} {x t : ℂ}
    (hprod : Summable (fun p : ℕ × ℕ ↦
      ‖(-1 : ℂ) ^ p.1 * q ^ p.1 *
        ((t * weightedQInt q α (p.1 + x)) ^ p.2 / (p.2.factorial : ℂ))‖)) :
    HasSum (fun n : ℕ ↦ weightedQGenocchiPoly q α n x * (t ^ n / (n.factorial : ℂ)))
      (weightedQGenocchiGenFun q α x t) := by
  let F : ℕ → ℕ → ℂ := fun m n ↦
    (-1 : ℂ) ^ m * q ^ m * ((t * weightedQInt q α (m + x)) ^ n / (n.factorial : ℂ))
  have hF : Summable (Function.uncurry F) := hprod.of_norm
  have hFm : ∀ m : ℕ, Summable (F m) := fun m ↦
    ((NormedSpace.expSeries_div_summable (t * weightedQInt q α (m + x))).mul_left _)
  have hFn : ∀ n : ℕ, Summable (fun m : ℕ ↦ F m n) := fun n ↦
    (hF.prod_symm).prod_factor n
  have hcomm : ∑' m : ℕ, ∑' n : ℕ, F m n = ∑' n : ℕ, ∑' m : ℕ, F m n :=
    (hF.tsum_comm' hFm hFn).symm
  have hexp : ∀ m : ℕ, ∑' n : ℕ, F m n =
      (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q α (m + x)) := by
    intro m
    rw [tsum_mul_left]
    have hsum := NormedSpace.expSeries_div_hasSum_exp (t * weightedQInt q α (m + x))
    rw [hsum.tsum_eq, ← Complex.exp_eq_exp_ℂ]
  have houter : Summable (fun n : ℕ ↦ ∑' m : ℕ, F m n) := hF.prod_symm.prod
  have hhas_shift :
      HasSum (fun n : ℕ ↦ qInt q 2 * t * ∑' m : ℕ, F m n) (weightedQGenocchiGenFun q α x t) := by
    rw [weightedQGenocchiGenFun_def, ← tsum_congr hexp, hcomm]
    exact houter.hasSum.mul_left (qInt q 2 * t)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, weightedQGenocchiPoly_zero, zero_mul, sub_zero]
  refine hhas_shift.congr_fun fun n ↦ ?_
  rw [weightedQGenocchiPoly_succ]
  have hterm : (fun m : ℕ ↦ F m n) =
      fun m : ℕ ↦ (t ^ n / (n.factorial : ℂ)) *
        ((-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n) := by
    ext m
    simp only [F, mul_pow]
    ring
  rw [hterm, tsum_mul_left]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hn]

/-- Exponential generating function expansion of weighted $q$-Genocchi polynomials: for all
$\|q\| < 1$, $\alpha \neq 0$, and $x, t \in \mathbb{C}$,
$\sum_{n=0}^\infty \widetilde{G}_{n,q}(x \mid \alpha) \frac{t^n}{n!} =
\widetilde{T}_q^{(\alpha)}(x, t)$. -/
theorem hasSum_weightedQGenocchiPoly_genFun {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0)
    (x t : ℂ) :
    HasSum (fun n : ℕ ↦ weightedQGenocchiPoly q α n x * (t ^ n / (n.factorial : ℂ)))
      (weightedQGenocchiGenFun q α x t) := by
  refine hasSum_weightedQGenocchi_of_double_summable ?_
  set M : ℝ := (max 1 ‖q ^ ((α : ℂ) * x)‖ + 1) / ‖q ^ α - 1‖
  have hM : 0 ≤ M := by
    refine div_nonneg ?_ (norm_nonneg _)
    linarith [le_max_left (1 : ℝ) ‖q ^ ((α : ℂ) * x)‖]
  have hmaj : Summable (fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ((‖t‖ * M) ^ p.2 / (p.2.factorial : ℝ))) := by
    rw [summable_prod_of_nonneg]
    · constructor
      · intro m
        exact (Real.summable_pow_div_factorial (‖t‖ * M)).mul_left (‖q‖ ^ m)
      · have htsum : (fun m : ℕ ↦ ∑' n : ℕ, ‖q‖ ^ m * ((‖t‖ * M) ^ n / (n.factorial : ℝ))) =
            fun m : ℕ ↦ ‖q‖ ^ m * Real.exp (‖t‖ * M) := by
          ext m
          rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (‖t‖ * M)).tsum_eq,
            ← Real.exp_eq_exp_ℝ]
        rw [htsum]
        exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right _
    · intro p
      exact mul_nonneg (pow_nonneg (norm_nonneg q) p.1)
        (div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg t) hM) p.2) (Nat.cast_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hmaj
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
    norm_pow, Complex.norm_natCast, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg q) p.1)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg t) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_weightedQInt_nat_add_le hq hα x p.1) (norm_nonneg t)) p.2

/-- Exponential generating function expansion at weight $\alpha = 0$, valid on the disk
$\|q\| \exp(\|t\|) < 1$. -/
theorem hasSum_weightedQGenocchiPoly_genFun_zero_weight {q t : ℂ} (hqt : ‖q‖ * Real.exp ‖t‖ < 1)
    (x : ℂ) :
    HasSum (fun n : ℕ ↦ weightedQGenocchiPoly q 0 n x * (t ^ n / (n.factorial : ℂ)))
      (weightedQGenocchiGenFun q 0 x t) := by
  refine hasSum_weightedQGenocchi_of_double_summable ?_
  have hnonneg : 0 ≤ ‖q‖ * Real.exp ‖t‖ := mul_nonneg (norm_nonneg q) (Real.exp_pos _).le
  have hmaj : Summable (fun p : ℕ × ℕ ↦
      ‖q‖ ^ p.1 * ((‖t‖ * ((p.1 : ℝ) + ‖x‖)) ^ p.2 / (p.2.factorial : ℝ))) := by
    rw [summable_prod_of_nonneg]
    · constructor
      · intro m
        exact (Real.summable_pow_div_factorial (‖t‖ * ((m : ℝ) + ‖x‖))).mul_left (‖q‖ ^ m)
      · have htsum : (fun m : ℕ ↦
            ∑' n : ℕ, ‖q‖ ^ m * ((‖t‖ * ((m : ℝ) + ‖x‖)) ^ n / (n.factorial : ℝ))) =
            fun m : ℕ ↦ Real.exp (‖t‖ * ‖x‖) * (‖q‖ * Real.exp ‖t‖) ^ m := by
          ext m
          rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (‖t‖ * ((m : ℝ) + ‖x‖))).tsum_eq,
            ← Real.exp_eq_exp_ℝ, mul_add, Real.exp_add, Real.exp_mul, mul_pow,
            Real.rpow_natCast]
          ring
        rw [htsum]
        exact (summable_geometric_of_lt_one hnonneg hqt).mul_left _
    · intro p
      exact mul_nonneg (pow_nonneg (norm_nonneg q) p.1)
        (div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg t) (by positivity)) p.2)
          (Nat.cast_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hmaj
  simp only [weightedQInt_zero_left]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
    norm_pow, Complex.norm_natCast, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg q) p.1)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg t) (norm_nonneg _)) ?_ p.2
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg t)
  exact (norm_add_le (p.1 : ℂ) x).trans_eq (by rw [Complex.norm_natCast])

/-- Helper: if a power series $\sum_{n=0}^\infty c_n t^n$ sums to $0$ on an open ball
$\|t\| < r$ ($r > 0$), then every coefficient $c_n$ vanishes. -/
private lemma eq_zero_of_hasSum_pow_eq_zero {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℂ, ‖t‖ < r → HasSum (fun n : ℕ ↦ c n * t ^ n) 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    have hshift : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r →
        HasSum (fun m : ℕ ↦ c (m + k) * t ^ m) 0 := by
      intro t ht htr
      have hkt := h t htr
      rw [← hasSum_nat_add_iff' k] at hkt
      have hfin : ∑ i ∈ Finset.range k, c i * t ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hfin, sub_zero] at hkt
      have hdiv := hkt.mul_right (t ^ k)⁻¹
      rw [zero_mul] at hdiv
      refine hdiv.congr_fun fun m ↦ ?_
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k ht), mul_one]
    -- Fix a radius ρ ∈ (0, r) to dominate the tail uniformly for ‖t‖ ≤ ρ/2.
    set ρ : ℝ := r / 2
    have hρpos : 0 < ρ := half_pos hr
    have hρlt : ρ < r := half_lt_self hr
    have hsumm : Summable (fun m : ℕ ↦ c (m + k) * (ρ : ℂ) ^ m) :=
      (hshift (ρ : ℂ) (Complex.ofReal_ne_zero.mpr hρpos.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hρpos.le]; exact hρlt)).summable
    -- Since the terms at ρ tend to 0, they are bounded by some C ≥ 0.
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, ‖c (m + k)‖ * ρ ^ m ≤ C := by
      have htend :
          Filter.Tendsto (fun m : ℕ ↦ ‖c (m + k) * (ρ : ℂ) ^ m‖) Filter.atTop (nhds 0) := by
        have h0 := hsumm.tendsto_atTop_zero.norm
        rwa [norm_zero] at h0
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
      refine ⟨max 1 (∑ m ∈ Finset.range N, ‖c (m + k) * (ρ : ℂ) ^ m‖), fun m ↦ ?_⟩
      have hnorm_eq : ‖c (m + k)‖ * ρ ^ m = ‖c (m + k) * (ρ : ℂ) ^ m‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
      rw [hnorm_eq]
      by_cases hm : m < N
      · exact le_trans
          (Finset.single_le_sum (f := fun i ↦ ‖c (i + k) * (ρ : ℂ) ^ i‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm))
          (le_max_right _ _)
      · have hlt := hN m (not_lt.mp hm)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact le_trans hlt.le (le_max_left _ _)
    have hC0 : 0 ≤ C := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hρpos.le 0)) (hC 0)
    -- For every small real s ∈ (0, ρ/2), ‖c k‖ ≤ 2 C (s / ρ).
    have hbound : ∀ s : ℝ, 0 < s → s < ρ / 2 → ‖c k‖ ≤ 2 * C * (s / ρ) := by
      intro s hspos hslt
      have hsltr : s < r := by linarith
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
      have hsum_s := hshift (s : ℂ) hs0
        (by rw [Complex.norm_real, Real.norm_of_nonneg hspos.le]; exact hsltr)
      rw [← hasSum_nat_add_iff' 1] at hsum_s
      simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, zero_sub] at hsum_s
      have hratio_lt : s / ρ < 1 / 2 := by
        rw [div_lt_iff₀ hρpos]; linarith
      have hratio_nonneg : 0 ≤ s / ρ := div_nonneg hspos.le hρpos.le
      have hratio_lt1 : s / ρ < 1 := by linarith
      have hdom : HasSum (fun m : ℕ ↦ C * (s / ρ) ^ (m + 1)) (C * (s / ρ) * (1 - s / ρ)⁻¹) := by
        have hg := (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt1).mul_left (C * (s / ρ))
        refine hg.congr_fun fun m ↦ ?_
        rw [pow_succ', mul_assoc]
      have hle_term : ∀ m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ ≤ C * (s / ρ) ^ (m + 1) := by
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hspos.le]
        have hseq : s ^ (m + 1) = ρ ^ (m + 1) * (s / ρ) ^ (m + 1) := by
          rw [← mul_pow, mul_div_cancel₀ _ hρpos.ne']
        rw [hseq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC (m + 1)) (pow_nonneg hratio_nonneg _)
      have hnorm_ck : ‖c k‖ ≤ C * (s / ρ) * (1 - s / ρ)⁻¹ := by
        have h1 : ‖-(c k)‖ = ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ := by
          rw [hsum_s.tsum_eq]
        rw [norm_neg] at h1
        rw [h1]
        calc ‖∑' m : ℕ, c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖c (m + 1 + k) * (s : ℂ) ^ (m + 1)‖ :=
              norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
                hle_term hdom.summable)
          _ ≤ ∑' m : ℕ, C * (s / ρ) ^ (m + 1) :=
              Summable.tsum_le_tsum hle_term
                (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hdom.summable)
                hdom.summable
          _ = C * (s / ρ) * (1 - s / ρ)⁻¹ := hdom.tsum_eq
      have hinv_le : (1 - s / ρ)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) zero_lt_two]
        linarith
      calc ‖c k‖ ≤ C * (s / ρ) * (1 - s / ρ)⁻¹ := hnorm_ck
        _ ≤ C * (s / ρ) * 2 := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hC0 hratio_nonneg)
        _ = 2 * C * (s / ρ) := by ring
    by_contra hck
    have hck_pos : 0 < ‖c k‖ := norm_pos_iff.mpr hck
    by_cases hCz : C = 0
    · have h0 := hbound (ρ / 4) (by linarith) (by linarith)
      rw [hCz] at h0; linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCz)
      set s : ℝ := min (ρ / 4) (‖c k‖ * ρ / (4 * C))
      have hspos : 0 < s := lt_min (by linarith) (div_pos (mul_pos hck_pos hρpos) (by linarith))
      have hslt : s < ρ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hsle : s ≤ ‖c k‖ * ρ / (4 * C) := min_le_right _ _
      have hle := hbound s hspos hslt
      have hstrict : 2 * C * (s / ρ) ≤ ‖c k‖ / 2 := by
        calc 2 * C * (s / ρ)
            ≤ 2 * C * ((‖c k‖ * ρ / (4 * C)) / ρ) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hsle hρpos.le) (by linarith)
          _ = ‖c k‖ / 2 := by field_simp [hCpos.ne', hρpos.ne']; ring
      linarith

/-- Uniqueness of the generating-function coefficients: any sequence $a : \mathbb{N} \to \mathbb{C}$
whose exponential generating series agrees with $\widetilde{T}_q^{(\alpha)}(x, t)$ on a disk
$\|t\| < r$ ($r > 0$) coincides with $\widetilde{G}_{n,q}(x \mid \alpha)$ for all $n$. -/
theorem eq_weightedQGenocchiPoly_of_hasSum_genFun {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0)
    (x : ℂ) {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℂ))) (weightedQGenocchiGenFun q α x t)) :
    ∀ n : ℕ, a n = weightedQGenocchiPoly q α n x := by
  have hdiff : ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun n : ℕ ↦
        ((a n - weightedQGenocchiPoly q α n x) / (n.factorial : ℂ)) * t ^ n) 0 := by
    intro t htr
    have h1 := ha t htr
    have h2 := hasSum_weightedQGenocchiPoly_genFun hq hα x t
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    ring
  intro n
  have h0 := eq_zero_of_hasSum_pow_eq_zero hr hdiff n
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hfac)

/-- Generating-function scaling relation: for $\|q\| < 1$, $q \neq 0$, $\alpha \in \mathbb{N}$,
and $x, t \in \mathbb{C}$,
$\widetilde{T}_q^{(\alpha)}(x, t) = q^{-\alpha x} e^{t [x : q^\alpha]}
\widetilde{T}_q^{(\alpha)}(0, t q^{\alpha x})$. -/
theorem weightedQGenocchiGenFun_eq_mul_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α : ℕ)
    (x t : ℂ) :
    weightedQGenocchiGenFun q α x t =
      q ^ (-((α : ℂ) * x)) * Complex.exp (t * weightedQInt q α x) *
        weightedQGenocchiGenFun q α 0 (t * q ^ ((α : ℂ) * x)) := by
  rw [weightedQGenocchiGenFun_def, weightedQGenocchiGenFun_def]
  have hterm :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * Complex.exp (t * weightedQInt q α (m + x))) =
      fun m : ℕ ↦ Complex.exp (t * weightedQInt q α x) *
        ((-1 : ℂ) ^ m * q ^ m *
          Complex.exp (t * q ^ ((α : ℂ) * x) * weightedQInt q α (m + 0))) := by
    ext m
    rw [add_zero, weightedQInt_add_of_norm_lt_one hq hq0 α m x, mul_add, Complex.exp_add,
      mul_assoc t (q ^ ((α : ℂ) * x))]
    ring
  rw [hterm, tsum_mul_left, Complex.cpow_neg]
  have hqpow : q ^ ((α : ℂ) * x) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0))
  field_simp [hqpow]

end GeneratingFunctionAndDefs

section ExplicitBinomialFormula

/-- Explicit binomial sum formula for weighted $q$-Genocchi polynomials: for $\|q\| < 1$,
$q \neq 0$, $\alpha \neq 0$, $n \in \mathbb{N}$, and $x \in \mathbb{C}$,
$\frac{\widetilde{G}_{n+1,q}(x \mid \alpha)}{n + 1} =
\frac{[2 : q]}{[\alpha : q]^n (1 - q)^n}
\sum_{l=0}^n \binom{n}{l} (-1)^l \frac{q^{\alpha l x}}{1 + q^{\alpha l + 1}}$. -/
theorem weightedQGenocchiPoly_succ_div_eq_binomial_sum {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {α : ℕ} (hα : α ≠ 0) (n : ℕ) (x : ℂ) :
    weightedQGenocchiPoly q α (n + 1) x / ((n + 1 : ℕ) : ℂ) =
      (qInt q 2 / ((qInt q α) ^ n * (1 - q) ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * (-1 : ℂ) ^ l *
            (q ^ ((α : ℂ) * (l : ℂ) * x) / (1 + q ^ (α * l + 1))) := by
  rw [weightedQGenocchiPoly_succ_div]
  have hq1 : q ≠ 1 := ne_one_of_norm_lt_one hq
  have hqα1 : q ^ α ≠ 1 := pow_ne_one_of_norm_lt_one hq hα
  have hden_eq : (1 - q ^ α) = qInt q α * (1 - q) := by
    rw [qInt_of_ne_one hq1, Complex.cpow_natCast]
    have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    field_simp [hqsub]
    ring
  have h1qα : (1 : ℂ) - q ^ α ≠ 0 := sub_ne_zero.mpr (Ne.symm hqα1)
  have hterm :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n) =
      fun m : ℕ ↦ ∑ l ∈ Finset.range (n + 1),
        ((1 - q ^ α) ^ n)⁻¹ *
          ((n.choose l : ℂ) * (-1 : ℂ) ^ l * q ^ ((α : ℂ) * (l : ℂ) * x) *
            (-(q ^ (α * l + 1))) ^ m) := by
    ext m
    rw [weightedQInt_of_ne_zero q hα]
    have hfrac : (q ^ ((α : ℂ) * ((m : ℂ) + x)) - 1) / (q ^ α - 1) =
        (1 - q ^ ((α : ℂ) * ((m : ℂ) + x))) / (1 - q ^ α) := by
      have hsub1 : q ^ α - 1 ≠ 0 := sub_ne_zero.mpr hqα1
      field_simp [hsub1, h1qα]
      ring
    have hnum_pow : (1 - q ^ ((α : ℂ) * ((m : ℂ) + x))) ^ n =
        ∑ l ∈ Finset.range (n + 1),
          (-q ^ ((α : ℂ) * ((m : ℂ) + x))) ^ l * (1 : ℂ) ^ (n - l) * (n.choose l : ℂ) := by
      rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
    rw [hfrac, div_pow, div_eq_inv_mul, hnum_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow_l : (-q ^ ((α : ℂ) * ((m : ℂ) + x))) ^ l =
        (-1 : ℂ) ^ l * q ^ ((α : ℂ) * (l : ℂ) * x) * (q ^ (α * l)) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_add, Complex.cpow_add _ _ hq0, mul_pow,
        ← Nat.cast_mul, Complex.cpow_natCast, ← Complex.cpow_mul_nat, ← pow_mul, ← pow_mul]
      have hexp : α * m * l = α * l * m := by ring
      have hcx : (α : ℂ) * x * (l : ℂ) = (α : ℂ) * (l : ℂ) * x := by ring
      rw [hexp, hcx]
      ring
    rw [one_pow, mul_one, hpow_l]
    have hneg_m : (-(q ^ (α * l + 1))) ^ m = (-1 : ℂ) ^ m * q ^ m * (q ^ (α * l)) ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ, mul_pow]
      ring
    rw [hneg_m]
    ring
  rw [hterm]
  have hs : ∀ l ∈ Finset.range (n + 1),
      Summable (fun m : ℕ ↦ ((1 - q ^ α) ^ n)⁻¹ *
        ((n.choose l : ℂ) * (-1 : ℂ) ^ l * q ^ ((α : ℂ) * (l : ℂ) * x) *
          (-(q ^ (α * l + 1))) ^ m)) := by
    intro l _
    have hnorm_lt : ‖-(q ^ (α * l + 1))‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hg := (hasSum_geometric_of_norm_lt_one hnorm_lt).summable
    exact (hg.mul_left _).mul_left _
  rw [Summable.tsum_finsetSum hs]
  have hsum_eval : ∀ l ∈ Finset.range (n + 1),
      ∑' m : ℕ, ((1 - q ^ α) ^ n)⁻¹ *
        ((n.choose l : ℂ) * (-1 : ℂ) ^ l * q ^ ((α : ℂ) * (l : ℂ) * x) *
          (-(q ^ (α * l + 1))) ^ m) =
      ((1 - q ^ α) ^ n)⁻¹ *
        ((n.choose l : ℂ) * (-1 : ℂ) ^ l *
          (q ^ ((α : ℂ) * (l : ℂ) * x) / (1 + q ^ (α * l + 1)))) := by
    intro l _
    have hnorm_lt : ‖-(q ^ (α * l + 1))‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt, sub_neg_eq_add,
      div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl hsum_eval, ← Finset.mul_sum, hden_eq, mul_pow, div_eq_mul_inv]
  ring

/-- Explicit binomial sum formula for weighted $q$-Genocchi numbers ($x = 0$), valid for all
$\|q\| < 1$ and $\alpha \neq 0$ (including $q = 0$). -/
theorem weightedQGenocchiNum_succ_div_eq_binomial_sum {q : ℂ} (hq : ‖q‖ < 1) {α : ℕ} (hα : α ≠ 0)
    (n : ℕ) :
    weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) =
      (qInt q 2 / ((qInt q α) ^ n * (1 - q) ^ n)) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * (-1 : ℂ) ^ l * (1 / (1 + q ^ (α * l + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [weightedQGenocchiNum_succ_div]
    have hqInt0 : qInt (0 : ℂ) α = 1 := by
      rw [qInt_of_ne_one (zero_ne_one : (0 : ℂ) ≠ 1), Complex.cpow_natCast, zero_pow hα]
      norm_num
    have h1 : (fun m : ℕ ↦ (-1 : ℂ) ^ m * (0 : ℂ) ^ m * (weightedQInt 0 α m) ^ n) =
        fun m : ℕ ↦ if m = 0 then (0 : ℂ) ^ n else 0 := by
      ext m
      cases m with
      | zero => simp
      | succ m => simp
    rw [h1, tsum_ite_eq, qInt_two, add_zero, one_mul, hqInt0, one_pow, sub_zero, one_pow,
      mul_one, div_one, one_mul]
    have hsum : ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℂ) * (-1 : ℂ) ^ l * (1 / (1 + (0 : ℂ) ^ (α * l + 1))) =
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ) * (-1 : ℂ) ^ l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [zero_pow (Nat.succ_ne_zero _), add_zero, div_one, mul_one]
    rw [hsum]
    cases n with
    | zero => simp
    | succ n =>
      have hbin := add_pow (-1 : ℂ) (1 : ℂ) (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hbin
      rw [zero_pow (Nat.succ_ne_zero n)]
      trans ∑ l ∈ Finset.range (n + 1 + 1), (-1 : ℂ) ^ l * ((n + 1).choose l : ℂ)
      · exact hbin
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
  · simpa [weightedQGenocchiNum_def, mul_zero, Complex.cpow_zero] using
      weightedQGenocchiPoly_succ_div_eq_binomial_sum hq hq0 hα n 0

/-- Closed-form evaluation $\widetilde{G}_{2,q}(1) = -2q / (1 + q^2)$ for $\|q\| < 1$. -/
theorem weightedQGenocchiNum_two_alpha_one {q : ℂ} (hq : ‖q‖ < 1) :
    weightedQGenocchiNum q 1 2 = -2 * q / (1 + q ^ 2) := by
  have h := weightedQGenocchiNum_succ_div_eq_binomial_sum hq one_ne_zero 1
  simp only [pow_one, qInt_two, qInt_one, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    pow_zero, mul_one, one_div] at h
  have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_one_of_norm_lt_one hq))
  have h1qp : (1 : ℂ) + q ≠ 0 := by
    simpa [pow_one] using one_add_pow_ne_zero_of_norm_lt_one hq one_ne_zero
  have h1q2 : (1 : ℂ) + q ^ 2 ≠ 0 := one_add_pow_ne_zero_of_norm_lt_one hq (by decide)
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  change weightedQGenocchiNum q 1 2 / (2 : ℂ) = _ at h
  rw [div_eq_iff h2] at h
  rw [h]
  field_simp [h1q, h1qp, h1q2]
  ring

/-- Concrete witness at $q = 1/2$, $\alpha = 1$: $\widetilde{G}_{1, 1/2}(1) = 1$. -/
theorem weightedQGenocchiNum_half_one_one :
    weightedQGenocchiNum (1 / 2 : ℂ) 1 1 = 1 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact weightedQGenocchiNum_one hq 1

/-- Concrete witness at $q = 1/2$, $\alpha = 1$: $\widetilde{G}_{2, 1/2}(1) = -4 / 5$. -/
theorem weightedQGenocchiNum_half_one_two :
    weightedQGenocchiNum (1 / 2 : ℂ) 1 2 = -4 / 5 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [weightedQGenocchiNum_two_alpha_one hq]
  norm_num

/-- Concrete witness at $q = 1/2$, $\alpha = 1$: $\widetilde{G}_{3, 1/2}(1) = -4 / 5$. -/
theorem weightedQGenocchiNum_half_one_three :
    weightedQGenocchiNum (1 / 2 : ℂ) 1 3 = -4 / 5 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h := weightedQGenocchiNum_succ_div_eq_binomial_sum hq one_ne_zero 2
  simp only [qInt_two, Nat.cast_one, qInt_one, one_pow, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  change weightedQGenocchiNum (1 / 2 : ℂ) 1 3 / (3 : ℂ) = _ at h
  rw [div_eq_iff h3] at h
  rw [h]
  norm_num

/-- Concrete exponential-generating-series coefficient at $q = 1/2$, $\alpha = 1$, $n = 3$:
$\widetilde{G}_{3, 1/2}(1) / 3! = -2 / 15$. -/
theorem weightedQGenocchiNum_half_one_three_div_factorial :
    weightedQGenocchiNum (1 / 2 : ℂ) 1 3 / ((Nat.factorial 3 : ℕ) : ℂ) = -2 / 15 := by
  rw [weightedQGenocchiNum_half_one_three]
  norm_num

end ExplicitBinomialFormula

section AdditionAndBinomialExpansion

/-- Addition / binomial expansion theorem for weighted $q$-Genocchi polynomials: for $\|q\| < 1$,
$q \neq 0$, $\alpha, n \in \mathbb{N}$, and $x \in \mathbb{C}$,
$\widetilde{G}_{n,q}(x \mid \alpha) = q^{-\alpha x} \sum_{k=0}^n \binom{n}{k} q^{\alpha k x}
\widetilde{G}_{k,q}(\alpha) [x : q^\alpha]^{n - k}$. -/
theorem weightedQGenocchiPoly_eq_sum_choose {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α n : ℕ)
    (x : ℂ) :
    weightedQGenocchiPoly q α n x =
      q ^ (-((α : ℂ) * x)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * q ^ ((α : ℂ) * (k : ℂ) * x) *
            weightedQGenocchiNum q α k * (weightedQInt q α x) ^ (n - k) := by
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [weightedQGenocchiPoly_succ]
    have hterm :
        (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α (m + x)) ^ n) =
        fun m : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℂ) * (q ^ ((α : ℂ) * x)) ^ j * (weightedQInt q α x) ^ (n - j)) *
            ((-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ j) := by
      ext m
      rw [weightedQInt_add_of_norm_lt_one hq hq0 α m x, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hterm]
    have hs : ∀ j ∈ Finset.range (n + 1),
        Summable (fun m : ℕ ↦
          ((n.choose j : ℂ) * (q ^ ((α : ℂ) * x)) ^ j * (weightedQInt q α x) ^ (n - j)) *
            ((-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ j)) := by
      intro j _
      exact (summable_weightedQGenocchiTerm hq α j 0).congr (fun m ↦ by simp) |>.mul_left _
    rw [Summable.tsum_finsetSum hs, Finset.mul_sum]
    -- Peel off k = 0 on the RHS (where weightedQGenocchiNum q α 0 = 0) and reindex k = j + 1.
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [weightedQGenocchiNum_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left]
    have hnum : qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ j =
        weightedQGenocchiNum q α (j + 1) / ((j + 1 : ℕ) : ℂ) := by
      rw [weightedQGenocchiNum_succ_div]
    have hbinom : ((n + 1 : ℕ) : ℂ) * (n.choose j : ℂ) =
        ((n + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    have hqexp : q ^ (-((α : ℂ) * x)) * q ^ ((α : ℂ) * ((j + 1 : ℕ) : ℂ) * x) =
        (q ^ ((α : ℂ) * x)) ^ j := by
      rw [← Complex.cpow_add _ _ hq0, ← Complex.cpow_mul_nat]
      congr 1
      push_cast
      ring
    have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
    rw [hsub, ← hqexp]
    calc ((n + 1 : ℕ) : ℂ) * qInt q 2 *
            ((n.choose j : ℂ) * (q ^ (-((α : ℂ) * x)) * q ^ ((α : ℂ) * ((j + 1 : ℕ) : ℂ) * x)) *
              (weightedQInt q α x) ^ (n - j) *
              ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ j)
        = (((n + 1 : ℕ) : ℂ) * (n.choose j : ℂ)) *
            (q ^ (-((α : ℂ) * x)) * q ^ ((α : ℂ) * ((j + 1 : ℕ) : ℂ) * x)) *
            (weightedQInt q α x) ^ (n - j) *
            (qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ j) := by ring
      _ = (((n + 1).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ)) *
            (q ^ (-((α : ℂ) * x)) * q ^ ((α : ℂ) * ((j + 1 : ℕ) : ℂ) * x)) *
            (weightedQInt q α x) ^ (n - j) *
            (weightedQGenocchiNum q α (j + 1) / ((j + 1 : ℕ) : ℂ)) := by rw [hbinom, hnum]
      _ = q ^ (-((α : ℂ) * x)) *
            (((n + 1).choose (j + 1) : ℂ) * q ^ ((α : ℂ) * ((j + 1 : ℕ) : ℂ) * x) *
              weightedQGenocchiNum q α (j + 1) * (weightedQInt q α x) ^ (n - j)) := by
          field_simp [hj1]

/-- Natural-number specialization of the binomial expansion theorem: for $\|q\| < 1$, $q \neq 0$,
and $\alpha, n, m \in \mathbb{N}$,
$\widetilde{G}_{n,q}(m \mid \alpha) = (q^{\alpha m})^{-1} \sum_{k=0}^n \binom{n}{k}
q^{\alpha k m} \widetilde{G}_{k,q}(\alpha) [m : q^\alpha]^{n - k}$. -/
theorem weightedQGenocchiPoly_natCast_eq_sum_choose {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (α n m : ℕ) :
    weightedQGenocchiPoly q α n (m : ℂ) =
      (q ^ (α * m))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * q ^ (α * k * m) *
            weightedQGenocchiNum q α k * (weightedQInt q α m) ^ (n - k) := by
  rw [weightedQGenocchiPoly_eq_sum_choose hq hq0 α n (m : ℂ), Complex.cpow_neg,
    ← Nat.cast_mul, Complex.cpow_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : ((α : ℂ) * (k : ℂ) * (m : ℂ)) = ((α * k * m : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_natCast]

end AdditionAndBinomialExpansion

section AlternatingPowerSums

/-- Telescoping alternating $q$-power sum identity for weighted $q$-Genocchi polynomials and
numbers: for all $\|q\| < 1$ and $\alpha, n, k \in \mathbb{N}$,
$\frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} - (-1)^k q^k
\frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n + 1} =
[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$. -/
theorem weightedQGenocchi_alternating_sum {q : ℂ} (hq : ‖q‖ < 1) (α n k : ℕ) :
    weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) -
      (-1 : ℂ) ^ k * q ^ k * (weightedQGenocchiPoly q α (n + 1) k / ((n + 1 : ℕ) : ℂ)) =
      qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n := by
  rw [weightedQGenocchiNum_succ_div, weightedQGenocchiPoly_succ_div]
  have hsum : Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ n) := by
    simpa only [add_zero] using summable_weightedQGenocchiTerm hq α n 0
  have hsplit := hsum.sum_add_tsum_nat_add k
  have hshift :
      (-1 : ℂ) ^ k * q ^ k *
        ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α ((m : ℂ) + (k : ℂ))) ^ n =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + k) * q ^ (m + k) * (weightedQInt q α ((m + k : ℕ) : ℂ)) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_add, pow_add, Nat.cast_add]
    ring
  calc qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ n -
        (-1 : ℂ) ^ k * q ^ k *
          (qInt q 2 * ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α ((m : ℂ) + (k : ℂ))) ^ n)
      = qInt q 2 *
          ((∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ n) -
            (-1 : ℂ) ^ k * q ^ k *
              ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α ((m : ℂ) + (k : ℂ))) ^ n) := by
        ring
    _ = qInt q 2 *
          ((∑' m : ℕ, (-1 : ℂ) ^ m * q ^ m * (weightedQInt q α m) ^ n) -
            ∑' m : ℕ, (-1 : ℂ) ^ (m + k) * q ^ (m + k) *
              (weightedQInt q α ((m + k : ℕ) : ℂ)) ^ n) := by rw [hshift]
    _ = qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n := by
        rw [← hsplit, add_sub_cancel_right]

/-- Alternating $q$-power sum identity for even $k \in \mathbb{N}$: for $\|q\| < 1$,
$q^k \frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n + 1} -
\frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} =
-[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$. -/
theorem weightedQGenocchi_alternating_sum_even {q : ℂ} (hq : ‖q‖ < 1) (α n k : ℕ) (hk : Even k) :
    q ^ k * (weightedQGenocchiPoly q α (n + 1) k / ((n + 1 : ℕ) : ℂ)) -
      weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) =
      -(qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n) := by
  have h := weightedQGenocchi_alternating_sum hq α n k
  rw [hk.neg_one_pow, one_mul] at h
  rw [← h]
  ring

/-- Alternating $q$-power sum identity for odd $k \in \mathbb{N}$: for $\|q\| < 1$,
$q^k \frac{\widetilde{G}_{n+1,q}(k \mid \alpha)}{n + 1} +
\frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} =
[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n$. -/
theorem weightedQGenocchi_alternating_sum_odd {q : ℂ} (hq : ‖q‖ < 1) (α n k : ℕ) (hk : Odd k) :
    q ^ k * (weightedQGenocchiPoly q α (n + 1) k / ((n + 1 : ℕ) : ℂ)) +
      weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ) =
      qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n := by
  have h := weightedQGenocchi_alternating_sum hq α n k
  rw [hk.neg_one_pow, neg_one_mul, neg_mul, sub_neg_eq_add, add_comm] at h
  exact h

/-- Helper: concrete evaluation of $\widetilde{G}_{2, 1/2}(2 \mid 1)$ via the binomial expansion
formula. -/
private lemma weightedQGenocchiPoly_half_one_two_at_two :
    weightedQGenocchiPoly (1 / 2 : ℂ) 1 2 2 = 14 / 5 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h := weightedQGenocchiPoly_natCast_eq_sum_choose hq hq0 1 2 2
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weightedQGenocchiNum_zero, weightedQGenocchiNum_half_one_one,
    weightedQGenocchiNum_half_one_two, weightedQInt_of_ne_zero _ one_ne_zero] at h
  rw [h]
  norm_num

/-- Helper: concrete evaluation of $\widetilde{G}_{2, 1/2}(3 \mid 1)$ via the binomial expansion
formula. -/
private lemma weightedQGenocchiPoly_half_one_two_at_three :
    weightedQGenocchiPoly (1 / 2 : ℂ) 1 2 3 = 17 / 5 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h := weightedQGenocchiPoly_natCast_eq_sum_choose hq hq0 1 2 3
  simp only [Nat.cast_ofNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weightedQGenocchiNum_zero, weightedQGenocchiNum_half_one_one,
    weightedQGenocchiNum_half_one_two, weightedQInt_of_ne_zero _ one_ne_zero] at h
  rw [h]
  norm_num

/-- Counterexample showing that replacing the repaired alternating sum for even $k$ by the printed
RHS $[2 : q] \sum_{l=0}^{k-1} (-1)^l q^{k-l-1} [l : q^\alpha]^n$ fails at $q = 1/2$, $\alpha = 1$,
$n = 1$, $k = 2$ (where the LHS equals $3/4$ and the printed RHS equals $-3/2$). -/
theorem printed_eq6_counterexample :
    (1 / 2 : ℂ) ^ 2 * (weightedQGenocchiPoly (1 / 2 : ℂ) 1 2 2 / 2) -
      weightedQGenocchiNum (1 / 2 : ℂ) 1 2 / 2 ≠
      qInt (1 / 2 : ℂ) 2 *
        ∑ l ∈ Finset.range 2, (-1 : ℂ) ^ l * (1 / 2 : ℂ) ^ (2 - l - 1) *
          (weightedQInt (1 / 2 : ℂ) 1 l) ^ 1 := by
  rw [weightedQGenocchiPoly_half_one_two_at_two, weightedQGenocchiNum_half_one_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qInt_two,
    weightedQInt_of_ne_zero _ one_ne_zero]
  norm_num

/-- Counterexample showing that replacing $q^l$ by $q^{k-l-1}$ in the odd-$k$ alternating sum
identity fails at $q = 1/2$, $\alpha = 1$, $n = 1$, $k = 3$ (where the LHS equals $-3/16$ and the
printed RHS equals $3/2$). -/
theorem printed_eq7_counterexample :
    (1 / 2 : ℂ) ^ 3 * (weightedQGenocchiPoly (1 / 2 : ℂ) 1 2 3 / 2) +
      weightedQGenocchiNum (1 / 2 : ℂ) 1 2 / 2 ≠
      qInt (1 / 2 : ℂ) 2 *
        ∑ l ∈ Finset.range 3, (-1 : ℂ) ^ l * (1 / 2 : ℂ) ^ (3 - l - 1) *
          (weightedQInt (1 / 2 : ℂ) 1 l) ^ 1 := by
  rw [weightedQGenocchiPoly_half_one_two_at_three, weightedQGenocchiNum_half_one_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qInt_two,
    weightedQInt_of_ne_zero _ one_ne_zero]
  norm_num

/-- Expanded alternating $q$-power sum identity for even $k \in \mathbb{N}$: for $\|q\| < 1$ and
$q \neq 0$,
$-[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n =
(q^{k + \alpha k n} - 1) \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} +
q^k (q^{\alpha k})^{-1} \sum_{j=0}^n \frac{1}{n + 1} \binom{n + 1}{j} q^{\alpha j k}
\widetilde{G}_{j,q}(\alpha) [k : q^\alpha]^{n + 1 - j}$. -/
theorem weightedQGenocchi_expanded_sum_even {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α n k : ℕ)
    (hk : Even k) :
    -(qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n) =
      (q ^ (k + α * k * n) - 1) * (weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)) +
        q ^ k * (q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by
  rw [← weightedQGenocchi_alternating_sum_even hq α n k hk,
    weightedQGenocchiPoly_natCast_eq_sum_choose hq hq0 α (n + 1) k, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  have hqαk : q ^ (α * k) ≠ 0 := pow_ne_zero (α * k) hq0
  have hpow_top : q ^ k * (q ^ (α * k))⁻¹ * q ^ (α * (n + 1) * k) = q ^ (k + α * k * n) := by
    have hmul : α * (n + 1) * k = α * k + α * k * n := by ring
    rw [hmul, pow_add, pow_add]
    field_simp [hqαk]
  have hsum_div :
      (∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℂ) * q ^ (α * j * k) * weightedQGenocchiNum q α j *
          (weightedQInt q α k) ^ (n + 1 - j)) / ((n + 1 : ℕ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1),
        (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
          weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [mul_add, add_div, mul_div_assoc, mul_div_assoc, hsum_div, mul_add]
  calc q ^ k * ((q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j)) +
        q ^ k * ((q ^ (α * k))⁻¹ *
          (q ^ (α * (n + 1) * k) * weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ))) -
        weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)
      = (q ^ k * (q ^ (α * k))⁻¹ * q ^ (α * (n + 1) * k) - 1) *
          (weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)) +
        q ^ k * (q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by ring
    _ = _ := by rw [hpow_top]

/-- Expanded alternating $q$-power sum identity for odd $k \in \mathbb{N}$: for $\|q\| < 1$ and
$q \neq 0$,
$[2 : q] \sum_{l=0}^{k-1} (-1)^l q^l [l : q^\alpha]^n =
(q^{k + \alpha k n} + 1) \frac{\widetilde{G}_{n+1,q}(\alpha)}{n + 1} +
q^k (q^{\alpha k})^{-1} \sum_{j=0}^n \frac{1}{n + 1} \binom{n + 1}{j} q^{\alpha j k}
\widetilde{G}_{j,q}(\alpha) [k : q^\alpha]^{n + 1 - j}$. -/
theorem weightedQGenocchi_expanded_sum_odd {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (α n k : ℕ)
    (hk : Odd k) :
    qInt q 2 * ∑ l ∈ Finset.range k, (-1 : ℂ) ^ l * q ^ l * (weightedQInt q α l) ^ n =
      (q ^ (k + α * k * n) + 1) * (weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)) +
        q ^ k * (q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by
  rw [← weightedQGenocchi_alternating_sum_odd hq α n k hk,
    weightedQGenocchiPoly_natCast_eq_sum_choose hq hq0 α (n + 1) k, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  have hqαk : q ^ (α * k) ≠ 0 := pow_ne_zero (α * k) hq0
  have hpow_top : q ^ k * (q ^ (α * k))⁻¹ * q ^ (α * (n + 1) * k) = q ^ (k + α * k * n) := by
    have hmul : α * (n + 1) * k = α * k + α * k * n := by ring
    rw [hmul, pow_add, pow_add]
    field_simp [hqαk]
  have hsum_div :
      (∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℂ) * q ^ (α * j * k) * weightedQGenocchiNum q α j *
          (weightedQInt q α k) ^ (n + 1 - j)) / ((n + 1 : ℕ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1),
        (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
          weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [mul_add, add_div, mul_div_assoc, mul_div_assoc, hsum_div, mul_add]
  calc q ^ k * ((q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j)) +
        q ^ k * ((q ^ (α * k))⁻¹ *
          (q ^ (α * (n + 1) * k) * weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ))) +
        weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)
      = (q ^ k * (q ^ (α * k))⁻¹ * q ^ (α * (n + 1) * k) + 1) *
          (weightedQGenocchiNum q α (n + 1) / ((n + 1 : ℕ) : ℂ)) +
        q ^ k * (q ^ (α * k))⁻¹ *
          ∑ j ∈ Finset.range (n + 1),
            (1 / ((n + 1 : ℕ) : ℂ)) * ((n + 1).choose j : ℂ) * q ^ (α * j * k) *
              weightedQGenocchiNum q α j * (weightedQInt q α k) ^ (n + 1 - j) := by ring
    _ = _ := by rw [hpow_top]

/-- Counterexample showing that the printed expanded even-$k$ formula fails at $q = 1/2$,
$\alpha = 1$, $n = 1$, $k = 2$ (where the printed LHS equals $-3/2$ and the printed RHS equals
$-21/10$). -/
theorem printed_eq9_counterexample :
    qInt (1 / 2 : ℂ) 2 *
      ∑ l ∈ Finset.range 2, (-1 : ℂ) ^ l * (1 / 2 : ℂ) ^ (2 - l - 1) *
        (weightedQInt (1 / 2 : ℂ) 1 l) ^ 1 ≠
      ((1 / 2 : ℂ) ^ (1 * 2 * 1) - 1) * (weightedQGenocchiNum (1 / 2 : ℂ) 1 2 / 2) +
        ((1 / 2 : ℂ) ^ (1 * 2))⁻¹ *
          ∑ j ∈ Finset.range 2,
            (1 / (2 : ℂ)) * ((2 : ℕ).choose j : ℂ) * (1 / 2 : ℂ) ^ (1 * j * 2) *
              weightedQGenocchiNum (1 / 2 : ℂ) 1 2 *
              (weightedQInt (1 / 2 : ℂ) 1 2) ^ (2 - 2) := by
  rw [weightedQGenocchiNum_half_one_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qInt_two,
    weightedQInt_of_ne_zero _ one_ne_zero]
  norm_num

/-- Counterexample showing that the printed expanded odd-$k$ formula fails at $q = 1/2$,
$\alpha = 1$, $n = 0$, $k = 1$ (where the printed LHS equals $3/2$ and the printed RHS equals
$4$). -/
theorem printed_eq10_counterexample :
    qInt (1 / 2 : ℂ) 2 *
      ∑ l ∈ Finset.range 1, (-1 : ℂ) ^ l * (1 / 2 : ℂ) ^ (1 - l - 1) *
        (weightedQInt (1 / 2 : ℂ) 1 l) ^ 0 ≠
      ((1 / 2 : ℂ) ^ (1 * 1 * 0) + 1) * (weightedQGenocchiNum (1 / 2 : ℂ) 1 1 / 1) +
        ((1 / 2 : ℂ) ^ (1 * 1))⁻¹ *
          ∑ j ∈ Finset.range 1,
            (1 / (1 : ℂ)) * ((1 : ℕ).choose j : ℂ) * (1 / 2 : ℂ) ^ (1 * j * 1) *
              weightedQGenocchiNum (1 / 2 : ℂ) 1 1 *
              (weightedQInt (1 / 2 : ℂ) 1 1) ^ (1 - 1) := by
  rw [weightedQGenocchiNum_half_one_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, qInt_two,
    weightedQInt_of_ne_zero _ one_ne_zero]
  norm_num

end AlternatingPowerSums

end Papers.arxiv_1204_1996


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, Yuan He, "Identities involving q-Genocchi numbers and polynomials", arXiv:1210.0847,
   https://arxiv.org/abs/1210.0847. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Basic
public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Generating
public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.PadicIntegral
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.QVolkenborn
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Preliminaries for $q$-Genocchi Numbers, Polynomials, and Generating Functions

Formalization of Section 1 and the opening of Section 2 of Serkan Araci, Mehmet Acikgoz,
Hassan Jolany, and Yuan He, *"Identities involving $q$-Genocchi numbers and polynomials"*
(`arXiv:1210.0847`, compiled `main.tex` before `\end{document}`):
* recursive algebraic definitions of $q$-Genocchi numbers $G_{n,q}$ (`qGenocchiNumber`) and
  $q$-Genocchi polynomials $G_{n,q}(X)$ (`qGenocchiPoly`) over any field $F$, umbral recurrence,
  uniqueness, homomorphism invariance, exact Frobenius–Euler bridges, and $q = 1$ specialization;
* Section 1 $p$-adic integral bridges (equations (1), (2), (3), (10), and (108)):
  bosonic/fermionic $q$-integrals, $q \to 1$ limits, shift identity, Kim's bridge, and Witt-type
  moment formula for $G_{n,q}(x)$;
* formal exponential generating series `qGenocchiSeries` and `qGenocchiPolySeries`, the $p$-adic
  generating identity (equation (100)), and the complex holomorphic kernel `qGenocchiGenKernel`
  with convergent Taylor series on discs avoiding $q e^t + 1 = 0$.

## Main declarations

- `qGenocchiNumber`, `qGenocchiPoly`, `qGenocchiSeries`, `qGenocchiPolySeries`, `qGenocchiGenKernel`
- `eq_1_qVolkenbornIntegral`, `tendsto_qVolkenbornIntegral_one`, `eq_2_fermionicQIntegral`,
  `tendsto_fermionicQIntegral_one`, `eq_3_fermionicIntegral`, `eq_10_fermionicIntegral_shift`,
  `fermionicIntegral_padicQPow_mul`, `eq_108_qGenocchiPoly`, `eq_100_padic_qGenocchiPoly`
- `hasSum_eval_qGenocchiPoly_div_factorial_padic`,
  `hasSum_eval_qGenocchiPoly_div_factorial_of_ball`,
  `hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi`

## Formalization Notes

- In `main.tex` (`arXiv:1210.0847`, ll. 332–338), the piecewise
  umbral recurrence lists `if n = 1` alongside `if n \ge 1`; `qGenocchiNumber_umbral` uses the
  disjoint branch `if n = 1 then 2 else 0` (`n > 1` for the zero branch).
- In `main.tex` (`arXiv:1210.0847`, l. 373), `|\log q + t| < \pi` is
  stated alongside the $p$-adic integral. The $p$-adic domain is `‖t‖ < Padic.expRadius p` and
  `‖x * t‖ < Padic.expRadius p`; the complex Taylor series converges on any open ball
  `Metric.ball 0 r` avoiding `q * Complex.exp w + 1 = 0` (including
  `‖t‖ < Real.pi - ‖Complex.log q‖` for `q ≠ 0` and `‖t‖ < frobeniusEulerGenRadius (-q⁻¹)`).
-/

@[expose] public section

open PaperLib
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1210_0847

/-! ### 1. $q$-Genocchi numbers over an arbitrary field -/

section QGenocchiNumbers

variable {F : Type*} [Field F]

/-- The $n$-th $q$-Genocchi number $G_{n, q} \in F$, defined recursively by $G_{0, q} = 0$ and
$G_{m+1, q} = (1 + q)^{-1} (2 \delta_{m,0} - q \sum_{k=0}^m \binom{m + 1}{k} G_{k, q})$. -/
def qGenocchiNumber (q : F) : ℕ → F
  | 0 => 0
  | m + 1 =>
    (1 + q)⁻¹ *
      ((if m = 0 then 2 else 0) -
        q * ∑ k : Fin (m + 1), ((m + 1).choose k.1 : F) * qGenocchiNumber q k.1)

/-- Structural unfolding of `qGenocchiNumber` over `Finset.range`. -/
theorem qGenocchiNumber_def (q : F) (n : ℕ) :
    qGenocchiNumber q n = match n with
      | 0 => 0
      | m + 1 => (1 + q)⁻¹ * ((if m = 0 then 2 else 0) -
          q * ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * qGenocchiNumber q k) := by
  cases n with
  | zero => rw [qGenocchiNumber]
  | succ m =>
    dsimp only; rw [qGenocchiNumber, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ ((m + 1).choose k : F) * qGenocchiNumber q k) (m + 1)]

/-- Zeroth $q$-Genocchi number: $G_{0, q} = 0$. -/
@[simp, grind =] theorem qGenocchiNumber_zero (q : F) : qGenocchiNumber q 0 = 0 := by
  rw [qGenocchiNumber]

/-- Recursive formula for $G_{m+1, q}$ as a sum over `Finset.range (m + 1)`. -/
@[grind =] theorem qGenocchiNumber_succ (q : F) (m : ℕ) :
    qGenocchiNumber q (m + 1) = (1 + q)⁻¹ * ((if m = 0 then 2 else 0) -
        q * ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * qGenocchiNumber q k) := by
  rw [qGenocchiNumber, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ ((m + 1).choose k : F) * qGenocchiNumber q k) (m + 1)]

/-- First $q$-Genocchi number: $G_{1, q} = 2 / (1 + q)$. -/
@[simp, grind =] theorem qGenocchiNumber_one (q : F) : qGenocchiNumber q 1 = 2 / (1 + q) := by
  rw [qGenocchiNumber_succ]; simp [div_eq_mul_inv, mul_comm]

/-- First $q$-Genocchi number expressed via $[2]_q = 1 + q$: $G_{1, q} = 2 / [2]_q$. -/
theorem qGenocchiNumber_one_eq_two_div_qInt_two (q : F) :
    qGenocchiNumber q 1 = 2 / QAnalogue.qInt q 2 := by
  rw [qGenocchiNumber_one, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- Second $q$-Genocchi number: $G_{2, q} = -4 q / (1 + q)^2$. -/
theorem qGenocchiNumber_two (q : F) : qGenocchiNumber q 2 = -(4 * q) / (1 + q) ^ 2 := by
  rw [qGenocchiNumber_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [one_ne_zero, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, qGenocchiNumber_zero,
    mul_zero, zero_add, Nat.choose_one_right, qGenocchiNumber_one, zero_sub, Nat.cast_add]
  by_cases hq1 : 1 + q = 0
  · simp [hq1]
  · field_simp [hq1]; ring

/-- At $q = 0$, $G_{n, 0}$ equals $2$ for $n = 1$ and $0$ otherwise. -/
@[simp, grind =] theorem qGenocchiNumber_zero_left (n : ℕ) :
    qGenocchiNumber (0 : F) n = if n = 1 then 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [qGenocchiNumber_succ, add_zero, inv_one, one_mul, zero_mul, sub_zero]
    rcases eq_or_ne m 0 with rfl | hm <;> [simp; simp [hm]]

/-- Umbral binomial recurrence for $q$-Genocchi numbers when $1 + q \neq 0$. -/
theorem qGenocchiNumber_umbral {q : F} (hq : 1 + q ≠ 0) (n : ℕ) :
    q * (∑ k ∈ Finset.range (n + 1), (n.choose k : F) * qGenocchiNumber q k) +
        qGenocchiNumber q n = if n = 1 then 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, qGenocchiNumber_succ]
    set S := ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * qGenocchiNumber q k
    set c : F := (if m = 0 then 2 else 0) - q * S
    have hlhs : q * (S + (1 + q)⁻¹ * c) + (1 + q)⁻¹ * c =
        q * S + (1 + q) * ((1 + q)⁻¹ * c) := by ring
    rw [hlhs, mul_inv_cancel_left₀ hq]
    rcases eq_or_ne m 0 with rfl | hm <;> [simp [c]; simp [c, hm]]

/-- Shifted umbral recurrence at $n + 1$ for $1 + q \neq 0$. -/
theorem qGenocchiNumber_umbral_succ {q : F} (hq : 1 + q ≠ 0) (n : ℕ) :
    q * (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : F) * qGenocchiNumber q k) +
        qGenocchiNumber q (n + 1) = if n = 0 then 2 else 0 := by
  simpa [Nat.succ_inj] using qGenocchiNumber_umbral hq (n + 1)

/-- Uniqueness characterization of `qGenocchiNumber` when $1 + q \neq 0$. -/
theorem eq_qGenocchiNumber_of_umbral {q : F} (hq : 1 + q ≠ 0) {g : ℕ → F} (hg0 : g 0 = 0)
    (hg : ∀ n : ℕ, 1 ≤ n →
      q * (∑ k ∈ Finset.range (n + 1), (n.choose k : F) * g k) + g n = if n = 1 then 2 else 0)
    (n : ℕ) : g n = qGenocchiNumber q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hg0.trans (qGenocchiNumber_zero q).symm
    | succ m =>
      have h1 := hg (m + 1) (Nat.succ_pos m); have h2 := qGenocchiNumber_umbral hq (m + 1)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h1 h2
      have hsum :
          ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * g k =
            ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : F) * qGenocchiNumber q k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hsum] at h1
      have hdiff : (1 + q) * (g (m + 1) - qGenocchiNumber q (m + 1)) = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hq)

private lemma neg_inv_ne_one {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) : -q⁻¹ ≠ 1 := by
  intro h; apply hq1; have hmul := congr_arg (q * ·) h
  rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hmul; linear_combination -hmul

private lemma add_one_mul_choose_cast (n j : ℕ) :
    ((n + 1 : ℕ) : F) * (n.choose j : F) = ((n + 1).choose (j + 1) : F) * ((j + 1 : ℕ) : F) := by
  simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → F) (Nat.add_one_mul_choose_eq n j)

/-- Exact Frobenius–Euler bridge: $G_{n+1, q} = \frac{2(n + 1)}{1 + q} H_n(-q^{-1})$ for
$q \neq 0$ and $1 + q \neq 0$. -/
theorem qGenocchiNumber_eq_mul_frobeniusEuler {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    qGenocchiNumber q (n + 1) =
      (2 * ((n + 1 : ℕ) : F) / (1 + q)) * frobeniusEuler (-q⁻¹) n := by
  let g : ℕ → F := fun k ↦
    match k with | 0 => 0 | m + 1 => (2 * ((m + 1 : ℕ) : F) / (1 + q)) * frobeniusEuler (-q⁻¹) m
  symm; refine eq_qGenocchiNumber_of_umbral hq1 (g := g) rfl (fun k hk ↦ ?_) (n + 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, Nat.cast_one, one_mul]
  change q * ((∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : F) *
        ((2 * ((j + 1 : ℕ) : F) / (1 + q)) * frobeniusEuler (-q⁻¹) j)) + 0) +
      (2 * ((m + 1 : ℕ) : F) / (1 + q)) * frobeniusEuler (-q⁻¹) m = if m + 1 = 1 then 2 else 0
  have hsum :
      (∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : F) *
          ((2 * ((j + 1 : ℕ) : F) / (1 + q)) * frobeniusEuler (-q⁻¹) j)) =
        (2 * ((m + 1 : ℕ) : F) / (1 + q)) *
          ∑ j ∈ Finset.range (m + 1), (m.choose j : F) * frobeniusEuler (-q⁻¹) j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch := add_one_mul_choose_cast (F := F) m j
    linear_combination -(2 / (1 + q) * frobeniusEuler (-q⁻¹) j) * hch
  rw [add_zero, hsum]
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      frobeniusEuler_zero, mul_one, ↓reduceIte]; field_simp [hq1]; ring
  · rw [ite_eq_right (by omega : m + 1 ≠ 1),
      sum_choose_frobeniusEuler_eq_mul (neg_inv_ne_one hq0 hq1) hm]; field_simp [hq0, hq1]; ring

/-- Classical specialization at $q = 1$: $G_{n, 1} = G_n$ (`genocchiNumber n`) in $F$. -/
theorem qGenocchiNumber_one_left [Algebra ℚ F] (n : ℕ) :
    qGenocchiNumber (1 : F) n = algebraMap ℚ F (genocchiNumber n) := by
  have htwo : (1 + (1 : F)) ≠ 0 := by
    rw [one_add_one_eq_two, ← map_ofNat (algebraMap ℚ F) 2, ← map_zero (algebraMap ℚ F)]
    exact (algebraMap ℚ F).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  symm; refine eq_qGenocchiNumber_of_umbral htwo (g := fun k ↦ algebraMap ℚ F (genocchiNumber k))
    (by simp) (fun k _ ↦ ?_) n
  have hsum : (1 : F) * (∑ j ∈ Finset.range (k + 1),
          (k.choose j : F) * algebraMap ℚ F (genocchiNumber j)) +
        algebraMap ℚ F (genocchiNumber k) = algebraMap ℚ F
        ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * genocchiNumber j) + genocchiNumber k) := by
    rw [one_mul, map_add, map_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_natCast]
  rw [hsum, sum_choose_genocchiNumber_add_genocchiNumber]; split_ifs <;> simp

/-- Classical specialization at $q = 1$ in $\mathbb{Q}$: $G_{n, 1} = G_n$. -/
@[simp, grind =] theorem qGenocchiNumber_one_left_rat (n : ℕ) :
    qGenocchiNumber (1 : ℚ) n = genocchiNumber n := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using qGenocchiNumber_one_left (F := ℚ) n

end QGenocchiNumbers

/-- Every ring homomorphism between fields preserves `qGenocchiNumber`. -/
@[simp, grind =] theorem map_qGenocchiNumber {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (q : F) (n : ℕ) : φ (qGenocchiNumber q n) = qGenocchiNumber (φ q) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [qGenocchiNumber_succ, qGenocchiNumber_succ, map_mul, map_inv₀, map_add, map_one,
        map_sub, map_mul, map_sum]
      have hite : φ (if m = 0 then (2 : F) else 0) = if m = 0 then (2 : L) else 0 := by
        rcases eq_or_ne m 0 with rfl | hm
        · simp only [↓reduceIte, map_ofNat]
        · simp [hm]
      rw [hite]; congr 2; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_mul, map_natCast, ih k (Finset.mem_range.mp hk)]

/-! ### 2. $q$-Genocchi polynomials over an arbitrary field -/

section QGenocchiPolynomials

open Finset

variable {F : Type*} [Field F]

/-- The $n$-th $q$-Genocchi polynomial $G_{n, q}(X) = \sum_{l=0}^n \binom{n}{l} G_{n-l, q} X^l$. -/
noncomputable def qGenocchiPoly (q : F) (n : ℕ) : F[X] :=
  ∑ l ∈ range (n + 1), Polynomial.C ((n.choose l : F) * qGenocchiNumber q (n - l)) *
    Polynomial.X ^ l

/-- Explicit binomial expansion defining `qGenocchiPoly`. -/
theorem qGenocchiPoly_def (q : F) (n : ℕ) :
    qGenocchiPoly q n = ∑ l ∈ range (n + 1),
      Polynomial.C ((n.choose l : F) * qGenocchiNumber q (n - l)) * Polynomial.X ^ l := rfl

/-- Symmetric binomial expansion $G_{n, q}(X) = \sum_{l=0}^n \binom{n}{l} G_{l, q} X^{n-l}$. -/
theorem qGenocchiPoly_eq_sum_sub (q : F) (n : ℕ) :
    qGenocchiPoly q n = ∑ l ∈ range (n + 1),
      Polynomial.C ((n.choose l : F) * qGenocchiNumber q l) * Polynomial.X ^ (n - l) := by
  rw [qGenocchiPoly_def, ← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [Nat.add_sub_cancel, Nat.choose_symm hln, Nat.sub_sub_self hln]

/-- Coefficient of $X^k$ in $G_{n, q}(X)$. -/
theorem coeff_qGenocchiPoly (q : F) (n k : ℕ) :
    (qGenocchiPoly q n).coeff k =
      if k ≤ n then (n.choose k : F) * qGenocchiNumber q (n - k) else 0 := by
  simp_rw [qGenocchiPoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun l _ hne ↦ by rw [ite_eq_right (Ne.symm hne), mul_zero])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h), ite_eq_left rfl, mul_one]
  · exact Finset.sum_eq_zero fun l hl ↦ by
      have := mem_range.mp hl; rw [ite_eq_right (by omega), mul_zero]

/-- Evaluating $G_{n, q}(X)$ at $x \in F$. -/
@[grind =] theorem eval_qGenocchiPoly (q x : F) (n : ℕ) :
    (qGenocchiPoly q n).eval x =
      ∑ l ∈ range (n + 1), (n.choose l : F) * qGenocchiNumber q (n - l) * x ^ l := by
  simp [qGenocchiPoly_def, Polynomial.eval_finsetSum]

/-- Symmetric evaluation of $G_{n, q}(X)$ at $x \in F$. -/
theorem eval_qGenocchiPoly_eq_sum_sub (q x : F) (n : ℕ) :
    (qGenocchiPoly q n).eval x =
      ∑ l ∈ range (n + 1), (n.choose l : F) * qGenocchiNumber q l * x ^ (n - l) := by
  simp [qGenocchiPoly_eq_sum_sub, Polynomial.eval_finsetSum]

/-- Evaluating $G_{n, q}(X)$ at $x \in A$ in any commutative $F$-algebra $A$. -/
theorem aeval_qGenocchiPoly {A : Type*} [CommSemiring A] [Algebra F A] (q : F) (x : A) (n : ℕ) :
    Polynomial.aeval x (qGenocchiPoly q n) = ∑ l ∈ range (n + 1),
      (n.choose l : A) * algebraMap F A (qGenocchiNumber q (n - l)) * x ^ l := by
  simp [qGenocchiPoly_def, map_sum]

/-- Mapping $G_{n, q}(X)$ along a field homomorphism $\varphi : F \to+* L$. -/
@[simp, grind =] theorem map_qGenocchiPoly {L : Type*} [Field L] (φ : F →+* L) (q : F) (n : ℕ) :
    (qGenocchiPoly q n).map φ = qGenocchiPoly (φ q) n := by
  simp_rw [qGenocchiPoly_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    map_mul, map_natCast, map_qGenocchiNumber, Polynomial.map_pow, Polynomial.map_X]

/-- Zeroth $q$-Genocchi polynomial: $G_{0, q}(X) = 0$. -/
@[simp, grind =] theorem qGenocchiPoly_zero (q : F) : qGenocchiPoly q 0 = 0 := by
  simp [qGenocchiPoly_def]

/-- First $q$-Genocchi polynomial: $G_{1, q}(X) = C(2 / (1 + q))$. -/
@[simp, grind =] theorem qGenocchiPoly_one (q : F) :
    qGenocchiPoly q 1 = Polynomial.C (2 / (1 + q)) := by
  rw [qGenocchiPoly_def, sum_range_succ, sum_range_one]; simp

/-- First $q$-Genocchi polynomial expressed via $[2]_q = 1 + q$: $G_{1, q}(X) = C(2 / [2]_q)$. -/
theorem qGenocchiPoly_one_eq_C_two_div_qInt_two (q : F) :
    qGenocchiPoly q 1 = Polynomial.C (2 / QAnalogue.qInt q 2) := by
  rw [qGenocchiPoly_one, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]

/-- Second $q$-Genocchi polynomial:
$G_{2, q}(X) = C(4 / (1 + q)) X - C(4 q / (1 + q)^2)$. -/
theorem qGenocchiPoly_two (q : F) :
    qGenocchiPoly q 2 =
      Polynomial.C (4 / (1 + q)) * Polynomial.X - Polynomial.C (4 * q / (1 + q) ^ 2) := by
  rw [qGenocchiPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, pow_zero, mul_one,
    Nat.choose_one_right, pow_one, Nat.choose_self, Nat.sub_self, qGenocchiNumber_zero, mul_zero,
    map_zero, zero_mul, add_zero]
  rw [qGenocchiNumber_two, show 2 - 1 = 1 by rfl, qGenocchiNumber_one]
  push_cast; rw [show (2 : F) * (2 / (1 + q)) = 4 / (1 + q) by ring, neg_div, map_neg,
    add_comm, sub_eq_add_neg]

/-- At $q = 0$, $G_{n+1, 0}(X) = 2 (n + 1) X^n$. -/
@[simp, grind =] theorem qGenocchiPoly_zero_left_succ (n : ℕ) :
    qGenocchiPoly (0 : F) (n + 1) = Polynomial.C (2 * ((n + 1 : ℕ) : F)) * Polynomial.X ^ n := by
  rw [qGenocchiPoly_def, Finset.sum_eq_single n]
  · rw [Nat.add_sub_cancel_left, qGenocchiNumber_zero_left, ite_eq_left rfl,
      Nat.choose_succ_self_right, mul_comm _ (2 : F)]
  · intro l hl hln; have hl_le : l ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [qGenocchiNumber_zero_left, ite_eq_right (by omega), mul_zero, Polynomial.C_0, zero_mul]
  · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot

/-- Evaluating $G_{n, q}(X)$ at $0 \in F$ recovers $G_{n, q}$. -/
@[simp, grind =] theorem eval_zero_qGenocchiPoly (q : F) (n : ℕ) :
    (qGenocchiPoly q n).eval 0 = qGenocchiNumber q n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_qGenocchiPoly, ite_eq_left (Nat.zero_le n),
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]

/-- Algebra evaluation of $G_{n, q}(X)$ at $0 \in A$ recovers the image of $G_{n, q}$ in $A$. -/
@[simp, grind =] theorem aeval_zero_qGenocchiPoly {A : Type*} [CommSemiring A] [Algebra F A]
    (q : F) (n : ℕ) :
    Polynomial.aeval (0 : A) (qGenocchiPoly q n) = algebraMap F A (qGenocchiNumber q n) := by
  rw [← map_zero (algebraMap F A), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    eval_zero_qGenocchiPoly]

/-- Upper degree bound: `(qGenocchiPoly q n).natDegree ≤ n - 1`. -/
theorem natDegree_qGenocchiPoly_le (q : F) (n : ℕ) : (qGenocchiPoly q n).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_qGenocchiPoly]
  split_ifs with hkn
  · rcases eq_or_lt_of_le hkn with rfl | _ <;> [simp; omega]
  · rfl

/-- Formal derivative of $G_{n+1, q}(X)$: $(n + 1) G_{n, q}(X)$. -/
theorem derivative_qGenocchiPoly_succ (q : F) (n : ℕ) :
    Polynomial.derivative (qGenocchiPoly q (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : F) * qGenocchiPoly q n := by
  rw [qGenocchiPoly_def, Polynomial.derivative_sum, sum_range_succ', pow_zero, mul_one,
    Polynomial.derivative_C, add_zero, qGenocchiPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have hch := add_one_mul_choose_cast (F := F) n j
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_add_right,
    Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul]
  congr 2; linear_combination -(qGenocchiNumber q (n - j) * hch)

/-- General formal derivative of $G_{n, q}(X)$. -/
theorem derivative_qGenocchiPoly (q : F) (n : ℕ) :
    Polynomial.derivative (qGenocchiPoly q n) =
      Polynomial.C (n : F) * qGenocchiPoly q (n - 1) := by
  cases n with | zero => simp | succ m => exact derivative_qGenocchiPoly_succ q m

/-- Exact Frobenius–Euler bridge: $G_{n+1, q}(X) = \frac{2(n + 1)}{1 + q} H_n(-q^{-1}, X)$ in
$F[X]$. -/
theorem qGenocchiPoly_eq_mul_frobeniusEuler {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    qGenocchiPoly q (n + 1) =
      Polynomial.C (2 * ((n + 1 : ℕ) : F) / (1 + q)) * Polynomial.frobeniusEuler (-q⁻¹) n := by
  rw [qGenocchiPoly_eq_sum_sub, sum_range_succ', qGenocchiNumber_zero, mul_zero, Polynomial.C_0,
    zero_mul, add_zero, Polynomial.frobeniusEuler_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have hch := add_one_mul_choose_cast (F := F) n j
  rw [qGenocchiNumber_eq_mul_frobeniusEuler hq0 hq1 j, Nat.add_sub_add_right]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2; linear_combination -(2 / (1 + q) * frobeniusEuler (-q⁻¹) j) * hch

/-- Pointwise Frobenius–Euler bridge for $q$-Genocchi polynomial evaluations. -/
theorem eval_qGenocchiPoly_eq_mul_frobeniusEuler {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : F) (n : ℕ) :
    (qGenocchiPoly q (n + 1)).eval x =
      (2 * ((n + 1 : ℕ) : F) / (1 + q)) * (Polynomial.frobeniusEuler (-q⁻¹) n).eval x := by
  rw [qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 n, Polynomial.eval_mul, Polynomial.eval_C]

/-- Classical specialization at $q = 1$: $G_{n, 1}(X)$ is the image of `Polynomial.genocchi n`. -/
theorem qGenocchiPoly_one_left [Algebra ℚ F] (n : ℕ) :
    qGenocchiPoly (1 : F) n = Polynomial.map (algebraMap ℚ F) (Polynomial.genocchi n) := by
  rw [qGenocchiPoly_eq_sum_sub, Polynomial.genocchi_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2; rw [qGenocchiNumber_one_left, map_mul, map_natCast]

/-- Classical specialization at $q = 1$ in $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem qGenocchiPoly_one_left_rat (n : ℕ) :
    qGenocchiPoly (1 : ℚ) n = Polynomial.genocchi n := by
  simpa only [Algebra.algebraMap_self, Polynomial.map_id] using qGenocchiPoly_one_left (F := ℚ) n

/-- Pointwise classical specialization at $q = 1$. -/
theorem eval_qGenocchiPoly_one_left [Algebra ℚ F] (x : F) (n : ℕ) :
    (qGenocchiPoly (1 : F) n).eval x = Polynomial.aeval x (Polynomial.genocchi n) := by
  rw [qGenocchiPoly_one_left, Polynomial.eval_map_algebraMap]

end QGenocchiPolynomials

/-! ### 3. Section 1 $p$-adic integral bridges and the moment formula for $G_{n, q}(x)$ -/

section PadicIntegralBridges

open Filter Topology

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M p : ℕ) :
    ∑ ξ ∈ Finset.range (M * p), g ξ =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, g (r + M * j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * p) r]

private lemma norm_div_one_add_pow_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : ‖(1 + u) / (1 + u ^ n)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by
      simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ n‖ = 1 by
      simpa only [zpow_natCast] using PadicInt.norm_one_add_zpow_eq_one hp2 hu n, div_one]

private lemma fermionicQSum_succ_sub_local {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) (N : ℕ) :
    PadicInt.fermionicQSum p q f (N + 1) - PadicInt.fermionicQSum p q f N =
      ((1 + q) / (1 + q ^ (p ^ (N + 1)))) • ∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
        (-q) ^ (r + p ^ N * j) • (f ((r + p ^ N * j : ℕ) : ℤ_[p]) - f r) := by
  set M := p ^ N; have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
  have hqM : 1 + q ^ M ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq (M : ℤ)
  have hqM1 : 1 + q ^ (p ^ (N + 1)) ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq ((p ^ (N + 1) : ℕ) : ℤ)
  have hinner : ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, (-q) ^ (r + M * j) • f (r : ℤ_[p]) =
      (∑ j ∈ Finset.range p, (-(q ^ M)) ^ j) • ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
  have hcoeff : ((1 + q) / (1 + q ^ (p ^ (N + 1)))) * ∑ j ∈ Finset.range p, (-(q ^ M)) ^ j =
      (1 + q) / (1 + q ^ M) := by
    rw [show ∑ j ∈ Finset.range p, (-(q ^ M)) ^ j = (1 + q ^ (p ^ (N + 1))) / (1 + q ^ M) from
        (eq_div_iff hqM).mpr (by rw [mul_comm,
          sum_range_neg_pow_odd (q ^ M) (hp.out.odd_of_ne_two hp2), ← pow_mul,
          show M * p = p ^ (N + 1) from (pow_succ p N).symm]), div_mul_div_cancel₀ hqM1]
  rw [PadicInt.fermionicQSum_def, PadicInt.fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner,
    show ∑ ξ ∈ Finset.range (p ^ (N + 1)), (-q) ^ ξ • f (ξ : ℤ_[p]) = ∑ r ∈ Finset.range M,
        ∑ j ∈ Finset.range p, (-q) ^ (r + M * j) • f ((r + M * j : ℕ) : ℤ_[p]) by
      rw [pow_succ p N, sum_range_mul_split _ M p], ← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_); rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm

private lemma norm_fermionicQIntegral_sub_sum_le
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] (f : C(ℤ_[p], E)) {ε : ℝ}
    (hε : 0 < ε) {N₀ : ℕ}
    (hN₀ : ∀ {N r j : ℕ}, N₀ ≤ N → ‖f (((r + p ^ N * j : ℕ) : ℤ_[p])) - f (r : ℤ_[p])‖ ≤ ε / 2)
    {q : K} (hq : ‖q - 1‖ < 1) :
    ‖PadicInt.fermionicQIntegral p hp2 q hq f - PadicInt.fermionicQSum p q f N₀‖ ≤ ε / 2 := by
  have hstep : ∀ N ≥ N₀,
      ‖PadicInt.fermionicQSum p q f (N + 1) - PadicInt.fermionicQSum p q f N‖ ≤ ε / 2 := by
    intro N hN
    rw [fermionicQSum_succ_sub_local hp2 hq f N, norm_smul, norm_div_one_add_pow_eq_one hp2 hq _,
      one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
    rw [norm_smul, norm_pow, norm_neg, PadicInt.norm_eq_one_of_norm_sub_one_lt_one hq, one_pow,
      one_mul]; exact hN₀ hN
  have hmono : ∀ m : ℕ, N₀ ≤ m →
      ‖PadicInt.fermionicQSum p q f m - PadicInt.fermionicQSum p q f N₀‖ ≤ ε / 2 := by
    intro m hm; induction m with
    | zero => obtain rfl : N₀ = 0 := Nat.eq_zero_of_le_zero hm; simp [(half_pos hε).le]
    | succ b ih =>
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp [(half_pos hε).le]
      · rw [show PadicInt.fermionicQSum p q f (b + 1) - PadicInt.fermionicQSum p q f N₀ =
            (PadicInt.fermionicQSum p q f (b + 1) - PadicInt.fermionicQSum p q f b) +
              (PadicInt.fermionicQSum p q f b - PadicInt.fermionicQSum p q f N₀) by abel]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hstep b (Nat.lt_succ_iff.mp hlt)) (ih (Nat.lt_succ_iff.mp hlt)))
  exact le_of_tendsto (((PadicInt.tendsto_fermionicQSum hp2 hq f).sub tendsto_const_nhds).norm)
    (eventually_atTop.mpr ⟨N₀, fun m hm ↦ hmono m hm⟩)

section BosonicQVolkenborn

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Bosonic $p$-adic $q$-integral representation (`PadicInt.ContDiffOne.tendsto_qVolkenbornSum`). -/
theorem eq_1_qVolkenbornIntegral {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    {f : ℤ_[p] → K} (hf : PadicInt.ContDiffOne f) :
    Tendsto (fun N : ℕ ↦ (QAnalogue.qInt q (p ^ N))⁻¹ *
        ∑ ξ ∈ Finset.range (p ^ N), f (ξ : ℤ_[p]) * q ^ ξ)
      atTop (𝓝 (PadicInt.qVolkenbornIntegral p q f)) :=
  (hf.tendsto_qVolkenbornSum hq (d := 1) le_rfl).congr fun N ↦ by
    rw [PadicInt.qVolkenbornSum_def, one_mul]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_quotient_le_of_offDiag_local {f : ℤ_[p] → K} (hf : PadicInt.ContDiffOne f)
    {C : ℝ} (hC0 : 0 ≤ C) (h : ∀ x y : ℤ_[p], x ≠ y → ‖hf.quotient (x, y)‖ ≤ C) :
    ‖hf.quotient‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC0).mpr fun ⟨x, y⟩ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; have : (𝓝[≠] x).NeBot := PadicInt.nhdsWithin_compl_singleton_neBot x
    exact le_of_tendsto (((hf.quotient.continuous.tendsto (x, x)).comp
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds)).norm)
      (eventually_mem_nhdsWithin (s := ({x}ᶜ : Set ℤ_[p])).mono fun z hz ↦
        h z x (Set.mem_compl_singleton_iff.mp hz))
  · exact h x y hxy

private lemma tendsto_volkenbornIntegral_mul_qPow_one {f : ℤ_[p] → K}
    (hf : PadicInt.ContDiffOne f) :
    Tendsto (fun q : K ↦ PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ f x * Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))))
      (𝓝 (1 : K)) (𝓝 (PadicInt.volkenbornIntegral f)) := by
  have hnorm0 : Tendsto (fun q : K ↦ ‖(1 : K) - q‖) (𝓝 (1 : K)) (𝓝 0) := by
    simpa using (((continuous_const (y := (1 : K))).sub continuous_id).norm.tendsto (1 : K))
  have hev : ∀ᶠ q : K in 𝓝 (1 : K), ‖(1 : K) - q‖ < Padic.expRadius p :=
    hnorm0.eventually (gt_mem_nhds Padic.expRadius_pos)
  set C : ℝ := (p : ℝ) * max ‖hf.quotient‖ ‖hf.toContinuousMap‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using hnorm0.const_mul C)
  filter_upwards [hev] with q hq
  let pq : ℤ_[p] → K := fun x ↦ Padic.qPow q (algebraMap ℚ_[p] K (x : ℚ_[p]))
  let hqFn : ℤ_[p] → K := fun x ↦ pq x - 1
  have hcq_pow : PadicInt.ContDiffOne pq := by
    simpa only [pq, zero_add, one_mul] using Padic.contDiffOne_qPow_affine (p := p) (z := 0)
      (c := 1) hq (by simp [Padic.expRadius_pos]) (by simp)
  have hch : PadicInt.ContDiffOne hqFn := hcq_pow.sub (PadicInt.ContDiffOne.const 1)
  have hlog_lt : ∀ u : ℤ_[p],
      ‖algebraMap ℚ_[p] K (u : ℚ_[p])‖ * ‖(1 : K) - q‖ < Padic.expRadius p := fun u ↦
    (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one u)).trans_lt hq
  have hqFn_norm : ∀ u : ℤ_[p], ‖hqFn u‖ = ‖u‖ * ‖(1 : K) - q‖ := fun u ↦ by
    have hxlog : ‖algebraMap ℚ_[p] K (u : ℚ_[p]) * Padic.qLog q‖ < Padic.expRadius p := by
      rw [norm_mul, Padic.norm_qLog_eq hq]; exact hlog_lt u
    rw [show hqFn u = Padic.exp (algebraMap ℚ_[p] K (u : ℚ_[p]) * Padic.qLog q) - 1 by
        simp [hqFn, pq, Padic.qPow_def], Padic.norm_exp_sub_one_eq hxlog, norm_mul,
      Padic.norm_qLog_eq hq, norm_algebraMap', PadicInt.norm_coe]
  have hch_quot : ‖hch.quotient‖ ≤ ‖(1 : K) - q‖ :=
    norm_quotient_le_of_offDiag_local hch (norm_nonneg _) fun x y hxy ↦ by
      have hadd : pq y * pq (x - y) = pq x := by
        dsimp only [pq]; rw [← Padic.qPow_add hq (hlog_lt y) (hlog_lt (x - y)), ← map_add,
          ← PadicInt.coe_add, add_sub_cancel]
      have hsub : hqFn x - hqFn y = pq y * hqFn (x - y) := by
        dsimp only [hqFn]; rw [mul_sub, mul_one, hadd]; ring
      rw [hch.quotient_of_ne hxy, hsub, Algebra.smul_def, map_inv₀, norm_mul, norm_inv,
        norm_algebraMap', PadicInt.norm_coe, norm_mul, Padic.norm_qPow_eq_one hq (hlog_lt y),
        one_mul, hqFn_norm (x - y), ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), one_mul]
  have hprod : PadicInt.ContDiffOne (f * hqFn) := hf.mul hch
  have hprod_quot : ‖hprod.quotient‖ ≤ max ‖hf.quotient‖ ‖hf.toContinuousMap‖ * ‖(1 : K) - q‖ :=
    norm_quotient_le_of_offDiag_local hprod (by positivity) fun x y hxy ↦ by
      have hq_eq : hprod.quotient (x, y) =
          hf.quotient (x, y) * hqFn x + f y * hch.quotient (x, y) := by
        rw [hprod.quotient_of_ne hxy, hf.quotient_of_ne hxy, hch.quotient_of_ne hxy]
        dsimp only [Pi.mul_apply]; simp only [Algebra.smul_def]; ring
      have hfy : ‖f y‖ ≤ ‖hf.toContinuousMap‖ := by
        simpa only [hf.coe_toContinuousMap] using hf.toContinuousMap.norm_coe_le_norm y
      rw [hq_eq]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, hqFn_norm x]
        exact mul_le_mul ((hf.quotient.norm_coe_le_norm (x, y)).trans (le_max_left _ _))
          (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one x)) (by positivity)
          (by positivity)
      · rw [norm_mul]; exact mul_le_mul (hfy.trans (le_max_right _ _))
          ((hch.quotient.norm_coe_le_norm (x, y)).trans hch_quot) (by positivity) (by positivity)
  have hdiff_eq : PadicInt.volkenbornIntegral (fun x : ℤ_[p] ↦ f x * pq x) -
      PadicInt.volkenbornIntegral f = PadicInt.volkenbornIntegral (f * hqFn) := by
    rw [show (fun x : ℤ_[p] ↦ f x * pq x) = f * pq from rfl, ← PadicInt.volkenbornIntegral_sub
      (hf.mul hcq_pow).volkenbornIntegrable hf.volkenbornIntegrable]
    exact PadicInt.volkenbornIntegral_congr fun x ↦ by
      change f x * pq x - f x = f x * (pq x - 1); ring
  have h0 : (f * hqFn) 0 = 0 := by
    dsimp only [Pi.mul_apply, hqFn, pq]
    rw [PadicInt.coe_zero, map_zero, Padic.qPow_zero_right, sub_self, mul_zero]
  rw [hdiff_eq]; refine hprod.norm_volkenbornIntegral_le.trans ?_
  rw [h0, norm_zero, max_eq_right (mul_nonneg (by positivity) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hprod_quot (by positivity)).trans_eq (by dsimp only [C]; ring)

/-- Bosonic limit $\lim_{q \to 1} I_q(\eta) = I_1(\eta)$ for $\eta \in C^1(\mathbb{Z}_p, K)$. -/
theorem tendsto_qVolkenbornIntegral_one {f : ℤ_[p] → K} (hf : PadicInt.ContDiffOne f) :
    Tendsto (fun q : K ↦ PadicInt.qVolkenbornIntegral p q f) (𝓝 (1 : K))
      (𝓝 (PadicInt.volkenbornIntegral f)) := by
  have hnum := tendsto_volkenbornIntegral_mul_qPow_one (p := p) hf
  have hden := tendsto_volkenbornIntegral_mul_qPow_one (p := p) (PadicInt.ContDiffOne.const (1 : K))
  simp only [one_mul, PadicInt.volkenbornIntegral_const] at hden
  have hdiv := hnum.div hden one_ne_zero; rw [div_one] at hdiv
  exact hdiv.congr fun q ↦ by dsimp only [Pi.div_apply]; rw [PadicInt.qVolkenbornIntegral_def]

end BosonicQVolkenborn

section FermionicAndMoments

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Fermionic $p$-adic $q$-integral representation (`PadicInt.tendsto_fermionicQSum`). -/
theorem eq_2_fermionicQIntegral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ PadicInt.fermionicQSum p q f N) atTop
      (𝓝 (PadicInt.fermionicQIntegral p hp2 q hq f)) := PadicInt.tendsto_fermionicQSum hp2 hq f

/-- Explicit $\varepsilon$-$\delta$ form of $\lim_{q \to 1} I_{-q}(f) = I_{-1}(f)$ for odd
$p \neq 2$ and $f \in C(\mathbb{Z}_p, E)$. -/
theorem tendsto_fermionicQIntegral_one_eps (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {q : K} (hq : ‖q - 1‖ < 1), ‖q - 1‖ < δ →
        ‖PadicInt.fermionicQIntegral p hp2 q hq f -
            PadicInt.fermionicIntegral p hp2 (K := K) f‖ < ε := by
  intro ε hε; obtain ⟨δf, hδf_pos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδf_pos
  have htail : ∀ {N r j : ℕ}, N₀ ≤ N →
      ‖f (((r + p ^ N * j : ℕ) : ℤ_[p])) - f (r : ℤ_[p])‖ ≤ ε / 2 := by
    intro N r j hN; rw [← dist_eq_norm]; refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + p ^ N * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
        (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by push_cast; ring, norm_mul, PadicInt.norm_p_pow]
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
      (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀
  let S : K → E := fun q ↦ PadicInt.fermionicQSum p q f N₀
  have hden0 : 1 + (1 : K) ^ (p ^ N₀) ≠ 0 := by
    rw [one_pow, one_add_one_eq_two]
    exact norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hcont : ContinuousAt S (1 : K) := by
    have hcoeff : ContinuousAt (fun q : K ↦ (1 + q) / (1 + q ^ (p ^ N₀))) (1 : K) :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_id.pow (p ^ N₀))) hden0
    have hsum : ContinuousAt
        (fun q : K ↦ ∑ ξ ∈ Finset.range (p ^ N₀), (-q) ^ ξ • f (ξ : ℤ_[p])) (1 : K) :=
      (continuous_finsetSum _ fun ξ _ ↦
        (continuous_id.neg.pow ξ).smul continuous_const).continuousAt
    exact (hcoeff.smul hsum).congr (Eventually.of_forall fun q ↦ by
      simp [S, PadicInt.fermionicQSum_def])
  obtain ⟨δ, hδ_pos, hδS⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun {q} hq hqδ ↦ ?_⟩
  have hS1 : S 1 = PadicInt.fermionicSum p K f N₀ := PadicInt.fermionicQSum_one f N₀
  have hS_lt : ‖S q - S 1‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hδS (by simpa only [dist_eq_norm] using hqδ)
  have hq_tail := norm_fermionicQIntegral_sub_sum_le hp2 f hε htail hq
  have h1_tail : ‖S 1 - PadicInt.fermionicIntegral p hp2 (K := K) f‖ ≤ ε / 2 := by
    rw [← norm_neg, neg_sub, PadicInt.fermionicIntegral_def]
    exact norm_fermionicQIntegral_sub_sum_le hp2 f hε htail (by simp)
  rw [show PadicInt.fermionicQIntegral p hp2 q hq f -
        PadicInt.fermionicIntegral p hp2 (K := K) f = (PadicInt.fermionicQIntegral p hp2 q hq f -
        S q) + ((S q - S 1) + (S 1 - PadicInt.fermionicIntegral p hp2 (K := K) f)) by abel]
  exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq_tail
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hS_lt.le h1_tail)))).trans_lt
    (half_lt_self hε)

/-- Limit $\lim_{q \to 1} I_{-q}(f) = I_{-1}(f)$ in `𝓝 (1 : K)`. -/
theorem tendsto_fermionicQIntegral_one (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    Tendsto (fun q : K ↦
        if hq : ‖q - 1‖ < 1 then PadicInt.fermionicQIntegral p hp2 q hq f else 0)
      (𝓝 (1 : K)) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := K) f)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_fermionicQIntegral_one_eps (K := K) hp2 f ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun {q} hq ↦ ?_⟩
  rw [dist_eq_norm] at hq ⊢; split_ifs with hq'
  · exact hδ hq' (lt_of_lt_of_le hq (min_le_left _ _))
  · exact absurd (lt_of_lt_of_le hq (min_le_right _ _)) hq'

/-- Subtype filter limit $\lim_{q \to 1} I_{-q}(f) = I_{-1}(f)$ on `{q : K // ‖q - 1‖ < 1}`. -/
theorem tendsto_fermionicQIntegral_one_subtype (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ PadicInt.fermionicQIntegral p hp2 q.1 q.2 f)
      (𝓝 ⟨1, by simp⟩) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := K) f)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_fermionicQIntegral_one_eps (K := K) hp2 f ε hε
  rw [Metric.eventually_nhds_iff]; refine ⟨δ, hδ_pos, fun {q} hq ↦ ?_⟩
  rw [dist_eq_norm]; exact hδ q.2 (by simpa [Subtype.dist_eq, dist_eq_norm] using hq)

/-- Unweighted fermionic $p$-adic integral as the limit of alternating finite sums. -/
theorem eq_3_fermionicIntegral (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    Tendsto (fun N : ℕ ↦ ∑ ξ ∈ Finset.range (p ^ N), (-1 : K) ^ ξ • f (ξ : ℤ_[p])) atTop
      (𝓝 (PadicInt.fermionicIntegral p hp2 (K := K) f)) := PadicInt.tendsto_fermionicSum hp2 f

/-- Fundamental shift identity $I_{-1}(\eta(\cdot + 1)) + I_{-1}(\eta) = 2 \eta(0)$. -/
theorem eq_10_fermionicIntegral_shift (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    PadicInt.fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      PadicInt.fermionicIntegral p hp2 (K := K) f = (2 : K) • f 0 :=
  PadicInt.fermionicIntegral_shift_add hp2 f

/-- Kim's bridge $I_{-1}(\xi \mapsto q^\xi \cdot g(\xi)) = \frac{2}{1 + q} \cdot I_{-q}(g)$. -/
theorem fermionicIntegral_padicQPow_smul [CompleteSpace K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (g : C(ℤ_[p], E)) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ • g ξ, by fun_prop⟩ =
      (2 / (1 + q)) • PadicInt.fermionicQIntegral p hp2 q hq g := by
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have htwo : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have h2t : (1 + (1 : K)) ≠ 0 := by rwa [one_add_one_eq_two]
  have hcoeff : Tendsto (fun N : ℕ ↦ (2 : K) / (1 + q ^ (p ^ N))) atTop (𝓝 (1 : K)) := by
    have h := (tendsto_const_nhds (x := (2 : K))).div
      ((tendsto_const_nhds (x := (1 : K))).add (PadicInt.tendsto_pow_pow_prime (p := p) hq)) h2t
    rw [one_add_one_eq_two, div_self htwo] at h; exact h
  let h : C(ℤ_[p], E) := ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ • g ξ, by fun_prop⟩
  have hlim1 := (PadicInt.tendsto_fermionicQSum hp2 hq g).const_smul (2 / (1 + q))
  have hlim2 := hcoeff.smul (PadicInt.tendsto_fermionicSum (K := K) hp2 h)
  rw [one_smul] at hlim2
  refine tendsto_nhds_unique (hlim2.congr fun N ↦ ?_) hlim1
  rw [PadicInt.fermionicQSum_def, smul_smul, div_mul_div_cancel₀ hq1]
  congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [ContinuousMap.coe_mk, PadicInt.padicQPow_natCast, smul_smul, ← mul_pow, neg_one_mul]

/-- Kim's bridge (scalar $K$-valued form): $I_{-1}(q^\cdot g) = \frac{2}{1 + q} I_{-q}(g)$. -/
theorem fermionicIntegral_padicQPow_mul [CompleteSpace K] (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (g : C(ℤ_[p], K)) :
    PadicInt.fermionicIntegral p hp2 (K := K) (PadicInt.padicQPow p q hq * g) =
      (2 / (1 + q)) • PadicInt.fermionicQIntegral p hp2 q hq g :=
  fermionicIntegral_padicQPow_smul hp2 hq g

variable [CompleteSpace K]

/-- Moment representation at index $n + 1$:
$(n + 1) \int_{\mathbb{Z}_p} q^\xi (x + \xi)^n\,d\mu_{-1}(\xi) = G_{n+1, q}(x)$. -/
theorem eq_108_qGenocchiPoly_succ (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦
          PadicInt.padicQPow p q hq ξ * (x + TauCeti.padicIntAlgebraMap p K ξ) ^ n, by fun_prop⟩ =
      (qGenocchiPoly q (n + 1)).eval x := by
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  let g : C(ℤ_[p], K) := ⟨fun ξ : ℤ_[p] ↦ (x + TauCeti.padicIntAlgebraMap p K ξ) ^ n, by fun_prop⟩
  have hmul : (⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
      (x + TauCeti.padicIntAlgebraMap p K ξ) ^ n, by fun_prop⟩ : C(ℤ_[p], K)) =
      PadicInt.padicQPow p q hq * g := rfl
  rw [hmul, fermionicIntegral_padicQPow_mul hp2 hq g, smul_eq_mul,
    PadicInt.fermionicQIntegral_const_add_pow hp2 hq x n,
    eval_qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 x n]; ring

/-- Moment representation for all $n \in \mathbb{N}$. -/
theorem eq_108_qGenocchiPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (x : K) (n : ℕ) :
    (n : K) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
            (x + TauCeti.padicIntAlgebraMap p K ξ) ^ (n - 1), by fun_prop⟩ =
      (qGenocchiPoly q n).eval x := by
  cases n with
  | zero => simp
  | succ m => simpa only [Nat.add_sub_cancel] using eq_108_qGenocchiPoly_succ hp2 hq x m

/-- Moment representation for $q$-Genocchi numbers ($x = 0$). -/
theorem eq_108_qGenocchiNumber (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    (n : K) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
            TauCeti.padicIntAlgebraMap p K ξ ^ (n - 1), by fun_prop⟩ = qGenocchiNumber q n := by
  have h := eq_108_qGenocchiPoly hp2 hq (0 : K) n
  simpa only [zero_add, eval_zero_qGenocchiPoly] using h

/-- Analytic `Padic.qPow` form of the moment representation on `‖1 - q‖ < Padic.expRadius p`. -/
theorem eq_108_qGenocchiPoly_qPow (hp2 : p ≠ 2) {q : K} (hq : ‖1 - q‖ < Padic.expRadius p)
    (x : K) (n : ℕ) :
    (n : K) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ Padic.qPow q (TauCeti.padicIntAlgebraMap p K ξ) *
            (x + TauCeti.padicIntAlgebraMap p K ξ) ^ (n - 1), by
          have hq' : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
          have heq : (fun ξ : ℤ_[p] ↦ Padic.qPow q (TauCeti.padicIntAlgebraMap p K ξ) *
                (x + TauCeti.padicIntAlgebraMap p K ξ) ^ (n - 1)) = fun ξ : ℤ_[p] ↦
              PadicInt.padicQPow p q hq' ξ * (x + TauCeti.padicIntAlgebraMap p K ξ) ^ (n - 1) := by
            ext ξ; rw [TauCeti.padicIntAlgebraMap_apply, Padic.qPow_eq_padicQPow hq ξ]
          rw [heq]; fun_prop⟩ = (qGenocchiPoly q n).eval x := by
  have hq' : ‖q - 1‖ < 1 := by rw [norm_sub_rev]; exact hq.trans Padic.expRadius_lt_one
  refine Eq.trans ?_ (eq_108_qGenocchiPoly hp2 hq' x n)
  congr 2; ext ξ; rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    TauCeti.padicIntAlgebraMap_apply, Padic.qPow_eq_padicQPow hq ξ]

end FermionicAndMoments

end PadicIntegralBridges

/-! ### 4. Formal, $p$-adic, and complex exponential generating functions -/

section FormalGeneratingSeries

section SeriesBasic

variable {F : Type*} [Field F]

/-- Formal exponential generating series $\sum_{n=0}^\infty \frac{G_{n, q}}{n!} X^n$. -/
noncomputable def qGenocchiSeries (q : F) : F⟦X⟧ :=
  PowerSeries.mk fun n ↦ qGenocchiNumber q n / (n.factorial : F)

/-- Definitional formula for `qGenocchiSeries`. -/
theorem qGenocchiSeries_def (q : F) :
    qGenocchiSeries q = PowerSeries.mk fun n ↦ qGenocchiNumber q n / (n.factorial : F) := rfl

/-- Extracting the $n$-th coefficient of `qGenocchiSeries q`. -/
@[simp, grind =] theorem coeff_qGenocchiSeries (q : F) (n : ℕ) :
    PowerSeries.coeff n (qGenocchiSeries q) = qGenocchiNumber q n / (n.factorial : F) :=
  PowerSeries.coeff_mk n _

/-- Constant term of `qGenocchiSeries q`: $[X^0]\mathcal{G}_q(X) = 0$. -/
@[simp, grind =] theorem constantCoeff_qGenocchiSeries (q : F) :
    PowerSeries.constantCoeff (qGenocchiSeries q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qGenocchiSeries, qGenocchiNumber_zero,
    zero_div]

/-- Formal exponential generating series $\sum_{n=0}^\infty \frac{G_{n, q}(x)}{n!} X^n$. -/
noncomputable def qGenocchiPolySeries (q x : F) : F⟦X⟧ :=
  PowerSeries.mk fun n ↦ (qGenocchiPoly q n).eval x / (n.factorial : F)

/-- Definitional formula for `qGenocchiPolySeries`. -/
theorem qGenocchiPolySeries_def (q x : F) :
    qGenocchiPolySeries q x =
      PowerSeries.mk fun n ↦ (qGenocchiPoly q n).eval x / (n.factorial : F) := rfl

/-- Extracting the $n$-th coefficient of `qGenocchiPolySeries q x`. -/
@[simp, grind =] theorem coeff_qGenocchiPolySeries (q x : F) (n : ℕ) :
    PowerSeries.coeff n (qGenocchiPolySeries q x) =
      (qGenocchiPoly q n).eval x / (n.factorial : F) := PowerSeries.coeff_mk n _

/-- Constant term of `qGenocchiPolySeries q x`: $[X^0]\mathcal{G}_q(x; X) = 0$. -/
@[simp, grind =] theorem constantCoeff_qGenocchiPolySeries (q x : F) :
    PowerSeries.constantCoeff (qGenocchiPolySeries q x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qGenocchiPolySeries, qGenocchiPoly_zero,
    Polynomial.eval_zero, zero_div]

/-- Specializing `qGenocchiPolySeries q x` at $x = 0$ recovers `qGenocchiSeries q`. -/
@[simp, grind =] theorem qGenocchiPolySeries_zero_right (q : F) :
    qGenocchiPolySeries q 0 = qGenocchiSeries q := by
  ext n; rw [coeff_qGenocchiPolySeries, coeff_qGenocchiSeries, eval_zero_qGenocchiPoly]

end SeriesBasic

section SeriesMap

variable {F L : Type*} [Field F] [Field L]

/-- Every field homomorphism preserves `qGenocchiSeries`. -/
@[simp, grind =] theorem map_qGenocchiSeries (φ : F →+* L) (q : F) :
    PowerSeries.map φ (qGenocchiSeries q) = qGenocchiSeries (φ q) := by
  ext n; rw [PowerSeries.coeff_map, coeff_qGenocchiSeries, coeff_qGenocchiSeries, map_div₀,
    map_qGenocchiNumber, map_natCast]

/-- Every field homomorphism preserves `qGenocchiPolySeries`. -/
@[simp, grind =] theorem map_qGenocchiPolySeries (φ : F →+* L) (q x : F) :
    PowerSeries.map φ (qGenocchiPolySeries q x) = qGenocchiPolySeries (φ q) (φ x) := by
  ext n; rw [PowerSeries.coeff_map, coeff_qGenocchiPolySeries, coeff_qGenocchiPolySeries, map_div₀,
    ← Polynomial.eval_map_apply, map_qGenocchiPoly, map_natCast]

end SeriesMap

section FormalIdentities

open Finset

variable {F : Type*} [Field F] [CharZero F]

private lemma coeff_exp_field (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp F) = 1 / (n.factorial : F) := by
  rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]

private lemma coeff_rescale_exp_field (c : F) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.exp F)) =
      c ^ n / (n.factorial : F) := by
  rw [PowerSeries.coeff_rescale, coeff_exp_field, mul_one_div]

private lemma factorial_mul_coeff_mul (f g : F⟦X⟧) (n : ℕ) :
    (n.factorial : F) * PowerSeries.coeff n (f * g) = ∑ i ∈ range (n + 1),
      (n.choose i : F) * ((i.factorial : F) * PowerSeries.coeff i f) *
        (((n - i).factorial : F) * PowerSeries.coeff (n - i) g) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfac : (n.factorial : F) = (n.choose i : F) * (i.factorial : F) *
      ((n - i).factorial : F) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)).symm
  rw [hfac]; ring

/-- Exponential factorization $\mathcal{G}_q(x; X) = \mathcal{G}_q(X) \exp(x X)$. -/
theorem qGenocchiPolySeries_eq_qGenocchiSeries_mul_rescale_exp (q x : F) :
    qGenocchiPolySeries q x = qGenocchiSeries q * PowerSeries.rescale x (PowerSeries.exp F) := by
  ext n; have hfn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfn
  rw [coeff_qGenocchiPolySeries, mul_div_cancel₀ _ hfn, factorial_mul_coeff_mul,
    eval_qGenocchiPoly_eq_sum_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_qGenocchiSeries, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)),
    coeff_rescale_exp_field,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i)))]

/-- Translation law $\mathcal{G}_q(x + y; X) = \mathcal{G}_q(x; X) \exp(y X)$. -/
theorem qGenocchiPolySeries_add (q x y : F) :
    qGenocchiPolySeries q (x + y) =
      qGenocchiPolySeries q x * PowerSeries.rescale y (PowerSeries.exp F) := by
  rw [qGenocchiPolySeries_eq_qGenocchiSeries_mul_rescale_exp q (x + y),
    qGenocchiPolySeries_eq_qGenocchiSeries_mul_rescale_exp q x, mul_assoc,
    PowerSeries.exp_mul_exp_eq_exp_add]

/-- Frobenius–Euler power-series bridge for `qGenocchiSeries`. -/
theorem qGenocchiSeries_eq_C_mul_X_mul_frobeniusEuler {q : F} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) :
    qGenocchiSeries q =
      PowerSeries.C (2 / (1 + q)) * PowerSeries.X * PowerSeries.frobeniusEuler (-q⁻¹) := by
  ext n; rw [mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_frobeniusEuler, coeff_qGenocchiSeries,
      qGenocchiNumber_eq_mul_frobeniusEuler hq0 hq1 m, Nat.factorial_succ]
    have hm1 : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hq1, hm1]

/-- Frobenius–Euler power-series bridge for `qGenocchiPolySeries`. -/
theorem qGenocchiPolySeries_eq_C_mul_X_mul_frobeniusEulerPoly {q : F} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : F) :
    qGenocchiPolySeries q x =
      PowerSeries.C (2 / (1 + q)) * PowerSeries.X * PowerSeries.frobeniusEulerPoly (-q⁻¹) x := by
  rw [qGenocchiPolySeries_eq_qGenocchiSeries_mul_rescale_exp,
    qGenocchiSeries_eq_C_mul_X_mul_frobeniusEuler hq0 hq1, mul_assoc, mul_assoc,
    ← PowerSeries.frobeniusEulerPoly_eq_frobeniusEuler_mul_rescale_exp, ← mul_assoc]

/-- Formal functional equation $(q \exp(X) + 1)\, \mathcal{G}_q(X) = 2 X$ for $1 + q \neq 0$. -/
theorem C_mul_exp_add_one_mul_qGenocchiSeries {q : F} (hq1 : 1 + q ≠ 0) :
    (PowerSeries.C q * PowerSeries.exp F + 1) * qGenocchiSeries q = 2 • PowerSeries.X := by
  ext n; have hn : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hn
  rw [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, one_mul, mul_add, ← mul_assoc,
    mul_comm (n.factorial : F) q, mul_assoc, factorial_mul_coeff_mul, coeff_qGenocchiSeries,
    mul_div_cancel₀ _ hn, map_nsmul, PowerSeries.coeff_X]
  have hsum : (∑ i ∈ range (n + 1), (n.choose i : F) *
        ((i.factorial : F) * PowerSeries.coeff i (PowerSeries.exp F)) *
          (((n - i).factorial : F) * PowerSeries.coeff (n - i) (qGenocchiSeries q))) =
      ∑ i ∈ range (n + 1), (n.choose i : F) * qGenocchiNumber q i := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, coeff_exp_field,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))), mul_one,
      coeff_qGenocchiSeries,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (n - i)))),
      Nat.sub_sub_self hin, Nat.choose_symm hin]
  rw [hsum, qGenocchiNumber_umbral hq1 n]; rcases eq_or_ne n 1 with rfl | hn1 <;> [simp; simp [hn1]]

/-- Formal functional equation $(q \exp(X) + 1)\, \mathcal{G}_q(x; X) = 2 X \exp(x X)$ for
$1 + q \neq 0$. -/
theorem C_mul_exp_add_one_mul_qGenocchiPolySeries {q : F} (hq1 : 1 + q ≠ 0) (x : F) :
    (PowerSeries.C q * PowerSeries.exp F + 1) * qGenocchiPolySeries q x =
      (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp F) := by
  rw [qGenocchiPolySeries_eq_qGenocchiSeries_mul_rescale_exp, ← mul_assoc,
    C_mul_exp_add_one_mul_qGenocchiSeries hq1]

/-- Formal difference equation $q\, \mathcal{G}_q(x + 1; X) + \mathcal{G}_q(x; X) = 2 X \exp(x X)$
for $1 + q \neq 0$. -/
theorem qGenocchiPolySeries_add_one_add {q : F} (hq1 : 1 + q ≠ 0) (x : F) :
    PowerSeries.C q * qGenocchiPolySeries q (x + 1) + qGenocchiPolySeries q x =
      (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp F) := by
  have hexp1 : PowerSeries.rescale (1 : F) (PowerSeries.exp F) = PowerSeries.exp F := by
    ext n; rw [coeff_rescale_exp_field, one_pow, coeff_exp_field]
  have hcalc : PowerSeries.C q * qGenocchiPolySeries q (x + 1) + qGenocchiPolySeries q x =
      (PowerSeries.C q * PowerSeries.exp F + 1) * qGenocchiPolySeries q x := by
    rw [qGenocchiPolySeries_add, hexp1]; ring
  rw [hcalc, C_mul_exp_add_one_mul_qGenocchiPolySeries hq1 x]

end FormalIdentities

section SeriesOneLeft

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- Specialization at $q = 1$: `qGenocchiSeries 1 = PowerSeries.genocchi F`. -/
@[simp, grind =] theorem qGenocchiSeries_one_left :
    qGenocchiSeries (1 : F) = PowerSeries.genocchi F := by
  ext n; rw [coeff_qGenocchiSeries, PowerSeries.coeff_genocchi, qGenocchiNumber_one_left,
    map_div₀, map_natCast]

/-- Specialization at $q = 1$: `qGenocchiPolySeries 1 x = PowerSeries.genocchiPoly x`. -/
@[simp, grind =] theorem qGenocchiPolySeries_one_left (x : F) :
    qGenocchiPolySeries (1 : F) x = PowerSeries.genocchiPoly x := by
  ext n; rw [coeff_qGenocchiPolySeries, PowerSeries.coeff_genocchiPoly, eval_qGenocchiPoly_one_left,
    Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]

end SeriesOneLeft

end FormalGeneratingSeries

section PadicGeneratingFunction

open Filter

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_padicIntAlgebraMap_mul_lt_expRadius {t : K} (ht : ‖t‖ < Padic.expRadius p)
    (ξ : ℤ_[p]) : ‖TauCeti.padicIntAlgebraMap p K ξ * t‖ < Padic.expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg t) (TauCeti.norm_padicIntAlgebraMap_le_one ξ)).trans_lt
    ht

/-- Continuity of $\xi \mapsto q^\xi \exp((x + \xi) t)$ on $\mathbb{Z}_p$ for
$\lVert q - 1 \rVert < 1$, $\lVert t \rVert < r_p$, and $\lVert x t \rVert < r_p$. -/
theorem continuous_padicQPow_mul_exp {q x t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    Continuous (fun ξ : ℤ_[p] ↦
      PadicInt.padicQPow p q hq ξ * Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t)) := by
  have heq : (fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
        Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t)) = fun ξ : ℤ_[p] ↦
      Padic.exp (x * t) * (PadicInt.padicQPow p q hq ξ * PadicInt.padicExpLinear p t ht ξ) := by
    ext ξ; rw [add_mul, Padic.exp_add hxt (norm_padicIntAlgebraMap_mul_lt_expRadius ht ξ),
      PadicInt.padicExpLinear_apply]; ring
  rw [heq]; fun_prop

/-- Fermionic $p$-adic integral evaluation of the $q$-Genocchi exponential kernel. -/
theorem fermionicIntegral_padicQPow_mul_exp (hp2 : p ≠ 2) {q x t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    t * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
            Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t),
          continuous_padicQPow_mul_exp hq ht hxt⟩ =
      (2 * t / (q * Padic.exp t + 1)) * Padic.exp (x * t) := by
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hden : q * Padic.exp t + 1 ≠ 0 := PadicInt.q_mul_exp_add_one_ne_zero hp2 hq ht
  let f : C(ℤ_[p], K) := PadicInt.padicExpLinear p t ht
  let g : C(ℤ_[p], K) := ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
      Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t),
    continuous_padicQPow_mul_exp hq ht hxt⟩
  have hg : g = Padic.exp (x * t) • (PadicInt.padicQPow p q hq * f) := by
    ext ξ; change PadicInt.padicQPow p q hq ξ *
        Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t) =
      Padic.exp (x * t) * (PadicInt.padicQPow p q hq ξ * f ξ)
    rw [add_mul, Padic.exp_add hxt (norm_padicIntAlgebraMap_mul_lt_expRadius ht ξ),
      PadicInt.padicExpLinear_apply]; ring
  change t * PadicInt.fermionicIntegral p hp2 (K := K) g = _
  rw [hg, map_smul, smul_eq_mul, fermionicIntegral_padicQPow_mul hp2 hq f, smul_eq_mul,
    PadicInt.fermionicQIntegral_padicExpLinear hp2 hq ht]; field_simp [hq1, hden]

/-- Absolute summability of the $p$-adic $q$-Genocchi polynomial exponential generating series. -/
theorem summable_norm_eval_qGenocchiPoly_div_factorial_padic (hp2 : p ≠ 2) {q x t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    Summable (fun n : ℕ ↦ ‖(qGenocchiPoly q n).eval x * t ^ n / (n.factorial : K)‖) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hmax : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul, ← norm_mul]; exact max_lt ht hxt
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦
      ‖2 * t / (1 + q)‖ * (max 1 ‖x‖ * ‖t‖ / Padic.expRadius p) ^ m)
    ((summable_geometric_of_lt_one (div_nonneg (mul_nonneg (le_max_of_le_left zero_le_one)
      (norm_nonneg t)) Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr hmax)).mul_left
      ‖2 * t / (1 + q)‖) fun m ↦ ?_
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [norm_norm, eval_qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 x m, Nat.factorial_succ,
    pow_succ', Nat.cast_mul, show (2 * ((m + 1 : ℕ) : K) / (1 + q)) *
      (Polynomial.frobeniusEuler (-q⁻¹) m).eval x * (t * t ^ m) /
      (((m + 1 : ℕ) : K) * (m.factorial : K)) = (2 * t / (1 + q)) *
      ((Polynomial.frobeniusEuler (-q⁻¹) m).eval x * (t ^ m / (m.factorial : K))) by
      field_simp [hq1, hm1], norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hfe_le : ‖(Polynomial.frobeniusEuler (-q⁻¹) m).eval x‖ ≤ max 1 ‖x‖ ^ m := by
    let g : C(ℤ_[p], K) := ⟨fun ξ ↦ (x + TauCeti.padicIntAlgebraMap p K ξ) ^ m, by fun_prop⟩
    rw [← PadicInt.fermionicQIntegral_const_add_pow hp2 hq x m]
    refine (PadicInt.norm_fermionicQIntegral_le hp2 hq g).trans
      ((ContinuousMap.norm_le _ (pow_nonneg (le_max_of_le_left zero_le_one) m)).mpr fun ξ ↦ ?_)
    rw [ContinuousMap.coe_mk, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _)
        ((TauCeti.norm_padicIntAlgebraMap_le_one ξ).trans (le_max_left _ _)))) m
  have hpow_le : ‖t ^ m / (m.factorial : K)‖ ≤ (‖t‖ / Padic.expRadius p) ^ m := by
    rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
      show ‖t‖ ^ m * ‖(m.factorial : K)⁻¹‖ = (‖t‖ ^ m / Padic.expRadius p ^ m) *
        (‖(m.factorial : K)⁻¹‖ * Padic.expRadius p ^ m) by field_simp [Padic.expRadius_pos.ne']]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (norm_nonneg t) m)
      (pow_nonneg Padic.expRadius_pos.le m))
      (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) m)
  exact (mul_le_mul hfe_le hpow_le (norm_nonneg _)
    (pow_nonneg (le_max_of_le_left zero_le_one) m)).trans_eq (by rw [← mul_pow]; congr 1; ring)

/-- Convergent $p$-adic exponential generating series of the $q$-Genocchi polynomials. -/
theorem hasSum_eval_qGenocchiPoly_div_factorial_padic (hp2 : p ≠ 2) {q x t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : K))
      ((2 * t / (q * Padic.exp t + 1)) * Padic.exp (x * t)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  have hden : q * Padic.exp t + 1 ≠ 0 := PadicInt.q_mul_exp_add_one_ne_zero hp2 hq ht
  have hfe := (PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial hp2 hq ht hxt).mul_left
    (2 * t / (1 + q))
  have hrhs : (2 * t / (1 + q)) *
      ((1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (x * t)) =
      (2 * t / (q * Padic.exp t + 1)) * Padic.exp (x * t) := by
    have hfe_den : Padic.exp t + q⁻¹ ≠ 0 := by
      intro h0; apply hden; have := congr_arg (q * ·) h0
      rw [mul_add, mul_inv_cancel₀ hq0, mul_zero] at this; exact this
    rw [inv_neg, sub_neg_eq_add, sub_neg_eq_add]; field_simp [hq0, hq1, hden, hfe_den]; ring
  rw [hrhs] at hfe; refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, qGenocchiPoly_zero, Polynomial.eval_zero, zero_mul, zero_div, sub_zero]
  refine hfe.congr_fun fun m ↦ ?_
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [eval_qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 x m, Nat.factorial_succ, pow_succ',
    Nat.cast_mul]; field_simp [hq1, hm1]

/-- `tsum` evaluation of the $p$-adic exponential generating series. -/
theorem tsum_eval_qGenocchiPoly_div_factorial_padic (hp2 : p ≠ 2) {q x t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    (∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : K)) =
      (2 * t / (q * Padic.exp t + 1)) * Padic.exp (x * t) :=
  (hasSum_eval_qGenocchiPoly_div_factorial_padic hp2 hq ht hxt).tsum_eq

/-- Convergent $p$-adic exponential generating series of $q$-Genocchi numbers ($x = 0$). -/
theorem hasSum_qGenocchiNumber_div_factorial_padic (hp2 : p ≠ 2) {q t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ qGenocchiNumber q n * t ^ n / (n.factorial : K))
      (2 * t / (q * Padic.exp t + 1)) := by
  have h := hasSum_eval_qGenocchiPoly_div_factorial_padic hp2 hq ht (x := (0 : K))
    (by simpa [zero_mul] using (norm_nonneg t).trans_lt ht)
  simpa only [eval_zero_qGenocchiPoly, zero_mul, Padic.exp_zero, mul_one] using h

/-- Full $p$-adic generating identity:
$t \int_{\mathbb{Z}_p} q^\xi \exp(t(x + \xi))\,d\mu_{-1}(\xi) =
\sum_{n=0}^\infty G_{n,q}(x) \frac{t^n}{n!} = \frac{2 t}{q \exp(t) + 1} \exp(x t)$. -/
theorem eq_100_padic_qGenocchiPoly (hp2 : p ≠ 2) {q x t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    t * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun ξ : ℤ_[p] ↦ PadicInt.padicQPow p q hq ξ *
            Padic.exp ((x + TauCeti.padicIntAlgebraMap p K ξ) * t),
          continuous_padicQPow_mul_exp hq ht hxt⟩ =
      (∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : K)) ∧
      (∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : K)) =
        (2 * t / (q * Padic.exp t + 1)) * Padic.exp (x * t) := by
  have hts := tsum_eval_qGenocchiPoly_div_factorial_padic hp2 hq ht hxt
  exact ⟨(fermionicIntegral_padicQPow_mul_exp hp2 hq ht hxt).trans hts.symm, hts⟩

end PadicGeneratingFunction

section ComplexGeneratingKernel

open Filter Topology

/-- Complex exponential generating kernel $\mathcal{F}_q(x, t) = \frac{2 t}{q e^t + 1} e^{x t}$. -/
noncomputable def qGenocchiGenKernel (q x t : ℂ) : ℂ :=
  (2 * t) / (q * Complex.exp t + 1) * Complex.exp (x * t)

/-- Definitional unfolding of `qGenocchiGenKernel`. -/
theorem qGenocchiGenKernel_def (q x t : ℂ) :
    qGenocchiGenKernel q x t = (2 * t) / (q * Complex.exp t + 1) * Complex.exp (x * t) := rfl

/-- Specialization at $x = 0$: $\mathcal{F}_q(0, t) = \frac{2 t}{q e^t + 1}$. -/
@[simp, grind =] theorem qGenocchiGenKernel_zero_left (q t : ℂ) :
    qGenocchiGenKernel q 0 t = (2 * t) / (q * Complex.exp t + 1) := by simp [qGenocchiGenKernel_def]

/-- Evaluation at $t = 0$: $\mathcal{F}_q(x, 0) = 0$. -/
@[simp, grind =] theorem qGenocchiGenKernel_zero_right (q x : ℂ) :
    qGenocchiGenKernel q x 0 = 0 := by simp [qGenocchiGenKernel_def]

/-- Exponential factorization $\mathcal{F}_q(x, t) = \mathcal{F}_q(0, t)\, e^{x t}$. -/
theorem qGenocchiGenKernel_eq_zero_left_mul_exp (q x t : ℂ) :
    qGenocchiGenKernel q x t = qGenocchiGenKernel q 0 t * Complex.exp (x * t) := by
  simp [qGenocchiGenKernel_def]

/-- Frobenius–Euler kernel bridge for $q \neq 0$ and $1 + q \neq 0$. -/
theorem qGenocchiGenKernel_eq_mul_frobeniusEulerGenKernel {q : ℂ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x t : ℂ) :
    qGenocchiGenKernel q x t = (2 * t / (1 + q)) * frobeniusEulerGenKernel (-q⁻¹) x t := by
  rw [qGenocchiGenKernel_def, frobeniusEulerGenKernel_def]
  by_cases hden : q * Complex.exp t + 1 = 0
  · have hden' : Complex.exp t - -q⁻¹ = 0 := by
      have h := congr_arg (q⁻¹ * ·) hden
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul, mul_one, mul_zero] at h
      simpa [sub_neg_eq_add] using h
    simp [hden, hden']
  · have hden' : Complex.exp t - -q⁻¹ ≠ 0 := by
      intro h0; apply hden; have h := congr_arg (q * ·) h0
      rw [mul_sub, mul_neg, mul_inv_cancel₀ hq0, sub_neg_eq_add, mul_zero] at h; exact h
    field_simp [hq0, hq1, hden, hden']; ring

/-- Functional equation $(q e^t + 1) \mathcal{F}_q(x, t) = 2 t e^{x t}$ for $q e^t + 1 \neq 0$. -/
theorem q_mul_exp_add_one_mul_qGenocchiGenKernel (q x : ℂ) {t : ℂ}
    (ht : q * Complex.exp t + 1 ≠ 0) :
    (q * Complex.exp t + 1) * qGenocchiGenKernel q x t = 2 * t * Complex.exp (x * t) := by
  rw [qGenocchiGenKernel_def]; field_simp [ht]

/-- Difference identity $q \mathcal{F}_q(x + 1, t) + \mathcal{F}_q(x, t) = 2 t e^{x t}$ for
$q e^t + 1 \neq 0$. -/
theorem q_mul_qGenocchiGenKernel_add_one (q x : ℂ) {t : ℂ} (ht : q * Complex.exp t + 1 ≠ 0) :
    q * qGenocchiGenKernel q (x + 1) t + qGenocchiGenKernel q x t =
      2 * t * Complex.exp (x * t) := by
  rw [qGenocchiGenKernel_eq_zero_left_mul_exp q (x + 1) t,
    qGenocchiGenKernel_eq_zero_left_mul_exp q x t, add_mul, Complex.exp_add, one_mul]
  have hfac : q * (qGenocchiGenKernel q 0 t * (Complex.exp (x * t) * Complex.exp t)) +
      qGenocchiGenKernel q 0 t * Complex.exp (x * t) =
      (q * Complex.exp t + 1) * qGenocchiGenKernel q x t := by
    rw [qGenocchiGenKernel_eq_zero_left_mul_exp q x t]; ring
  rw [hfac, q_mul_exp_add_one_mul_qGenocchiGenKernel q x ht]

/-- Complex differentiability of $t \mapsto \mathcal{F}_q(x, t)$ where $q e^t + 1 \neq 0$. -/
theorem differentiableAt_qGenocchiGenKernel (q x : ℂ) {t : ℂ} (ht : q * Complex.exp t + 1 ≠ 0) :
    DifferentiableAt ℂ (qGenocchiGenKernel q x) t := by
  change DifferentiableAt ℂ
    (fun w : ℂ ↦ (2 * w) / (q * Complex.exp w + 1) * Complex.exp (x * w)) t
  exact (((differentiableAt_const 2).mul differentiableAt_id).div
    (((differentiableAt_const q).mul Complex.differentiableAt_exp).add (differentiableAt_const 1))
    ht).mul (Complex.differentiableAt_exp.comp t
      ((differentiableAt_const x).mul differentiableAt_id))

/-- Complex differentiability on any set avoiding $q e^w + 1 = 0$. -/
theorem differentiableOn_qGenocchiGenKernel (q x : ℂ) {s : Set ℂ}
    (hs : ∀ w ∈ s, q * Complex.exp w + 1 ≠ 0) : DifferentiableOn ℂ (qGenocchiGenKernel q x) s :=
  fun w hw ↦ (differentiableAt_qGenocchiGenKernel q x (hs w hw)).differentiableWithinAt

/-- Analyticity of $t \mapsto \mathcal{F}_q(x, t)$ at any $t$ where $q e^t + 1 \neq 0$. -/
theorem analyticAt_qGenocchiGenKernel_of_ne_zero (q x : ℂ) {t : ℂ}
    (ht : q * Complex.exp t + 1 ≠ 0) : AnalyticAt ℂ (qGenocchiGenKernel q x) t := by
  have hopen : IsOpen {w : ℂ | q * Complex.exp w + 1 ≠ 0} :=
    isOpen_ne.preimage ((continuous_const.mul Complex.continuous_exp).add continuous_const)
  exact (differentiableOn_qGenocchiGenKernel q x (s := {w : ℂ | q * Complex.exp w + 1 ≠ 0})
    fun _ hw ↦ hw).analyticAt (hopen.mem_nhds ht)

/-- Analyticity of $t \mapsto \mathcal{F}_q(x, t)$ at $t = 0$ whenever $1 + q \neq 0$. -/
theorem analyticAt_qGenocchiGenKernel {q : ℂ} (hq1 : 1 + q ≠ 0) (x : ℂ) :
    AnalyticAt ℂ (qGenocchiGenKernel q x) 0 :=
  analyticAt_qGenocchiGenKernel_of_ne_zero q x (by simpa [add_comm] using hq1)

/-- On any open ball $B(0, r) \subset \mathbb{C}$ avoiding $q e^w + 1 = 0$, the exponential
generating series $\sum_{n=0}^\infty G_{n, q}(x) \frac{t^n}{n!}$ converges to
$\mathcal{F}_q(x, t)$. -/
theorem hasSum_eval_qGenocchiPoly_div_factorial_of_ball (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r) :
    HasSum (fun n : ℕ ↦ (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ))
      (qGenocchiGenKernel q x t) := by
  have hq1 : 1 + q ≠ 0 := by
    have h0 := hr 0 (Metric.mem_ball_self ((norm_nonneg t).trans_lt ht)); simpa [add_comm] using h0
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [qGenocchiGenKernel_def, zero_mul, zero_add, div_one]
    have hexp : HasSum (fun m : ℕ ↦ (x * t) ^ m / (m.factorial : ℂ)) (Complex.exp (x * t)) := by
      simpa [div_eq_mul_inv, smul_eq_mul] using
        (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (x * t))
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one, qGenocchiPoly_zero, Polynomial.eval_zero, zero_mul, zero_div,
      sub_zero]
    refine (hexp.mul_left (2 * t)).congr_fun fun m ↦ ?_
    rw [qGenocchiPoly_zero_left_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.factorial_succ, pow_succ', Nat.cast_mul, mul_pow]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm1]
  · have hr_fe : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp w ≠ -q⁻¹ := fun w hw heq ↦
      hr w hw (by rw [heq, mul_neg, mul_inv_cancel₀ hq0, neg_add_cancel])
    have hfe := (hasSum_eval_frobeniusEuler_div_factorial_of_ball (neg_inv_ne_one hq0 hq1) x
      hr_fe ht).mul_left (2 * t / (1 + q))
    rw [← qGenocchiGenKernel_eq_mul_frobeniusEulerGenKernel hq0 hq1 x t] at hfe
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one, qGenocchiPoly_zero, Polynomial.eval_zero, zero_mul, zero_div,
      sub_zero]
    refine hfe.congr_fun fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [eval_qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 x m, Nat.factorial_succ, pow_succ',
      Nat.cast_mul]; field_simp [hq1, hm1]

/-- Absolute summability of the complex generating series on any open ball avoiding zeros of
$q e^w + 1$. -/
theorem summable_norm_eval_qGenocchiPoly_div_factorial_of_ball (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r) :
    Summable (fun n : ℕ ↦ ‖(qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ)‖) := by
  let r' : ℝ := (‖t‖ + r) / 2
  have htr' : ‖t‖ < r' := by dsimp only [r']; linarith
  have hr'r : r' < r := by dsimp only [r']; linarith
  have hr'pos : 0 < r' := (norm_nonneg t).trans_lt htr'
  have hs := (hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x hr (by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'pos] using hr'r :
      ‖(r' : ℂ)‖ < r)).summable
  have htend := hs.tendsto_atTop_zero.norm; rw [norm_zero] at htend
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * (‖t‖ / r') ^ n)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr'pos.le)
      ((div_lt_one hr'pos).mpr htr')).mul_left C) fun n ↦ ?_
  rw [norm_norm]
  have hCn : ‖(qGenocchiPoly q n).eval x * (r' : ℂ) ^ n / (n.factorial : ℂ)‖ ≤ C := hC ⟨n, rfl⟩
  have hpow : ‖(qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ)‖ =
      ‖(qGenocchiPoly q n).eval x * (r' : ℂ) ^ n / (n.factorial : ℂ)‖ * (‖t‖ / r') ^ n := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'pos]
    rw [div_mul_eq_mul_div, mul_assoc _ (r' ^ n), ← mul_pow, mul_div_cancel₀ _ hr'pos.ne']
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hCn (pow_nonneg (div_nonneg (norm_nonneg t) hr'pos.le) n)

/-- `tsum` evaluation of the complex generating series on any open ball avoiding $q e^w + 1 = 0$. -/
theorem tsum_eval_qGenocchiPoly_div_factorial_of_ball (q x : ℂ) {r : ℝ}
    (hr : ∀ w ∈ Metric.ball (0 : ℂ) r, q * Complex.exp w + 1 ≠ 0) {t : ℂ} (ht : ‖t‖ < r) :
    (∑' n : ℕ, (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ)) =
      qGenocchiGenKernel q x t :=
  (hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x hr ht).tsum_eq

private lemma iteratedDeriv_id_zero (i : ℕ) :
    iteratedDeriv i (id : ℂ → ℂ) 0 = if i = 1 then 1 else 0 := by
  cases i with
  | zero => simp
  | succ k => cases k with
    | zero => simp
    | succ m =>
      rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from deriv_id'',
        iteratedDeriv_const]; simp

private lemma iteratedDeriv_id_mul_succ_zero (f : ℂ → ℂ) (m : ℕ)
    (hf : ContDiffAt ℂ ((m + 1 : ℕ) : WithTop ℕ∞) f 0) :
    iteratedDeriv (m + 1) (fun t : ℂ ↦ t * f t) 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m f 0 := by
  have hmul := iteratedDeriv_mul (x := (0 : ℂ)) contDiffAt_id hf
  rw [Pi.mul_def] at hmul; change iteratedDeriv (m + 1) (fun x : ℂ ↦ id x * f x) 0 = _
  rw [hmul, Finset.sum_eq_single 1]
  · rw [Nat.choose_one_right, iteratedDeriv_id_zero, ite_eq_left rfl, mul_one,
      Nat.add_sub_cancel]
  · intro i _ hi; rw [iteratedDeriv_id_zero, ite_eq_right hi, mul_zero, zero_mul]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- At $t = 0$, the $k$-th complex derivative of `qGenocchiGenKernel q x` equals
`(qGenocchiPoly q k).eval x` whenever $1 + q \neq 0$. -/
theorem iteratedDeriv_qGenocchiGenKernel_zero {q : ℂ} (hq1 : 1 + q ≠ 0) (x : ℂ) (k : ℕ) :
    iteratedDeriv k (qGenocchiGenKernel q x) 0 = (qGenocchiPoly q k).eval x := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hfn : qGenocchiGenKernel 0 x = fun t : ℂ ↦ t * (2 * Complex.exp (x * t)) := by
      ext t; simp [qGenocchiGenKernel_def]; ring
    have hcd2 : ContDiffAt ℂ ((k : ℕ) : WithTop ℕ∞) (fun w : ℂ ↦ 2 * Complex.exp (x * w)) 0 :=
      (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
    rw [hfn]; cases k with
    | zero => simp
    | succ m =>
      have hexp : ∀ r : ℕ, iteratedDeriv r (fun w : ℂ ↦ Complex.exp (x * w)) =
          fun w ↦ x ^ r * Complex.exp (x * w) := fun r ↦ by
        induction r with
        | zero => ext w; simp
        | succ r ih =>
          rw [iteratedDeriv_succ, ih]; ext w
          have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (x * z)) (Complex.exp (x * w) * x) w := by
            simpa only [mul_one] using ((hasDerivAt_id' w).const_mul x).cexp
          exact ((hd.const_mul (x ^ r)).congr_deriv (by rw [pow_succ]; ring)).deriv
      rw [iteratedDeriv_id_mul_succ_zero _ m hcd2,
        show (fun w : ℂ ↦ 2 * Complex.exp (x * w)) = (2 : ℂ) • (fun w ↦ Complex.exp (x * w))
          from rfl, iteratedDeriv_const_smul_field, hexp m, qGenocchiPoly_zero_left_succ,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul]
      dsimp only; rw [mul_zero, Complex.exp_zero, mul_one]; push_cast; ring
  · have hfn : qGenocchiGenKernel q x =
        fun t : ℂ ↦ t * ((2 / (1 + q)) * frobeniusEulerGenKernel (-q⁻¹) x t) := by
      ext t; rw [qGenocchiGenKernel_eq_mul_frobeniusEulerGenKernel hq0 hq1 x t]; ring
    have hcd2 : ContDiffAt ℂ ((k : ℕ) : WithTop ℕ∞)
        (fun w : ℂ ↦ (2 / (1 + q)) * frobeniusEulerGenKernel (-q⁻¹) x w) 0 :=
      (contDiffAt_const.mul
        ((analyticAt_frobeniusEulerGenKernel (neg_inv_ne_one hq0 hq1) x).contDiffAt)).of_le le_top
    rw [hfn]; cases k with
    | zero => simp
    | succ m =>
      rw [iteratedDeriv_id_mul_succ_zero _ m hcd2,
        show (fun w : ℂ ↦ (2 / (1 + q)) * frobeniusEulerGenKernel (-q⁻¹) x w) =
          (2 / (1 + q)) • frobeniusEulerGenKernel (-q⁻¹) x from rfl,
        iteratedDeriv_const_smul_field,
        iteratedDeriv_frobeniusEulerGenKernel_zero (neg_inv_ne_one hq0 hq1) x m,
        eval_qGenocchiPoly_eq_mul_frobeniusEuler hq0 hq1 x m, smul_eq_mul]; ring

private lemma mul_exp_add_one_ne_zero_of_ball {q : ℂ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (frobeniusEulerGenRadius (-q⁻¹))) :
    q * Complex.exp w + 1 ≠ 0 := by
  intro heq; apply exp_ne_of_norm_lt_frobeniusEulerGenRadius (neg_inv_ne_one hq0 hq1)
    (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have h := congr_arg (q⁻¹ * ·) heq
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul, mul_one, mul_zero] at h
  exact add_eq_zero_iff_eq_neg.mp h

/-- Convergent Taylor expansion on `‖t‖ < frobeniusEulerGenRadius (-q⁻¹)`. -/
theorem hasSum_eval_qGenocchiPoly_div_factorial_of_norm_lt_radius {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < frobeniusEulerGenRadius (-q⁻¹)) :
    HasSum (fun n : ℕ ↦ (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ))
      (qGenocchiGenKernel q x t) :=
  hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_ball hq0 hq1 hw) ht

/-- Absolute summability on `‖t‖ < frobeniusEulerGenRadius (-q⁻¹)`. -/
theorem summable_norm_eval_qGenocchiPoly_div_factorial_of_norm_lt_radius {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) (x : ℂ) {t : ℂ} (ht : ‖t‖ < frobeniusEulerGenRadius (-q⁻¹)) :
    Summable (fun n : ℕ ↦ ‖(qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ)‖) :=
  summable_norm_eval_qGenocchiPoly_div_factorial_of_ball q x
    (fun _ hw ↦ mul_exp_add_one_ne_zero_of_ball hq0 hq1 hw) ht

/-- Convergent Taylor expansion for complex $q$-Genocchi numbers on
`‖t‖ < frobeniusEulerGenRadius (-q⁻¹)`. -/
theorem hasSum_qGenocchiNumber_div_factorial_of_norm_lt_radius {q : ℂ} (hq0 : q ≠ 0)
    (hq1 : 1 + q ≠ 0) {t : ℂ} (ht : ‖t‖ < frobeniusEulerGenRadius (-q⁻¹)) :
    HasSum (fun n : ℕ ↦ qGenocchiNumber q n * t ^ n / (n.factorial : ℂ))
      ((2 * t) / (q * Complex.exp t + 1)) := by
  simpa only [eval_zero_qGenocchiPoly, qGenocchiGenKernel_zero_left] using
    hasSum_eval_qGenocchiPoly_div_factorial_of_norm_lt_radius hq0 hq1 0 ht

private lemma complex_exp_ne_neg_one_of_norm_lt_pi {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Complex.exp z ≠ -1 := by
  intro heq; rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hz_eq : z = ((2 * k + 1 : ℤ) : ℂ) * Real.pi * Complex.I := by rw [hk]; push_cast; ring
  have hk_ge : (1 : ℝ) ≤ |(2 * k + 1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : (2 * k + 1 : ℤ) ≠ 0)
  have hnorm : ‖z‖ = |(2 * k + 1 : ℝ)| * Real.pi := by
    rw [hz_eq, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; push_cast; rfl
  linarith [le_mul_of_one_le_left Real.pi_pos.le hk_ge]

/-- Repaired complex generating-series theorem on `‖t‖ < Real.pi - ‖Complex.log q‖` for
$q \neq 0$. -/
theorem hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi {q : ℂ} (hq0 : q ≠ 0)
    (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi - ‖Complex.log q‖) :
    HasSum (fun n : ℕ ↦ (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℂ))
      (qGenocchiGenKernel q x t) := by
  refine hasSum_eval_qGenocchiPoly_div_factorial_of_ball q x (fun w hw heq ↦ ?_) ht
  have hw_lt : ‖w‖ < Real.pi - ‖Complex.log q‖ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  apply complex_exp_ne_neg_one_of_norm_lt_pi
    ((norm_add_le (Complex.log q) w).trans_lt (by linarith))
  rw [Complex.exp_add, Complex.exp_log hq0]; exact eq_neg_of_add_eq_zero_left heq

/-- Specialization at $q = 1$: classical Genocchi exponential generating series on
$\lVert t \rVert < \pi$. -/
theorem hasSum_eval_genocchi_div_factorial (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ ((Polynomial.genocchi n).map (algebraMap ℚ ℂ)).eval x * t ^ n /
        (n.factorial : ℂ)) (qGenocchiGenKernel 1 x t) := by
  have h := hasSum_eval_qGenocchiPoly_div_factorial_of_norm_log_add_lt_pi
    (q := (1 : ℂ)) one_ne_zero x (by simpa using ht)
  exact h.congr_fun fun n ↦ by rw [qGenocchiPoly_one_left]

end ComplexGeneratingKernel

/-! ### 5. Concrete non-vacuity and benchmark witnesses -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Concrete rational benchmark witnesses for `qGenocchiNumber` and `qGenocchiPoly` at $q = 2$. -/
theorem qGenocchi_witness_rat :
    qGenocchiNumber (2 : ℚ) 1 = 2 / 3 ∧ qGenocchiNumber (2 : ℚ) 2 = -8 / 9 ∧
      (qGenocchiPoly (2 : ℚ) 2).eval 1 = 4 / 9 := by
  refine ⟨by norm_num, by rw [qGenocchiNumber_two]; norm_num, ?_⟩
  rw [qGenocchiPoly_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- Concrete `ℚ_[3]` witness for Kim's moment identity at $p = 3$, $q = 4$, $n = 2$, $x = 0$. -/
theorem eq_108_witness_padic_three :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      (2 : ℚ_[3]) * PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
          ⟨fun ξ : ℤ_[3] ↦ PadicInt.padicQPow 3 (4 : ℚ_[3]) hq ξ *
              TauCeti.padicIntAlgebraMap 3 ℚ_[3] ξ, by fun_prop⟩ = -16 / 25 := by
  refine ⟨norm_four_sub_one_padic_three, ?_⟩
  have h := eq_108_qGenocchiNumber (p := 3) (K := ℚ_[3]) (by decide) norm_four_sub_one_padic_three 2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, qGenocchiNumber_two] at h
  exact h.trans (by norm_num)

/-- Concrete complex benchmark witness at $q = 1$, $x = 0$, $t = 1$. -/
theorem complex_genocchi_witness :
    HasSum (fun n : ℕ ↦ ((Polynomial.genocchi n).map (algebraMap ℚ ℂ)).eval 0 * (1 : ℂ) ^ n /
        (n.factorial : ℂ)) ((2 : ℂ) / (Complex.exp 1 + 1)) ∧
      (2 : ℂ) / (Complex.exp 1 + 1) ≠ 0 := by
  have h := hasSum_eval_genocchi_div_factorial 0 (t := (1 : ℂ))
    (by simpa using (by linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi))
  rw [qGenocchiGenKernel_zero_left, one_mul, mul_one] at h
  refine ⟨h, div_ne_zero (by norm_num) ?_⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  positivity

end Witnesses

end Papers.arxiv_1210_0847

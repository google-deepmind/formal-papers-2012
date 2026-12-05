module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Deyao Gao,
   "On the Dirichlet's type of Eulerian polynomials", arXiv:1207.1834 (v1),
   https://arxiv.org/abs/1207.1834, DOI: https://doi.org/10.1007/s40096-014-0131-8. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Classical Frobenius–Eulerian Polynomials and Formal Exponential Generating Function

This module formalizes the classical Frobenius–Eulerian polynomial background from Section 1 of
Serkan Araci, Mehmet Acikgoz, and Deyao Gao, *On the Dirichlet's type of Eulerian polynomials*
(`arXiv:1207.1834v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1207_1834.frobeniusEulerian`,
  `Papers.arxiv_1207_1834.frobeniusEulerian_def`,
  `Papers.arxiv_1207_1834.frobeniusEulerian_eq_hirzebruch`,
  `Papers.arxiv_1207_1834.map_frobeniusEulerian`: classical Frobenius–Eulerian polynomials
  $\mathcal{A}_n(x)$ over any semiring, with $\mathcal{A}_0(x) = 1$ and $\mathcal{A}_n(x) =
  p_n(x)$ (`Polynomial.hirzebruchEulerianPoly`) for $n \ge 1$, explicit values at $n = 0, 1, 2, 3$,
  and base-change compatibility.
* `Papers.arxiv_1207_1834.sum_choose_frobeniusEulerian_sub_mul`,
  `Papers.arxiv_1207_1834.eval_sum_choose_frobeniusEulerian_sub_mul`,
  `Papers.arxiv_1207_1834.eq_eval_frobeniusEulerian_of_recurrence`: the Frobenius–Eulerian
  recurrence $(\mathcal{A}(x) + (x - 1))^n - x\,\mathcal{A}_n(x) = (1 - x)\,\delta_{n, 0}$ and
  uniqueness when $1 - x$ is left-regular.
* `Papers.arxiv_1207_1834.frobeniusEulerianEGF`,
  `Papers.arxiv_1207_1834.frobeniusEulerianEGF_def`,
  `Papers.arxiv_1207_1834.coeff_frobeniusEulerianEGF`,
  `Papers.arxiv_1207_1834.exp_sub_mul_frobeniusEulerianEGF`,
  `Papers.arxiv_1207_1834.frobeniusEulerianEGF_eq_mul_inv`,
  `Papers.arxiv_1207_1834.printed_eq19_ne_frobeniusEulerianEGF`: formal exponential generating
  function $(e^{(x - 1)t} - x)\sum_{n=0}^\infty \mathcal{A}_n(x)\frac{t^n}{n!} = 1 - x$, quotient
  form over characteristic-zero fields when $1 - x \neq 0$, and counterexample at $x = -4$ to the
  printed $e^{t(1 - x)}$ exponent.

## Source correspondence

- `main.tex` (`arXiv:1207.1834v1`):
  - Section 1, Eq. (1) (`main.tex:119–123`): `frobeniusEulerianEGF`,
    `frobeniusEulerianEGF_def`, `coeff_frobeniusEulerianEGF`, `exp_sub_mul_frobeniusEulerianEGF`,
    `frobeniusEulerianEGF_eq_mul_inv`, `printed_eq19_ne_frobeniusEulerianEGF` (using the
    consistent denominator $e^{t(x - 1)} - x$; the printed $e^{t(1 - x)} - x$ yields $-1$ for the
    coefficient of $t$ rather than $\mathcal{A}_1(x) = 1$, conflicting with Eq. (2) and Eq. (10);
    see `Papers.arxiv_1207_1834.printed_eq19_ne_frobeniusEulerianEGF`).
  - Section 1, Eq. (2) (`main.tex:128–136`): `frobeniusEulerian`,
    `frobeniusEulerian_def`, `frobeniusEulerian_zero`, `frobeniusEulerian_succ`,
    `frobeniusEulerian_eq_hirzebruch`, `frobeniusEulerian_one`, `frobeniusEulerian_two`,
    `frobeniusEulerian_three`, `map_frobeniusEulerian`, `sum_choose_frobeniusEulerian_sub_mul`,
    `eval_sum_choose_frobeniusEulerian_sub_mul`, `eq_eval_frobeniusEulerian_of_recurrence`.
-/

public section

namespace Papers.arxiv_1207_1834

open scoped Polynomial PowerSeries

/-! ### 1. Classical Frobenius–Eulerian polynomials and recurrence -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The classical Frobenius–Eulerian polynomial $\mathcal{A}_n(X) \in R[X]$ over a semiring $R$,
defined by $\mathcal{A}_0(X) = 1$ and $\mathcal{A}_n(X) = \sum_{k = 0}^{n - 1} E(n, k) X^k$ for
$n \ge 1$ (agreeing with `Polynomial.hirzebruchEulerianPoly R n` for $n \ge 1$). -/
noncomputable def frobeniusEulerian : ℕ → R[X]
  | 0 => 1
  | n + 1 => Polynomial.hirzebruchEulerianPoly R (n + 1)

/-- Explicit unfolding of `frobeniusEulerian` in terms of `Polynomial.hirzebruchEulerianPoly`. -/
theorem frobeniusEulerian_def (n : ℕ) :
    frobeniusEulerian R n =
      if n = 0 then 1 else Polynomial.hirzebruchEulerianPoly R n := by
  cases n <;> rfl

/-- At $n = 0$, `frobeniusEulerian R 0 = 1`. -/
@[simp, grind =]
theorem frobeniusEulerian_zero : frobeniusEulerian R 0 = 1 := by
  unfold frobeniusEulerian; rfl

/-- For every $n \in \mathbb{N}$, `frobeniusEulerian R (n + 1)` coincides with
`Polynomial.hirzebruchEulerianPoly R (n + 1)`. -/
@[grind =]
theorem frobeniusEulerian_succ (n : ℕ) :
    frobeniusEulerian R (n + 1) = Polynomial.hirzebruchEulerianPoly R (n + 1) := by
  unfold frobeniusEulerian; rfl

/-- For every $n \ge 1$, `frobeniusEulerian R n` coincides with
`Polynomial.hirzebruchEulerianPoly R n`. -/
theorem frobeniusEulerian_eq_hirzebruch {n : ℕ} (hn : 1 ≤ n) :
    frobeniusEulerian R n = Polynomial.hirzebruchEulerianPoly R n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact frobeniusEulerian_succ R m

/-- At $n = 1$, `frobeniusEulerian R 1 = 1`. -/
@[simp, grind =]
theorem frobeniusEulerian_one : frobeniusEulerian R 1 = 1 :=
  Polynomial.hirzebruchEulerianPoly_one R

/-- At $n = 2$, `frobeniusEulerian R 2 = X + 1`. -/
@[simp, grind =]
theorem frobeniusEulerian_two : frobeniusEulerian R 2 = Polynomial.X + 1 :=
  Polynomial.hirzebruchEulerianPoly_two R

/-- At $n = 3$, `frobeniusEulerian R 3 = X ^ 2 + 4 * X + 1`. -/
@[simp, grind =]
theorem frobeniusEulerian_three :
    frobeniusEulerian R 3 = Polynomial.X ^ 2 + 4 * Polynomial.X + 1 :=
  Polynomial.hirzebruchEulerianPoly_three R

end Semiring

section Map

/-- Ring homomorphisms preserve `frobeniusEulerian`. -/
@[simp, grind =]
theorem map_frobeniusEulerian {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (frobeniusEulerian R n).map f = frobeniusEulerian S n := by
  cases n with
  | zero => simp
  | succ n => exact Polynomial.map_hirzebruchEulerianPoly f (n + 1)

end Map

section Recurrence

private lemma one_sub_X_mul_mk_pow_zero (R : Type*) [CommRing R] :
    (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ 0) = 1 := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R 0
  have hmk : (PowerSeries.mk fun n ↦ ((0 + n).choose 0 : R) : R⟦X⟧) =
      PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ 0) := by
    ext r; simp
  rw [pow_one, hmk, mul_comm] at h
  exact h

private lemma coe_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X]) :
    ((∑ i ∈ s, g i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (g i : R⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coe_add, ih, Finset.sum_insert ha]

private lemma mk_sub_sum_choose_mk_pow (R : Type*) [CommRing R] (n : ℕ) :
    (1 : R⟦X⟧) -
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k) =
      (-1 : R⟦X⟧) ^ (n + 1) * PowerSeries.X * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n) := by
  ext r
  cases r with
  | zero =>
    rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl, map_sum,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff 0
            ((n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
              PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        have hcoe : (n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k =
            PowerSeries.C ((n.choose k : R) * (-1 : R) ^ k) := by simp
        rw [hcoe, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Nat.cast_zero, zero_pow hk0,
          mul_zero]
      · simp
    rw [hsum, sub_self]
  | succ m =>
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      zero_sub, map_sum, mul_assoc,
      show (-1 : R⟦X⟧) ^ (n + 1) = PowerSeries.C ((-1 : R) ^ (n + 1)) by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (m + 1)
            ((n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
              PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) =
          (-(m : R)) ^ n := by
      calc
        ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff (m + 1)
              ((n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
                PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k))
          = ∑ k ∈ Finset.range (n + 1),
              (-(m + 1 : R)) ^ k * (1 : R) ^ (n - k) * (n.choose k : R) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcoe : (n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k =
                PowerSeries.C ((n.choose k : R) * (-1 : R) ^ k) := by simp
            rw [hcoe, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, one_pow, mul_one,
              Nat.cast_add, Nat.cast_one, neg_eq_neg_one_mul ((m : R) + 1), mul_pow]
            ring
        _ = (-(m + 1 : R) + 1) ^ n := (add_pow (-(m + 1 : R)) 1 n).symm
        _ = (-(m : R)) ^ n := by congr 1; ring
    rw [hsum, neg_eq_neg_one_mul (m : R), mul_pow, pow_succ (-1 : R) n]
    ring

/-- **Frobenius–Eulerian umbral recurrence** (polynomial form): over any commutative ring $R$ and
for every $n \in \mathbb{N}$,
$$
  \sum_{k = 0}^n \binom{n}{k} (X - 1)^{n - k} \mathcal{A}_k(X) - X\,\mathcal{A}_n(X) =
  \begin{cases} 1 - X & \text{if } n = 0, \\ 0 & \text{if } n \neq 0. \end{cases}
$$ -/
theorem sum_choose_frobeniusEulerian_sub_mul (R : Type*) [CommRing R] (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : R[X]) * (Polynomial.X - 1) ^ (n - k) * frobeniusEulerian R k) -
      Polynomial.X * frobeniusEulerian R n =
    if n = 0 then 1 - Polynomial.X else 0 := by
  cases n with
  | zero =>
    simp [sub_eq_add_neg, add_comm]
  | succ m =>
    set n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    rw [ite_eq_right (Nat.succ_ne_zero m), sub_eq_zero]
    refine Polynomial.coe_inj.mp ?_
    set T : R⟦X⟧ := PowerSeries.X
    have hX_inj : ∀ f g : R⟦X⟧, T * f = T * g → f = g := fun f g h ↦ by
      ext d
      simpa only [T, PowerSeries.coeff_succ_X_mul] using
        congr_arg (PowerSeries.coeff (d + 1)) h
    refine hX_inj _ _ ?_
    have hmul := congr_arg ((T - 1) ^ (n + 1) * ·) (mk_sub_sum_choose_mk_pow R n)
    have hrhs :
        (T - 1) ^ (n + 1) *
            ((-1 : R⟦X⟧) ^ (n + 1) * T * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n)) =
          T * ((Polynomial.X * frobeniusEulerian R n : R[X]) : R⟦X⟧) := by
      have hsign : (T - 1) ^ (n + 1) * (-1 : R⟦X⟧) ^ (n + 1) = (1 - T) ^ (n + 1) := by
        rw [← mul_pow]; congr 1; ring
      calc
        (T - 1) ^ (n + 1) *
            ((-1 : R⟦X⟧) ^ (n + 1) * T * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n))
          = T * (((T - 1) ^ (n + 1) * (-1 : R⟦X⟧) ^ (n + 1)) *
              PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n)) := by ring
        _ = T * ((1 - T) ^ (n + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ n)) := by rw [hsign]
        _ = T * (T * (Polynomial.hirzebruchEulerianPoly R n : R⟦X⟧)) := by
              rw [PowerSeries.one_sub_X_pow_mul_sum_pow R hn]
        _ = T * ((Polynomial.X * frobeniusEulerian R n : R[X]) : R⟦X⟧) := by
              rw [frobeniusEulerian_eq_hirzebruch R hn, Polynomial.coe_mul, Polynomial.coe_X]
    have hlhs :
        (T - 1) ^ (n + 1) *
            ((1 : R⟦X⟧) -
              ∑ k ∈ Finset.range (n + 1),
                (n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
                  PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) =
          T * ((∑ k ∈ Finset.range (n + 1),
            (n.choose k : R[X]) * (Polynomial.X - 1) ^ (n - k) *
              frobeniusEulerian R k : R[X]) : R⟦X⟧) := by
      rw [mul_sub, mul_one, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (T - 1) ^ (n + 1) *
              ((n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
                PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) =
            if k = 0 then -(T - 1) ^ n
            else -(n.choose k : R⟦X⟧) * (T - 1) ^ (n - k) *
              (T * (frobeniusEulerian R k : R⟦X⟧)) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsplit : (T - 1) ^ (n + 1) = (T - 1) ^ (n - k) * (T - 1) ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        have hsign : (T - 1) ^ (k + 1) * (-1 : R⟦X⟧) ^ k = -(1 - T) ^ (k + 1) := by
          rw [pow_succ' (T - 1) k, mul_assoc, ← mul_pow]
          have h1 : (T - 1) * (-1 : R⟦X⟧) = 1 - T := by ring
          rw [h1, pow_succ' (1 - T) k]; ring
        have hrearrange :
            (T - 1) ^ (n + 1) *
              ((n.choose k : R⟦X⟧) * (-1 : R⟦X⟧) ^ k *
                PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) =
            (n.choose k : R⟦X⟧) * (T - 1) ^ (n - k) *
              (((T - 1) ^ (k + 1) * (-1 : R⟦X⟧) ^ k) *
                PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ k)) := by
          rw [hsplit]; ring
        rw [hrearrange, hsign, neg_mul]
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [ite_eq_left rfl, pow_one, one_sub_X_mul_mk_pow_zero R,
            Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]; ring
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          rw [ite_eq_right hk0,
            PowerSeries.one_sub_X_pow_mul_sum_pow R hk1,
            frobeniusEulerian_eq_hirzebruch R hk1]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ' _ n, coe_finset_sum]
      have hcoe_term : ∀ k : ℕ,
          (((n.choose k : R[X]) * (Polynomial.X - 1) ^ (n - k) *
              frobeniusEulerian R k : R[X]) : R⟦X⟧) =
            (n.choose k : R⟦X⟧) * (T - 1) ^ (n - k) * (frobeniusEulerian R k : R⟦X⟧) := fun k ↦ by
        have hnat : ((n.choose k : R[X]) : R⟦X⟧) = (n.choose k : R⟦X⟧) := by
          rw [← Polynomial.C_eq_natCast, Polynomial.coe_C, map_natCast]
        rw [Polynomial.coe_mul, Polynomial.coe_mul, hnat, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_X, Polynomial.coe_one]
      simp_rw [hcoe_term]
      rw [Finset.mul_sum, Finset.sum_range_succ' _ n]
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero, frobeniusEulerian_zero, Polynomial.coe_one, mul_one]
      have hsum_eq :
          ∑ i ∈ Finset.range n,
              -(n.choose (i + 1) : R⟦X⟧) * (T - 1) ^ (n - (i + 1)) *
                (T * (frobeniusEulerian R (i + 1) : R⟦X⟧)) =
            -∑ i ∈ Finset.range n,
              T * ((n.choose (i + 1) : R⟦X⟧) * (T - 1) ^ (n - (i + 1)) *
                (frobeniusEulerian R (i + 1) : R⟦X⟧)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      ring
    rw [← hlhs, ← hrhs, hmul]

/-- **Frobenius–Eulerian umbral recurrence** (pointwise evaluation form): over any commutative
ring $R$, for every $n \in \mathbb{N}$ and $t \in R$,
$$
  \sum_{k = 0}^n \binom{n}{k} (t - 1)^{n - k} \mathcal{A}_k(t) - t\,\mathcal{A}_n(t) =
  \begin{cases} 1 - t & \text{if } n = 0, \\ 0 & \text{if } n \neq 0. \end{cases}
$$ -/
theorem eval_sum_choose_frobeniusEulerian_sub_mul {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (t - 1) ^ (n - k) * (frobeniusEulerian R k).eval t) -
      t * (frobeniusEulerian R n).eval t =
    if n = 0 then 1 - t else 0 := by
  have h := congr_arg (Polynomial.evalRingHom t) (sum_choose_frobeniusEulerian_sub_mul R n)
  rw [map_sub, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  convert h using 2
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  · split_ifs <;> simp

/-- **Uniqueness of the Frobenius–Eulerian recurrence**: over any commutative ring $R$, if
$1 - t \in R$ is left-regular, then any sequence $a : \mathbb{N} \to R$ satisfying
$\sum_{k = 0}^n \binom{n}{k} (t - 1)^{n - k} a_k - t\,a_n = (1 - t)\,\delta_{n, 0}$ for all
$n \le N$ agrees with $\mathcal{A}_n(t)$ for all $n \le N$. -/
theorem eq_eval_frobeniusEulerian_of_recurrence {R : Type*} [CommRing R] {t : R}
    (ht : IsLeftRegular (1 - t)) {a : ℕ → R} {N : ℕ}
    (ha : ∀ n ≤ N,
      (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (t - 1) ^ (n - k) * a k) - t * a n =
        if n = 0 then 1 - t else 0) :
    ∀ n ≤ N, a n = (frobeniusEulerian R n).eval t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have ha_n := ha n hn
    have hb_n := eval_sum_choose_frobeniusEulerian_sub_mul n t
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
      one_mul, one_mul] at ha_n hb_n
    have hsum_eq :
        ∑ k ∈ Finset.range n, (n.choose k : R) * (t - 1) ^ (n - k) * a k =
          ∑ k ∈ Finset.range n,
            (n.choose k : R) * (t - 1) ^ (n - k) * (frobeniusEulerian R k).eval t :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk
        rw [ih k hkn (Nat.le_of_lt hkn |>.trans hn)]
    rw [hsum_eq] at ha_n
    refine ht ?_
    linear_combination ha_n - hb_n

end Recurrence

/-! ### 2. Formal exponential generating function and printed-exponent counterexample -/

/-- Formal exponential generating series
$\sum_{n = 0}^\infty \mathcal{A}_n(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
classical Frobenius–Eulerian polynomials evaluated at $x \in R$ over a $\mathbb{Q}$-algebra $R$. -/
noncomputable def frobeniusEulerianEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (frobeniusEulerian R n).eval x

/-- Explicit unfolding of `frobeniusEulerianEGF`. -/
theorem frobeniusEulerianEGF_def {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    frobeniusEulerianEGF x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (frobeniusEulerian R n).eval x := by
  unfold frobeniusEulerianEGF; rfl

/-- Coefficient extraction for `frobeniusEulerianEGF`. -/
@[simp, grind =]
theorem coeff_frobeniusEulerianEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    PowerSeries.coeff n (frobeniusEulerianEGF x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (frobeniusEulerian R n).eval x := by
  rw [frobeniusEulerianEGF_def, PowerSeries.coeff_mk]

/-- **Exponential generating function identity** for the classical Frobenius–Eulerian polynomials:
over any commutative $\mathbb{Q}$-algebra $R$ and $x \in R$,
$$
  \bigl(\exp((x - 1) X) - x\bigr) \sum_{n = 0}^\infty \mathcal{A}_n(x) \frac{X^n}{n!} = 1 - x
$$
in $R\llbracket X \rrbracket$. -/
theorem exp_sub_mul_frobeniusEulerianEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.rescale (x - 1) (PowerSeries.exp R) - PowerSeries.C x) *
        frobeniusEulerianEGF x =
      PowerSeries.C (1 - x) := by
  ext n
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, coeff_frobeniusEulerianEGF, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k ↦
      PowerSeries.coeff i (PowerSeries.rescale (x - 1) (PowerSeries.exp R)) *
        PowerSeries.coeff k (frobeniusEulerianEGF x)),
    ← Finset.sum_range_reflect (fun i ↦
      PowerSeries.coeff i (PowerSeries.rescale (x - 1) (PowerSeries.exp R)) *
        PowerSeries.coeff (n - i) (frobeniusEulerianEGF x)) (n + 1)]
  have hreflect :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n + 1 - 1 - k) (PowerSeries.rescale (x - 1) (PowerSeries.exp R)) *
            PowerSeries.coeff (n - (n + 1 - 1 - k)) (frobeniusEulerianEGF x) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.rescale (x - 1) (PowerSeries.exp R)) *
            PowerSeries.coeff k (frobeniusEulerianEGF x) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
  rw [hreflect]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) (PowerSeries.rescale (x - 1) (PowerSeries.exp R)) *
            PowerSeries.coeff k (frobeniusEulerianEGF x) =
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (x - 1) ^ (n - k) * (frobeniusEulerian R k).eval x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac_q :
        (((n - k).factorial : ℚ)⁻¹) * ((k.factorial : ℚ)⁻¹) =
          ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) := by
      have hchoose :
          (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hk_ne, hnk_ne, hn_ne]
      linarith
    have hfac_r :
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) =
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * (n.choose k : R) := by
      rw [← map_mul, hfac_q, map_mul, map_natCast]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, coeff_frobeniusEulerianEGF]
    calc
      (x - 1) ^ (n - k) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) *
          (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (frobeniusEulerian R k).eval x)
        = (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
            (x - 1) ^ (n - k) * (frobeniusEulerian R k).eval x := by ring
      _ = algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            ((n.choose k : R) * (x - 1) ^ (n - k) *
              (frobeniusEulerian R k).eval x) := by
            rw [hfac_r]; ring
  rw [hsum]
  have hfactor :
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (x - 1) ^ (n - k) * (frobeniusEulerian R k).eval x) -
        x * (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          (frobeniusEulerian R n).eval x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ((∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * (x - 1) ^ (n - k) * (frobeniusEulerian R k).eval x) -
          x * (frobeniusEulerian R n).eval x) := by ring
  rw [hfactor, eval_sum_choose_frobeniusEulerian_sub_mul n x, PowerSeries.coeff_C]
  split_ifs with hn0
  · subst hn0; simp
  · simp

/-- Explicit quotient form of the exponential generating function over a characteristic-zero field
$K$: whenever $1 - x \neq 0$,
$$
  \sum_{n = 0}^\infty \mathcal{A}_n(x) \frac{X^n}{n!} =
    (1 - x) \bigl(\exp((x - 1) X) - x\bigr)^{-1}.
$$ -/
theorem frobeniusEulerianEGF_eq_mul_inv {K : Type*} [Field K] [CharZero K] {x : K}
    (hx : 1 - x ≠ 0) :
    frobeniusEulerianEGF x =
      PowerSeries.C (1 - x) *
        (PowerSeries.rescale (x - 1) (PowerSeries.exp K) - PowerSeries.C x)⁻¹ := by
  have hconst :
      PowerSeries.constantCoeff
          (PowerSeries.rescale (x - 1) (PowerSeries.exp K) - PowerSeries.C x) ≠ 0 := by
    rw [map_sub, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_exp, Nat.factorial_zero,
      Nat.cast_one, div_one, map_one]
    exact hx
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact exp_sub_mul_frobeniusEulerianEGF x

/-- Concrete counterexample at $x = -4 \in \mathbb{Q}$ (corresponding to $x = -q$ at $q = 4$,
where $1 - x = 5 \neq 0$): with the exponent $1 - x$ in place of $x - 1$, the product
$(\exp((1 - x) X) - x) \sum_{n=0}^\infty \mathcal{A}_n(x) \frac{X^n}{n!}$ does not equal $1 - x$,
and the quotient $(1 - x)(\exp((1 - x) X) - x)^{-1}$ has $X$-coefficient $-1$ whereas
$\mathcal{A}_1(-4) = 1$. -/
theorem printed_eq19_ne_frobeniusEulerianEGF :
    (PowerSeries.rescale (1 - (-4 : ℚ)) (PowerSeries.exp ℚ) - PowerSeries.C (-4 : ℚ)) *
        frobeniusEulerianEGF (-4 : ℚ) ≠
      PowerSeries.C (1 - (-4 : ℚ)) ∧
    PowerSeries.coeff 1
        (PowerSeries.C (1 - (-4 : ℚ)) *
          (PowerSeries.rescale (1 - (-4 : ℚ)) (PowerSeries.exp ℚ) -
            PowerSeries.C (-4 : ℚ))⁻¹) = -1 ∧
    PowerSeries.coeff 1 (frobeniusEulerianEGF (-4 : ℚ)) = 1 := by
  set D : ℚ⟦X⟧ :=
    PowerSeries.rescale (1 - (-4 : ℚ)) (PowerSeries.exp ℚ) - PowerSeries.C (-4 : ℚ)
  have hD0 : PowerSeries.coeff 0 D = 5 := by
    simp only [D, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_C]
    norm_num
  have hD1 : PowerSeries.coeff 1 D = 5 := by
    simp only [D, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_C]
    norm_num
  have hE0 : PowerSeries.coeff 0 (frobeniusEulerianEGF (-4 : ℚ)) = 1 := by simp
  have hE1 : PowerSeries.coeff 1 (frobeniusEulerianEGF (-4 : ℚ)) = 1 := by simp
  refine ⟨fun heq ↦ ?_, ?_, hE1⟩
  · have hc1 := congr_arg (PowerSeries.coeff 1) heq
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i D * PowerSeries.coeff j (frobeniusEulerianEGF (-4 : ℚ))),
      Finset.sum_range_succ, Finset.sum_range_one, hD0, hD1, hE0, hE1, PowerSeries.coeff_C] at hc1
    norm_num at hc1
  · have hconstD : PowerSeries.constantCoeff D ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0]
      norm_num
    set Q : ℚ⟦X⟧ := PowerSeries.C (1 - (-4 : ℚ)) * D⁻¹
    have hmul : Q * D = PowerSeries.C (1 - (-4 : ℚ)) := by
      dsimp only [Q]
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ hconstD, mul_one]
    have hQ0 : PowerSeries.coeff 0 Q = 1 := by
      have hc0 := congr_arg PowerSeries.constantCoeff hmul
      rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0] at hc0
      linarith
    have hc1 := congr_arg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i Q * PowerSeries.coeff j D),
      Finset.sum_range_succ, Finset.sum_range_one, hQ0, hD1, hD0, PowerSeries.coeff_C,
      ite_eq_right one_ne_zero] at hc1
    linarith

end Papers.arxiv_1207_1834

end

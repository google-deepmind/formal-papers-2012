module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Erdoğan Şen,
   "Some New Identities of Genocchi Numbers and Polynomials involving Bernoulli and Euler
   polynomials", arXiv:1209.0628 (v2), https://arxiv.org/abs/1209.0628, DOI:
   https://doi.org/10.1155/2014/760613. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1209_0628.Basis

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genocchi Integral Moments and Power-Sum Expansions (Theorems 2.1–2.3 and Corollaries 2.2–2.4)

This module formalizes the integral moments $I_{m,n}$, $J_{m,n}$, and
$T_{m,n} = \int_0^1 G_m(x) x^n\,\mathrm{d}x$, the integration-by-parts recurrence and closed form
for $T_{m,n}$, the $k$-th derivative formula for $p(x) = \sum_{l=0}^n G_l(x) x^{n-l}$, and the
Bernoulli-basis and Euler-basis expansions (Theorems 2.1 and 2.3 and Corollaries 2.2 and 2.4) of
Serkan Araci, Mehmet Acikgoz, and Erdoğan Şen, *Some New Identities of Genocchi Numbers and
Polynomials involving Bernoulli and Euler polynomials* (`arXiv:1209.0628v2`).

## Main declarations

- `bernoulliMoment`, `eulerMoment`, `genocchiMoment`: the unit-interval moments $I_{m,n}$,
  $J_{m,n}$, and $T_{m,n}$
- `genocchiMoment_succ`, `genocchiMoment_two_step`, `uniformUmbralEval_genocchi_mul_X_pow`,
  `genocchiMoment_eq_sum`: recurrence and closed form for $T_{m,n}$
- `genocchiPowerPoly`, `iteratedDerivative_genocchiPowerPoly`: the polynomial
  $\sum_{l=0}^n G_l(X) X^{n-l}$ and its exact $k$-th derivative
- `theorem_2_1_bernoulli_expansion`, `corollary_2_2_euler_coeff`: repaired Bernoulli-basis
  expansion of $\sum_{l=0}^n G_l(X) X^{n-l}$ and its Euler-number corollary
- `theorem_2_3_euler_expansion`, `corollary_2_4_euler_coeff`: repaired Euler-basis expansion of
  $\sum_{l=0}^n G_l(X) X^{n-l}$ and its Euler-number corollary

## Source correspondence

- `main.tex` (`arXiv:1209.0628v2`):
  - Eq. (9): `bernoulliMoment`, `eulerMoment`
  - Eq. (19), lines 257–271, Eq. (20): `genocchiMoment`,
    `genocchiMoment_succ`, `genocchiMoment_two_step`, `uniformUmbralEval_genocchi_mul_X_pow`,
    `genocchiMoment_eq_sum`
  - Eq. (21): `genocchiPowerPoly`, `iteratedDerivative_genocchiPowerPoly`
  - Theorem 2.1 (Eqs. (23)–(24)): `theorem_2_1_bernoulli_expansion` (repaired)
  - Corollary 2.2 (lines 353–369): `corollary_2_2_euler_coeff` (repaired)
  - Theorem 2.3 (lines 371–400): `theorem_2_3_euler_expansion` (repaired)
  - Corollary 2.4 (lines 405–418): `corollary_2_4_euler_coeff` (repaired)

For Theorems 2.1 and 2.3 and Corollaries 2.2 and 2.4, this module proves the sharp repaired
identities; compiling counterexamples to the literal printed statements appear in
`ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1209_0628

open Finset Polynomial

section IntegralMoments

/-- Unit-interval Bernoulli polynomial moment $I_{m,n} = \int_0^1 B_m(x) x^n\,\mathrm{d}x$. -/
noncomputable def bernoulliMoment (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, aeval x (Polynomial.bernoulli m) * x ^ n

/-- Definitional formula for `bernoulliMoment`. -/
theorem bernoulliMoment_def (m n : ℕ) :
    bernoulliMoment m n = ∫ x in (0 : ℝ)..1, aeval x (Polynomial.bernoulli m) * x ^ n := rfl

/-- Unit-interval Euler polynomial moment $J_{m,n} = \int_0^1 E_m(x) x^n\,\mathrm{d}x$. -/
noncomputable def eulerMoment (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, aeval x (Polynomial.euler m) * x ^ n

/-- Definitional formula for `eulerMoment`. -/
theorem eulerMoment_def (m n : ℕ) :
    eulerMoment m n = ∫ x in (0 : ℝ)..1, aeval x (Polynomial.euler m) * x ^ n := rfl

/-- Unit-interval Genocchi polynomial moment $T_{m,n} = \int_0^1 G_m(x) x^n\,\mathrm{d}x$. -/
noncomputable def genocchiMoment (m n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, aeval x (Polynomial.genocchi m) * x ^ n

/-- Definitional formula for `genocchiMoment`. -/
theorem genocchiMoment_def (m n : ℕ) :
    genocchiMoment m n = ∫ x in (0 : ℝ)..1, aeval x (Polynomial.genocchi m) * x ^ n := rfl

/-- Bridge between the real integral moment $T_{m,n}$ and algebraic uniform umbral evaluation:
$T_{m,n} = (\mathcal{L}_U(G_m \cdot X^n) : \mathbb{R})$. -/
theorem genocchiMoment_eq_uniformUmbralEval (m n : ℕ) :
    genocchiMoment m n =
      ((Polynomial.uniformUmbralEval (Polynomial.genocchi m * X ^ n) : ℚ) : ℝ) := by
  rw [genocchiMoment_def, ← integral_aeval_eq_uniformUmbralEval]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp

/-- At $n = 0$ and $m \ge 1$, $T_{m,0} = -2 \frac{G_{m+1}}{m + 1}$. -/
theorem genocchiMoment_zero_right {m : ℕ} (hm : 1 ≤ m) :
    genocchiMoment m 0 = -2 * (genocchiNumber (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  simpa [genocchiMoment_def] using integral_aeval_genocchi_unit hm

/-- Integration-by-parts recurrence for $T_{m,n}$: for all $m \ge 1$ and $n \in \mathbb{N}$,
$T_{m, n+1} = -\frac{G_{m+1}}{m + 1} - \frac{n + 1}{m + 1} T_{m+1, n}$. -/
theorem genocchiMoment_succ {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    genocchiMoment m (n + 1) =
      -(genocchiNumber (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) -
        ((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * genocchiMoment (m + 1) n := by
  let P : ℝ[X] := (Polynomial.genocchi (m + 1) * X ^ (n + 1)).map (algebraMap ℚ ℝ)
  let Q1 : ℝ[X] := (Polynomial.genocchi m * X ^ (n + 1)).map (algebraMap ℚ ℝ)
  let Q2 : ℝ[X] := (Polynomial.genocchi (m + 1) * X ^ n).map (algebraMap ℚ ℝ)
  have hPd : P.derivative = C ((m + 1 : ℕ) : ℝ) * Q1 + C ((n + 1 : ℕ) : ℝ) * Q2 := by
    dsimp only [P, Q1, Q2]
    rw [Polynomial.derivative_map, derivative_mul, derivative_genocchi_add_one, derivative_X_pow]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, eq_ratCast, Rat.cast_natCast, Nat.add_sub_cancel]
    ring
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ P.eval t / ((m + 1 : ℕ) : ℝ))
        (Q1.eval x + ((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Q2.eval x) x := by
    intro x _
    have hP := P.hasDerivAt x
    rw [hPd, eval_add, eval_mul, eval_C, eval_mul, eval_C] at hP
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    refine (hP.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
    field_simp [hm1]
  have hcont : IntervalIntegrable
      (fun x : ℝ ↦ Q1.eval x + ((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * Q2.eval x)
      MeasureTheory.volume 0 1 :=
    (Q1.continuous.add (Q2.continuous.const_mul _)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  rw [intervalIntegral.integral_add (Q1.continuous.intervalIntegrable 0 1)
    ((Q2.continuous.const_mul _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hftc
  have hQ1 : (∫ x in (0 : ℝ)..1, Q1.eval x) = genocchiMoment m (n + 1) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [Q1]
      rw [Polynomial.eval_map_algebraMap]
      simp
  have hQ2 : (∫ x in (0 : ℝ)..1, Q2.eval x) = genocchiMoment (m + 1) n :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [Q2]
      rw [Polynomial.eval_map_algebraMap]
      simp
  have hP0 : P.eval 0 = 0 := by
    dsimp only [P]
    rw [Polynomial.eval_map_algebraMap]
    simp
  have hG1 : (Polynomial.genocchi (m + 1)).eval 1 = -genocchiNumber (m + 1) := by
    have h1 := Polynomial.eval_genocchi_one_add_genocchiNumber (m + 1)
    rw [ite_eq_right (by omega : m + 1 ≠ 1)] at h1
    linarith
  have hP1 : P.eval 1 = -(genocchiNumber (m + 1) : ℝ) := by
    dsimp only [P]
    rw [Polynomial.eval_map_algebraMap]
    simp only [map_mul, map_pow, aeval_X, one_pow, mul_one]
    rw [← map_one (algebraMap ℚ ℝ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hG1,
      eq_ratCast, Rat.cast_neg]
  rw [hQ1, hQ2, hP1, hP0, zero_div, sub_zero] at hftc
  linarith

/-- Two-step expansion of the recurrence for $T_{m,n}$ ($m \ge 1$, $n \ge 2$). -/
theorem genocchiMoment_two_step {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    genocchiMoment m n =
      -(genocchiNumber (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) +
        ((-1 : ℝ) ^ 2) * (n : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
          (genocchiNumber (m + 2) : ℝ) +
        ((-1 : ℝ) ^ 2) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * genocchiMoment (m + 2) (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [genocchiMoment_succ hm (k + 1), genocchiMoment_succ (by omega : 1 ≤ m + 1) k]
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hm1, hm2]
  push_cast
  ring

private lemma choose_mul_succ_eq_rat (m r : ℕ) (hr : 1 ≤ r) :
    ((m + 1 : ℕ) : ℚ) * ((m + r).choose (m + 1) : ℚ) =
      (r : ℚ) * ((m + r).choose m : ℚ) := by
  have h1 : (m + r).choose (m + 1) * (m + 1) = (m + r).choose m * r := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ m + r by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + r by omega)
    have hsub1 : m + r - (m + 1) = r - 1 := by omega
    have hsub2 : m + r - m = r := by omega
    rw [hsub1] at hfac1
    rw [hsub2] at hfac2
    have hrf : r.factorial = r * (r - 1).factorial := by
      cases r with
      | zero => omega
      | succ t => exact Nat.factorial_succ t
    have hmf : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hpos : 0 < m.factorial * (r - 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (r - 1))
    have heq : ((m + r).choose (m + 1) * (m + 1)) * (m.factorial * (r - 1).factorial) =
        ((m + r).choose m * r) * (m.factorial * (r - 1).factorial) := by
      calc
        ((m + r).choose (m + 1) * (m + 1)) * (m.factorial * (r - 1).factorial)
            = (m + r).choose (m + 1) * ((m + 1) * m.factorial) * (r - 1).factorial := by ring
        _ = (m + r).choose (m + 1) * (m + 1).factorial * (r - 1).factorial := by rw [← hmf]
        _ = (m + r).factorial := hfac1
        _ = (m + r).choose m * m.factorial * r.factorial := hfac2.symm
        _ = (m + r).choose m * m.factorial * (r * (r - 1).factorial) := by rw [hrf]
        _ = ((m + r).choose m * r) * (m.factorial * (r - 1).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  exact_mod_cast (by linarith [h1] : (m + 1) * (m + r).choose (m + 1) = r * (m + r).choose m)

/-- Algebraic closed form for $\mathcal{L}_U(G_m \cdot X^n)$ ($m \ge 1$, $n \in \mathbb{N}$):
$\mathcal{L}_U(G_m \cdot X^n) = \frac{1}{n + 1}\sum_{j=1}^n (-1)^j
\frac{\binom{n + 1}{j}}{\binom{m + j}{m}} G_{m + j} +
2 \frac{(-1)^{n+1} G_{n + m + 1}}{(n + m + 1)\binom{n + m}{m}}$. -/
theorem uniformUmbralEval_genocchi_mul_X_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Polynomial.uniformUmbralEval (Polynomial.genocchi m * X ^ n) =
      (1 / ((n + 1 : ℕ) : ℚ)) *
          (∑ j ∈ Finset.Icc 1 n,
            ((-1 : ℚ) ^ j) * (((n + 1).choose j : ℚ) / ((m + j).choose m : ℚ)) *
              genocchiNumber (m + j)) +
        2 * (((-1 : ℚ) ^ (n + 1)) * genocchiNumber (n + m + 1) /
          (((n + m + 1 : ℕ) : ℚ) * ((n + m).choose m : ℚ))) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
      mul_zero, zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_one]
    rw [uniformUmbralEval_genocchi hm]
    ring
  | succ n ih =>
    have hrec : Polynomial.uniformUmbralEval (Polynomial.genocchi m * X ^ (n + 1)) =
        -genocchiNumber (m + 1) / ((m + 1 : ℕ) : ℚ) -
          ((n + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) *
            Polynomial.uniformUmbralEval (Polynomial.genocchi (m + 1) * X ^ n) := by
      apply Rat.cast_injective (α := ℝ)
      rw [← genocchiMoment_eq_uniformUmbralEval, genocchiMoment_succ hm n,
        genocchiMoment_eq_uniformUmbralEval]
      push_cast
      ring
    rw [hrec, ih (by omega : 1 ≤ m + 1)]
    have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : 1 ∉ Finset.Icc 2 (n + 1) := by simp
    conv_rhs => rw [hIcc, Finset.sum_insert h1not, mul_add]
    have hfirst :
        (1 / ((n + 1 + 1 : ℕ) : ℚ)) *
            (((-1 : ℚ) ^ 1) * (((n + 1 + 1).choose 1 : ℚ) / ((m + 1).choose m : ℚ)) *
              genocchiNumber (m + 1)) =
          -genocchiNumber (m + 1) / ((m + 1 : ℕ) : ℚ) := by
      have hch1 : (n + 1 + 1).choose 1 = n + 1 + 1 := Nat.choose_one_right _
      have hch2 : (m + 1).choose m = m + 1 := Nat.choose_succ_self_right m
      have hn2 : ((n + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hch1, hch2]
      field_simp [hn2, hm1]
    have hsum :
        -((n + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) *
            ((1 / ((n + 1 : ℕ) : ℚ)) *
              ∑ j ∈ Finset.Icc 1 n,
                ((-1 : ℚ) ^ j) * (((n + 1).choose j : ℚ) / ((m + 1 + j).choose (m + 1) : ℚ)) *
                  genocchiNumber (m + 1 + j)) =
          (1 / ((n + 1 + 1 : ℕ) : ℚ)) *
            ∑ r ∈ Finset.Icc 2 (n + 1),
              ((-1 : ℚ) ^ r) * (((n + 1 + 1).choose r : ℚ) / ((m + r).choose m : ℚ)) *
                genocchiNumber (m + r) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        exact ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
        have hidx : m + 1 + j = m + (j + 1) := by omega
        rw [hidx]
        have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hn2 : ((n + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hc1 : ((m + (j + 1)).choose (m + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hc2 : ((m + (j + 1)).choose m : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hbn : ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1).choose j : ℚ) =
            ((n + 1 + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) j
        have hbm := choose_mul_succ_eq_rat m (j + 1) (by omega)
        have hcomb : ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1).choose j : ℚ) *
              ((m + (j + 1)).choose m : ℚ) =
            ((n + 1 + 1).choose (j + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) *
              ((m + (j + 1)).choose (m + 1) : ℚ) := by
          linear_combination ((m + (j + 1)).choose m : ℚ) * hbn -
            ((n + 1 + 1).choose (j + 1) : ℚ) * hbm
        rw [pow_succ (-1 : ℚ) j]
        field_simp [hn1, hn2, hm1, hc1, hc2]
        linear_combination -genocchiNumber (m + (j + 1)) * hcomb
    have htail :
        -((n + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ) *
            (2 * (((-1 : ℚ) ^ (n + 1)) * genocchiNumber (n + (m + 1) + 1) /
              (((n + (m + 1) + 1 : ℕ) : ℚ) * ((n + (m + 1)).choose (m + 1) : ℚ)))) =
          2 * (((-1 : ℚ) ^ (n + 1 + 1)) * genocchiNumber (n + 1 + m + 1) /
            (((n + 1 + m + 1 : ℕ) : ℚ) * ((n + 1 + m).choose m : ℚ))) := by
      have hidx1 : n + (m + 1) + 1 = m + (n + 1) + 1 := by omega
      have hidx1' : n + 1 + m + 1 = m + (n + 1) + 1 := by omega
      have hidx2 : n + (m + 1) = m + (n + 1) := by omega
      have hidx3 : n + 1 + m = m + (n + 1) := by omega
      rw [hidx1, hidx1', hidx2, hidx3]
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hnm : ((m + (n + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hc1 : ((m + (n + 1)).choose (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2 : ((m + (n + 1)).choose m : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hbm := choose_mul_succ_eq_rat m (n + 1) (by omega)
      rw [pow_succ (-1 : ℚ) (n + 1)]
      field_simp [hm1, hnm, hc1, hc2]
      linear_combination genocchiNumber (m + (n + 1) + 1) * hbm
    rw [hfirst]
    linear_combination hsum + htail

/-- Closed form for the real integral moment $T_{m,n} = \int_0^1 G_m(x) x^n\,\mathrm{d}x$
for all $m \ge 1$ and $n \in \mathbb{N}$. -/
theorem genocchiMoment_eq_sum {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    genocchiMoment m n =
      (1 / ((n + 1 : ℕ) : ℝ)) *
          (∑ j ∈ Finset.Icc 1 n,
            ((-1 : ℝ) ^ j) * (((n + 1).choose j : ℝ) / ((m + j).choose m : ℝ)) *
              (genocchiNumber (m + j) : ℝ)) +
        2 * (((-1 : ℝ) ^ (n + 1)) * (genocchiNumber (n + m + 1) : ℝ) /
          (((n + m + 1 : ℕ) : ℝ) * ((n + m).choose m : ℝ))) := by
  rw [genocchiMoment_eq_uniformUmbralEval, uniformUmbralEval_genocchi_mul_X_pow hm n]
  push_cast
  rfl

end IntegralMoments

section FirstPolynomialFamily

/-- The first polynomial family $p_n(X) = \sum_{l=0}^n G_l(X) X^{n-l} \in \mathbb{Q}[X]$. -/
noncomputable def genocchiPowerPoly (n : ℕ) : ℚ[X] :=
  ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l)

/-- Definitional formula for `genocchiPowerPoly`. -/
theorem genocchiPowerPoly_def (n : ℕ) :
    genocchiPowerPoly n = ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l) := rfl

/-- Degree bound for `genocchiPowerPoly n`: $\deg p_n \le n$. -/
theorem natDegree_genocchiPowerPoly_le (n : ℕ) : (genocchiPowerPoly n).natDegree ≤ n := by
  rw [genocchiPowerPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  have hln : l ≤ n := Finset.mem_range_succ_iff.mp hl
  cases l with
  | zero => simp
  | succ m =>
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [natDegree_genocchi_add_one, natDegree_X_pow]
    omega

/-- Single-derivative step for the shifted partial sum
$S_{n,k}(X) = \sum_{l=k}^n G_{l-k}(X) X^{n-l}$ ($k \le n$):
$S_{n,k}'(X) = (n - k + 1) S_{n, k+1}(X)$. -/
private lemma derivative_sum_genocchi_mul_X_pow {n k : ℕ} (hk : k ≤ n) :
    (∑ l ∈ Finset.Icc k n, Polynomial.genocchi (l - k) * X ^ (n - l)).derivative =
      C (((n - k + 1 : ℕ) : ℚ)) *
        ∑ l ∈ Finset.Icc (k + 1) n, Polynomial.genocchi (l - (k + 1)) * X ^ (n - l) := by
  rw [derivative_sum]
  have hdiff :
      (∑ l ∈ Finset.Icc k n, (Polynomial.genocchi (l - k) * X ^ (n - l)).derivative) =
        (∑ l ∈ Finset.Icc k n,
          C (((l - k : ℕ) : ℚ)) * Polynomial.genocchi (l - k - 1) * X ^ (n - l)) +
        ∑ l ∈ Finset.Icc k n,
          C (((n - l : ℕ) : ℚ)) * Polynomial.genocchi (l - k) * X ^ (n - l - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [derivative_mul, derivative_genocchi, derivative_X_pow]
    ring
  rw [hdiff]
  have h1 :
      (∑ l ∈ Finset.Icc k n,
          C (((l - k : ℕ) : ℚ)) * Polynomial.genocchi (l - k - 1) * X ^ (n - l)) =
        ∑ l ∈ Finset.Icc (k + 1) n,
          C (((l - k : ℕ) : ℚ)) * Polynomial.genocchi (l - (k + 1)) * X ^ (n - l) := by
    have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.cast_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hkl : k + 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hsub : l - k - 1 = l - (k + 1) := by omega
    rw [hsub]
  have h2 :
      (∑ l ∈ Finset.Icc k n,
          C (((n - l : ℕ) : ℚ)) * Polynomial.genocchi (l - k) * X ^ (n - l - 1)) =
        ∑ l ∈ Finset.Icc (k + 1) n,
          C (((n - l + 1 : ℕ) : ℚ)) * Polynomial.genocchi (l - (k + 1)) * X ^ (n - l) := by
    have hIcc : Finset.Icc k n = insert n (Finset.Ico k n) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.cast_zero, map_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨hl1, hl2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l₁ _ l₂ _ h; omega
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
      exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      rcases Finset.mem_Ico.mp hl with ⟨hl1, hl2⟩
      have hc : n - l - 1 = n - (l + 1) := by omega
      have ha : n - l = n - (l + 1) + 1 := by omega
      have hb : l - k = l + 1 - (k + 1) := by omega
      rw [hc, ha, hb]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
  have hsum_nat : (l - k) + (n - l + 1) = n - k + 1 := by omega
  have hC : C (((l - k : ℕ) : ℚ)) + C (((n - l + 1 : ℕ) : ℚ)) = C (((n - k + 1 : ℕ) : ℚ)) := by
    rw [← map_add, ← Nat.cast_add, hsum_nat]
  calc
    C (((l - k : ℕ) : ℚ)) * Polynomial.genocchi (l - (k + 1)) * X ^ (n - l) +
        C (((n - l + 1 : ℕ) : ℚ)) * Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)
        = (C (((l - k : ℕ) : ℚ)) + C (((n - l + 1 : ℕ) : ℚ))) *
            (Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)) := by ring
    _ = C (((n - k + 1 : ℕ) : ℚ)) *
          (Polynomial.genocchi (l - (k + 1)) * X ^ (n - l)) := by rw [hC]

/-- Exact $k$-th formal derivative of $p_n(X) = \sum_{l=0}^n G_l(X) X^{n-l}$ for $k \le n$:
$p_n^{(k)}(X) = \frac{(n + 1)!}{(n - k + 1)!} \sum_{l=k}^n G_{l-k}(X) X^{n-l}$. -/
theorem iteratedDerivative_genocchiPowerPoly {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (genocchiPowerPoly n) =
      C (((n + 1).factorial : ℚ) / ((n - k + 1).factorial : ℚ)) *
        ∑ l ∈ Finset.Icc k n, Polynomial.genocchi (l - k) * X ^ (n - l) := by
  induction k with
  | zero =>
    have hn1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, div_self hn1, map_one, one_mul,
      genocchiPowerPoly_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  | succ k ih =>
    have hkle : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkle, derivative_C_mul,
      derivative_sum_genocchi_mul_X_pow hkle, ← mul_assoc, ← C_mul]
    congr 2
    have hsub : n - k + 1 = (n - (k + 1) + 1) + 1 := by omega
    have hfac : (((n - (k + 1) + 1) + 1).factorial : ℚ) =
        (((n - (k + 1) + 1) + 1 : ℕ) : ℚ) * ((n - (k + 1) + 1).factorial : ℚ) :=
      mod_cast Nat.factorial_succ (n - (k + 1) + 1)
    rw [hsub, hfac]
    have h1 : (((n - (k + 1) + 1) + 1 : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h2 : ((n - (k + 1) + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]

private lemma sum_eval_genocchi_one {m : ℕ} (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range (m + 1), (Polynomial.genocchi r).eval 1) =
      2 - ∑ r ∈ Finset.range (m + 1), genocchiNumber r := by
  have hterm : ∀ r, (Polynomial.genocchi r).eval 1 =
      (if r = 1 then (2 : ℚ) else 0) - genocchiNumber r := fun r ↦ by
    have h := Polynomial.eval_genocchi_one_add_genocchiNumber r
    linarith
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- Repaired Bernoulli-basis expansion of $\sum_{l=0}^n G_l(X) X^{n-l}$ for $n \ge 1$:
$$\sum_{l=0}^n G_l(X) X^{n-l} =
C\!\left(-2\frac{G_{n+1}}{n + 1} +
  \sum_{k=1}^{n-1}\left(\sum_{j=1}^{n-k} (-1)^j
    \frac{\binom{n-k+1}{j}}{(n-k+1)\binom{k+j}{k}} G_{k+j} +
    2\frac{(-1)^{n-k+1} G_{n+1}}{(n + 1)\binom{n}{k}}\right)\right) +
\sum_{k=1}^n C\!\left(\frac{\binom{n+2}{k}}{n + 2}
  \left(2 - \sum_{l=k-1}^{n-1} G_{l+1-k} - 2 G_{n+1-k}\right)\right) B_k(X).$$ -/
theorem theorem_2_1_bernoulli_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l) =
      C (-2 * genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ) +
          ∑ k ∈ Finset.Ico 1 n,
            ((∑ j ∈ Finset.Icc 1 (n - k),
                ((-1 : ℚ) ^ j) *
                  (((n - k + 1).choose j : ℚ) /
                    (((n - k + 1 : ℕ) : ℚ) * ((k + j).choose k : ℚ))) *
                  genocchiNumber (k + j)) +
              2 * (((-1 : ℚ) ^ (n - k + 1)) * genocchiNumber (n + 1) /
                (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ))))) +
        ∑ k ∈ Finset.Icc 1 n,
          C ((((n + 2).choose k : ℚ) / ((n + 2 : ℕ) : ℚ)) *
              (2 - (∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k)) -
                2 * genocchiNumber (n + 1 - k))) *
            Polynomial.bernoulli k := by
  change genocchiPowerPoly n = _
  conv_lhs => rw [bernoulli_basis_expansion (natDegree_genocchiPowerPoly_le n)]
  congr 1
  · congr 1
    rw [genocchiPowerPoly_def, map_sum, Finset.sum_range_succ']
    simp only [Polynomial.genocchi_zero, zero_mul, map_zero, add_zero]
    have hsplit : (∑ k ∈ Finset.range n,
          Polynomial.uniformUmbralEval (Polynomial.genocchi (k + 1) * X ^ (n - (k + 1)))) =
        Polynomial.uniformUmbralEval (Polynomial.genocchi n * X ^ 0) +
          ∑ k ∈ Finset.Ico 1 n,
            Polynomial.uniformUmbralEval (Polynomial.genocchi k * X ^ (n - k)) := by
      have hre : (∑ k ∈ Finset.range n,
            Polynomial.uniformUmbralEval (Polynomial.genocchi (k + 1) * X ^ (n - (k + 1)))) =
          ∑ k ∈ Finset.Icc 1 n,
            Polynomial.uniformUmbralEval (Polynomial.genocchi k * X ^ (n - k)) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hre]
      have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self]
    rw [hsplit, pow_zero, mul_one, uniformUmbralEval_genocchi hn]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    rw [uniformUmbralEval_genocchi_mul_X_pow hk1 (n - k)]
    have hidx : n - k + k = n := Nat.sub_add_cancel (le_of_lt hkn)
    rw [hidx, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    congr 1
    congr 1
    rw [iteratedDerivative_genocchiPowerPoly (by omega : k - 1 ≤ n)]
    have hsub : n - (k - 1) + 1 = n + 2 - k := by omega
    rw [hsub]
    simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
    have h1 : (∑ l ∈ Finset.Icc (k - 1) n, (Polynomial.genocchi (l - (k - 1))).eval 1) =
        2 - (∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k)) -
          genocchiNumber (n + 1 - k) := by
      have hbij : (∑ l ∈ Finset.Icc (k - 1) n, (Polynomial.genocchi (l - (k - 1))).eval 1) =
          ∑ r ∈ Finset.range ((n + 1 - k) + 1), (Polynomial.genocchi r).eval 1 := by
        refine Finset.sum_bij (fun l _ ↦ l - (k - 1)) ?_ ?_ ?_ ?_
        · intro l hl
          rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro l₁ hl₁ l₂ hl₂ h
          rcases Finset.mem_Icc.mp hl₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hl₂ with ⟨h2, _⟩
          omega
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨r + (k - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro l _; rfl
      rw [hbij, sum_eval_genocchi_one (by omega : 1 ≤ n + 1 - k), Finset.sum_range_succ]
      have hbij2 : (∑ r ∈ Finset.range (n + 1 - k), genocchiNumber r) =
          ∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k) := by
        refine Finset.sum_bij (fun r _ ↦ r + (k - 1)) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro r₁ _ r₂ _ h; omega
        · intro l hl
          rcases Finset.mem_Ico.mp hl with ⟨h1, h2⟩
          exact ⟨l - (k - 1), Finset.mem_range.mpr (by omega), by omega⟩
        · intro r _
          congr 1
          omega
      rw [hbij2]
      ring
    have h0 : (∑ l ∈ Finset.Icc (k - 1) n,
          (Polynomial.genocchi (l - (k - 1))).eval 0 * (0 : ℚ) ^ (n - l)) =
        genocchiNumber (n + 1 - k) := by
      rw [Finset.sum_eq_single n]
      · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_genocchi_zero]
        congr 1
        omega
      · intro l hl hne
        rcases Finset.mem_Icc.mp hl with ⟨_, h2⟩
        rw [zero_pow (by omega : n - l ≠ 0), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩) hnot
    rw [h1, h0]
    have hfac : ((n + 1).factorial : ℚ) / ((n + 2 - k).factorial : ℚ) / (k.factorial : ℚ) =
        ((n + 2).choose k : ℚ) / ((n + 2 : ℕ) : ℚ) := by
      have hch : ((n + 2).choose k : ℚ) * (k.factorial : ℚ) * ((n + 2 - k).factorial : ℚ) =
          ((n + 2).factorial : ℚ) :=
        mod_cast Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 2 by omega)
      have hf2 : ((n + 2).factorial : ℚ) = ((n + 2 : ℕ) : ℚ) * ((n + 1).factorial : ℚ) :=
        mod_cast Nat.factorial_succ (n + 1)
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk_ne : ((n + 2 - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn2_ne : ((n + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hk_ne, hnk_ne, hn2_ne]
      linarith [hch, hf2]
    calc
      (((n + 1).factorial : ℚ) / ((n + 2 - k).factorial : ℚ) *
            (2 - ∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k) -
              genocchiNumber (n + 1 - k)) -
          ((n + 1).factorial : ℚ) / ((n + 2 - k).factorial : ℚ) *
            genocchiNumber (n + 1 - k)) / (k.factorial : ℚ)
          = (((n + 1).factorial : ℚ) / ((n + 2 - k).factorial : ℚ) / (k.factorial : ℚ)) *
              (2 - ∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k) -
                2 * genocchiNumber (n + 1 - k)) := by ring
      _ = (((n + 2).choose k : ℚ) / ((n + 2 : ℕ) : ℚ)) *
            (2 - ∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k) -
              2 * genocchiNumber (n + 1 - k)) := by rw [hfac]

/-- Repaired Corollary 2.2: substituting $G_{m+1} = (m + 1) E_m(0)$ into
`theorem_2_1_bernoulli_expansion` (and dropping the vanishing $l = k - 1$ term $G_0 = 0$) for
$n \ge 1$. -/
theorem corollary_2_2_euler_coeff {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l) =
      C (-2 * (Polynomial.euler n).eval 0 +
          ∑ k ∈ Finset.Ico 1 n,
            ((∑ j ∈ Finset.Icc 1 (n - k),
                ((-1 : ℚ) ^ j) *
                  ((((k + j : ℕ) : ℚ) * ((n - k + 1).choose j : ℚ)) /
                    (((n - k + 1 : ℕ) : ℚ) * ((k + j).choose j : ℚ))) *
                  (Polynomial.euler (k + j - 1)).eval 0) +
              2 * (((-1 : ℚ) ^ (n - k + 1)) * (Polynomial.euler n).eval 0 /
                (n.choose k : ℚ)))) +
        ∑ k ∈ Finset.Icc 1 n,
          C ((((n + 2).choose k : ℚ) / ((n + 2 : ℕ) : ℚ)) *
              (2 - (∑ l ∈ Finset.Ico k n,
                  (((l - k + 1 : ℕ) : ℚ) * (Polynomial.euler (l - k)).eval 0)) -
                2 * (((n - k + 1 : ℕ) : ℚ) * (Polynomial.euler (n - k)).eval 0))) *
            Polynomial.bernoulli k := by
  rw [theorem_2_1_bernoulli_expansion hn]
  congr 1
  · congr 1
    have hfirst : -2 * genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ) =
        -2 * (Polynomial.euler n).eval 0 := by
      rw [genocchiNumber_add_one_eq_mul_eval_euler_zero]
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
      have hidx : k + j = (k + j - 1) + 1 := by omega
      have hch : (k + j).choose k = (k + j).choose j := by
        rw [← Nat.choose_symm (Nat.le_add_right k j), Nat.add_sub_cancel_left]
      rw [hch]
      conv_lhs => rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero, ← hidx]
      ring
    · rw [genocchiNumber_add_one_eq_mul_eval_euler_zero]
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    congr 2
    have hdrop : (∑ l ∈ Finset.Ico (k - 1) n, genocchiNumber (l + 1 - k)) =
        ∑ l ∈ Finset.Ico k n, genocchiNumber (l + 1 - k) := by
      have hIco : Finset.Ico (k - 1) n = insert (k - 1) (Finset.Ico k n) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp; omega)]
      have h0 : k - 1 + 1 - k = 0 := by omega
      rw [h0, genocchiNumber_zero, zero_add]
    rw [hdrop]
    have hsum : (∑ l ∈ Finset.Ico k n, genocchiNumber (l + 1 - k)) =
        ∑ l ∈ Finset.Ico k n, ((l - k + 1 : ℕ) : ℚ) * (Polynomial.euler (l - k)).eval 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hkl : k ≤ l := (Finset.mem_Ico.mp hl).1
      have hidx : l + 1 - k = (l - k) + 1 := by omega
      rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero]
    have hlast : genocchiNumber (n + 1 - k) =
        ((n - k + 1 : ℕ) : ℚ) * (Polynomial.euler (n - k)).eval 0 := by
      have hidx : n + 1 - k = (n - k) + 1 := by omega
      rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero]
    rw [hsum, hlast]

/-- Repaired Euler-basis expansion of $\sum_{l=0}^n G_l(X) X^{n-l}$ for all $n \in \mathbb{N}$:
$$\sum_{l=0}^n G_l(X) X^{n-l} =
\sum_{k=0}^{n-1} C\!\left(\binom{n + 1}{k} -
  \frac{\binom{n + 1}{k}}{2} \sum_{l=k}^{n-1} G_{l - k}\right) E_k(X).$$ -/
theorem theorem_2_3_euler_expansion (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l) =
      ∑ k ∈ Finset.range n,
        C ((((n + 1).choose k : ℚ)) -
            (((n + 1).choose k : ℚ) / 2) *
              ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k)) *
          Polynomial.euler k := by
  change genocchiPowerPoly n = _
  conv_lhs => rw [euler_basis_expansion (natDegree_genocchiPowerPoly_le n)]
  rw [Finset.sum_range_succ]
  have htop : C (((Polynomial.derivative^[n] (genocchiPowerPoly n)).eval 1 +
        (Polynomial.derivative^[n] (genocchiPowerPoly n)).eval 0) / (2 * (n.factorial : ℚ))) *
      Polynomial.euler n = 0 := by
    rw [iteratedDerivative_genocchiPowerPoly (le_refl n)]
    simp [Finset.Icc_self]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  congr 1
  congr 1
  rw [iteratedDerivative_genocchiPowerPoly (le_of_lt hkn)]
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
  have h1 : (∑ l ∈ Finset.Icc k n, (Polynomial.genocchi (l - k)).eval 1) =
      2 - (∑ l ∈ Finset.Ico k n, genocchiNumber (l - k)) - genocchiNumber (n - k) := by
    have hbij : (∑ l ∈ Finset.Icc k n, (Polynomial.genocchi (l - k)).eval 1) =
        ∑ r ∈ Finset.range ((n - k) + 1), (Polynomial.genocchi r).eval 1 := by
      refine Finset.sum_bij (fun l _ ↦ l - k) ?_ ?_ ?_ ?_
      · intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro l₁ hl₁ l₂ hl₂ h
        rcases Finset.mem_Icc.mp hl₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hl₂ with ⟨h2, _⟩
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨r + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l _; rfl
    rw [hbij, sum_eval_genocchi_one (by omega : 1 ≤ n - k), Finset.sum_range_succ]
    have hbij2 : (∑ r ∈ Finset.range (n - k), genocchiNumber r) =
        ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k) := by
      refine Finset.sum_bij (fun r _ ↦ r + k) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r₁ _ r₂ _ h; omega
      · intro l hl
        rcases Finset.mem_Ico.mp hl with ⟨h1, h2⟩
        exact ⟨l - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _; simp
    rw [hbij2]
    ring
  have h0 : (∑ l ∈ Finset.Icc k n,
        (Polynomial.genocchi (l - k)).eval 0 * (0 : ℚ) ^ (n - l)) =
      genocchiNumber (n - k) := by
    rw [Finset.sum_eq_single n]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_genocchi_zero]
    · intro l hl hne
      rcases Finset.mem_Icc.mp hl with ⟨_, h2⟩
      rw [zero_pow (by omega : n - l ≠ 0), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_of_lt hkn, le_refl n⟩) hnot
  rw [h1, h0]
  have hch : ((n + 1).factorial : ℚ) / ((n - k + 1).factorial : ℚ) / (k.factorial : ℚ) =
      ((n + 1).choose k : ℚ) := by
    have hc : ((n + 1).choose k : ℚ) * (k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ) =
        ((n + 1).factorial : ℚ) :=
      mod_cast Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
    have hsub : n + 1 - k = n - k + 1 := by omega
    rw [hsub] at hc
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_ne, hnk_ne]
    linarith [hc]
  calc
    (((n + 1).factorial : ℚ) / ((n - k + 1).factorial : ℚ) *
          (2 - ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k) - genocchiNumber (n - k)) +
        ((n + 1).factorial : ℚ) / ((n - k + 1).factorial : ℚ) * genocchiNumber (n - k)) /
        (2 * (k.factorial : ℚ))
        = (((n + 1).factorial : ℚ) / ((n - k + 1).factorial : ℚ) / (k.factorial : ℚ)) *
            (1 - (1 / 2 : ℚ) * ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k)) := by ring
    _ = ((n + 1).choose k : ℚ) *
          (1 - (1 / 2 : ℚ) * ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k)) := by rw [hch]
    _ = ((n + 1).choose k : ℚ) -
          (((n + 1).choose k : ℚ) / 2) * ∑ l ∈ Finset.Ico k n, genocchiNumber (l - k) := by ring

/-- Repaired Corollary 2.4: substituting $G_{m+1} = (m + 1) E_m(0)$ into
`theorem_2_3_euler_expansion` (and dropping the vanishing $l = k$ term $G_0 = 0$) for all
$n \in \mathbb{N}$. -/
theorem corollary_2_4_euler_coeff (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), Polynomial.genocchi l * X ^ (n - l) =
      ∑ k ∈ Finset.range n,
        C ((((n + 1).choose k : ℚ)) -
            (((n + 1).choose k : ℚ) / 2) *
              ∑ l ∈ Finset.Ico (k + 1) n,
                (((l - k : ℕ) : ℚ) * (Polynomial.euler (l - k - 1)).eval 0)) *
          Polynomial.euler k := by
  rw [theorem_2_3_euler_expansion n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  congr 2
  have hIco : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), Nat.sub_self, genocchiNumber_zero, zero_add]
  congr 2
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkl : k + 1 ≤ l := (Finset.mem_Ico.mp hl).1
  have hidx : l - k = (l - k - 1) + 1 := by omega
  conv_lhs => rw [hidx, genocchiNumber_add_one_eq_mul_eval_euler_zero, ← hidx]

end FirstPolynomialFamily

end Papers.arxiv_1209_0628

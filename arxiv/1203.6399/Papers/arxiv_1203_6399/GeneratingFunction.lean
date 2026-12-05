/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Jong Jin Seo,
   "Explicit Formulas involving q-Euler Numbers and Polynomials", arXiv:1203.6399 (v1),
   https://arxiv.org/abs/1203.6399, DOI: https://doi.org/10.1155/2012/298531. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_1203_6399.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating Function, Operator Identities, and Theorem 1 for Kim's $q$-Euler Polynomials

This module formalizes the first half of Section 2 (`ON KIM'S q-EULER NUMBERS AND POLYNOMIALS`)
of Serkan Aracı, Mehmet Acikgoz, and Jong Jin Seo, *Explicit Formulas involving $q$-Euler
Numbers and Polynomials* (`arXiv:1203.6399v1`):
- the formal exponential generating function $F_x^q(t) = \sum_{n=0}^\infty \widetilde{E}_{n,q}(x)
  \frac{t^n}{n!}$ (Eq. (2.1)), its functional equation
  $(q e^t + 1) F_x^q(t) = [2]_q e^{xt}$ (Eq. (2.2)), the iterated differential
  operator equations (Eq. (2.3), Eq. (2.4), Eq. (2.5)), and
  constant-term extraction (Eq. (2.7));
- the $p$-adic analytic generating function $\sum_{n=0}^\infty \widetilde{E}_{n,q}(x)
  \frac{t^n}{n!} = \frac{[2]_q}{q \exp(t) + 1} \exp(x t)$ on $\mathbb{Z}_p$;
- the master polynomial identity (Eq. (2.8))
  $$\sum_{j=0}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
    \widetilde{E}_{k+m-j,q}(X) = [2]_q X^k (X - 1)^m;$$
- formal differentiation (Eq. (2.9)), the $x$-derivative identity, definite
  integration over $[0, 1]$ (Eq. (2.10)), the Beta-integral identity
  (Eq. (2.11)), and Theorem 1 together with its $m = k + 1$ specialization.

## Main declarations

- `qEulerEGF`, `qEulerEGF_functional_eq`, `qEulerEGF_diff_op_eq`, `qEulerEGF_double_diff_op_eq`:
  formal exponential generating function $F_x^q(t)$ and differential operator equations.
- `hasSum_qEulerPoly_div_factorial`: $p$-adic analytic exponential generating function.
- `sum_max_choose_mul_qEulerPoly`, `sum_max_choose_mul_qEulerPoly_eval`: master polynomial
  identity (Eq. (2.8)).
- `derivative_qEulerPoly_succ`, `derivative_qEulerPoly`,
  `sum_max_choose_mul_derivative_qEulerPoly`: formal derivative identities.
- `antideriv_qEulerPoly_eval_sub`, `intervalIntegral_qEulerPoly`, `eq9_antideriv_identity`:
  definite integration over $[0, 1]$ and Beta-function evaluation.
- `theorem1_sum_choose_div`, `theorem1_succ_right`: Theorem 1 and its $m = k + 1$ corollary.

## Source correspondence

- `main.tex` (Section 2, lines 289–426):
  - Eq. (2.1): `qEulerEGF`, `hasSum_qEulerPoly_div_factorial`.
  - Eq. (2.2): `qEulerEGF_functional_eq`.
  - Eq. (2.3), Eq. (2.4), Eq. (2.5): `qEulerEGF_diff_op_eq`,
    `qEulerEGF_double_diff_op_eq`.
  - Eq. (2.7): `constantCoeff_derivative_qEulerEGF`,
    `constantCoeff_exp_mul_derivative_qEulerEGF`.
  - Eq. (2.8): `sum_max_choose_mul_qEulerPoly`, `sum_max_choose_mul_qEulerPoly_eval`.
  - Eq. (2.9): `derivative_qEulerPoly_succ`, `derivative_qEulerPoly`.
  - Eq. (2.10): `antideriv_qEulerPoly_eval_sub`, `intervalIntegral_qEulerPoly`.
  - Eq. (2.11): `eq9_antideriv_identity`.
  - Theorem 1 (lines 394–408): `theorem1_sum_choose_div`.
  - Corollary at lines 410–416: `theorem1_succ_right`.
  - Unnumbered derivative identity at lines 418–425: `sum_max_choose_mul_derivative_qEulerPoly`.
-/

@[expose] public section

namespace Papers.arxiv_1203_6399

open Filter Topology Finset
open PaperLib
open scoped Polynomial PowerSeries

/-! ### 1. Formal exponential generating function and operator identities -/

section FormalEGF

variable {K : Type*} [Field K] [CharZero K]

/-- Formal exponential generating function
$F_x^q(t) = \sum_{n=0}^\infty \widetilde{E}_{n,q}(x) \frac{t^n}{n!}$ in $K\llbracket t \rrbracket$
(Eq. (2.1)). -/
noncomputable def qEulerEGF (q x : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (qEulerPoly q n).eval x / (n.factorial : K)

omit [CharZero K] in
/-- Coefficient formula for `qEulerEGF`: $[t^n] F_x^q(t) = \widetilde{E}_{n,q}(x) / n!$. -/
@[simp, grind =]
theorem coeff_qEulerEGF (q x : K) (n : ℕ) :
    PowerSeries.coeff n (qEulerEGF q x) = (qEulerPoly q n).eval x / (n.factorial : K) :=
  PowerSeries.coeff_mk n _

/-- Constant term of the $N$-th formal derivative of $F_x^q(t)$ (Eq. (2.7), first
part): $(D^N F_x^q)[0] = \widetilde{E}_{N,q}(x)$. -/
theorem constantCoeff_derivative_qEulerEGF (q x : K) (N : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative (R := K) ^[N]) (qEulerEGF q x)) =
      (qEulerPoly q N).eval x := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_iterate_derivative,
    zero_add, coeff_qEulerEGF]
  have hasc : Nat.ascFactorial 1 N = N.factorial := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Nat.ascFactorial_succ, Nat.factorial_succ, ih]
      ring
  rw [hasc, zero_add]
  have hfac : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp [hfac]

/-- Constant term of $e^t D^N F_x^q(t)$ (Eq. (2.7), second part):
$(e^t D^N F_x^q)[0] = \widetilde{E}_{N,q}(x)$. -/
theorem constantCoeff_exp_mul_derivative_qEulerEGF (q x : K) (N : ℕ) :
    PowerSeries.constantCoeff
        (PowerSeries.exp K * (PowerSeries.derivative (R := K) ^[N]) (qEulerEGF q x)) =
      (qEulerPoly q N).eval x := by
  rw [map_mul, PowerSeries.constantCoeff_exp, one_mul, constantCoeff_derivative_qEulerEGF]

/-- Functional equation $(q e^t + 1) F_x^q(t) = [2]_q e^{xt}$ in $K\llbracket t \rrbracket$
(Eq. (2.2)). -/
theorem qEulerEGF_functional_eq {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : K) :
    (PowerSeries.C q * PowerSeries.exp K + 1) * qEulerEGF q x =
      PowerSeries.C (QAnalogue.qInt q 2) * PowerSeries.rescale x (PowerSeries.exp K) := by
  ext n
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  simp only [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, coeff_qEulerEGF]
  have hsum :
      (∑ p ∈ HasAntidiagonal.antidiagonal n,
          (1 / (p.1.factorial : K)) * ((qEulerPoly q p.2).eval x / (p.2.factorial : K))) =
        (∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (qEulerPoly q l).eval x) /
          (n.factorial : K) := by
    rw [Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch : (n.choose (n - l) : K) * ((n - l).factorial : K) * (l.factorial : K) =
        (n.factorial : K) := by
      have hnat : n.choose (n - l) * (n - l).factorial * l.factorial = n.factorial := by
        rw [Nat.choose_symm hln]
        calc n.choose l * (n - l).factorial * l.factorial
            = n.choose l * l.factorial * (n - l).factorial := by ring
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hln
      exact_mod_cast hnat
    have hf1 : ((n - l).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub_idx : n + 1 - 1 - l = n - l := by omega
    rw [hsub_idx]
    field_simp [hf1, hf2, hfac_n]
    linear_combination -(qEulerPoly q (n - l)).eval x * hch
  rw [hsum]
  have happ := Polynomial.eval_frobeniusEuler_add (-q⁻¹) x (1 : K) n
  simp only [one_pow, mul_one] at happ
  change (qEulerPoly q n).eval (x + 1) =
    ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (qEulerPoly q l).eval x at happ
  rw [← happ]
  have hdiff := Polynomial.eval_frobeniusEuler_add_one_sub
    (neg_inv_ne_one_of_add_ne_zero hq0 hq1) x n
  change (qEulerPoly q n).eval (x + 1) - -q⁻¹ * (qEulerPoly q n).eval x =
    (1 - -q⁻¹) * x ^ n at hdiff
  have hmul : q * (qEulerPoly q n).eval (x + 1) + (qEulerPoly q n).eval x =
      QAnalogue.qInt q 2 * x ^ n := by
    have hqdiff := congr_arg (q * ·) hdiff
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    field_simp [hq0] at hqdiff ⊢
    linear_combination hqdiff
  field_simp [hfac_n]
  linear_combination hmul

omit [CharZero K] in
private noncomputable def psDeriv : Module.End K K⟦X⟧ :=
  (PowerSeries.derivative (R := K)).toLinearMap

omit [CharZero K] in
private lemma psDeriv_apply (f : K⟦X⟧) :
    psDeriv (K := K) f = PowerSeries.derivative (R := K) f := rfl

private lemma derivative_rescale_exp (y : K) :
    PowerSeries.derivative (R := K) (PowerSeries.rescale y (PowerSeries.exp K)) =
      PowerSeries.C y * PowerSeries.rescale y (PowerSeries.exp K) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale]
  simp only [PowerSeries.coeff_exp, map_div₀, map_one, map_mul, map_add, map_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

private lemma psDeriv_exp_mul (f : K⟦X⟧) :
    psDeriv (K := K) (PowerSeries.exp K * f) = PowerSeries.exp K * (psDeriv (K := K) + 1) f := by
  rw [psDeriv_apply, Derivation.leibniz, PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul,
    LinearMap.add_apply, one_apply_eq_self, psDeriv_apply, mul_add]
  ring

private lemma iterate_psDeriv_exp_mul (m : ℕ) (f : K⟦X⟧) :
    (psDeriv (K := K) ^ m) (PowerSeries.exp K * f) =
      PowerSeries.exp K * ((psDeriv (K := K) + 1) ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (psDeriv (K := K)) m, mul_apply_eq_comp, ih, psDeriv_exp_mul]
    change PowerSeries.exp K * ((psDeriv (K := K) + 1) * (psDeriv (K := K) + 1) ^ m) f = _
    rw [← pow_succ' (psDeriv (K := K) + 1) m]

private lemma iterate_psDeriv_rescale_exp (y : K) (m : ℕ) :
    (psDeriv (K := K) ^ m) (PowerSeries.rescale y (PowerSeries.exp K)) =
      PowerSeries.C (y ^ m) * PowerSeries.rescale y (PowerSeries.exp K) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (psDeriv (K := K)) m, mul_apply_eq_comp, ih, psDeriv_apply, Derivation.leibniz,
      PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      derivative_rescale_exp, pow_succ, map_mul]
    ring

private lemma psDeriv_evalNegHom_exp_mul (f : K⟦X⟧) :
    psDeriv (K := K) (PowerSeries.evalNegHom (PowerSeries.exp K) * f) =
      PowerSeries.evalNegHom (PowerSeries.exp K) * (psDeriv (K := K) - 1) f := by
  have hneg1 : PowerSeries.evalNegHom (PowerSeries.exp K) =
      PowerSeries.rescale (-1 : K) (PowerSeries.exp K) := rfl
  rw [psDeriv_apply, hneg1, Derivation.leibniz, derivative_rescale_exp, smul_eq_mul,
    smul_eq_mul, LinearMap.sub_apply, one_apply_eq_self, psDeriv_apply, mul_sub]
  simp only [map_neg, map_one, neg_mul, one_mul]
  ring

private lemma iterate_psDeriv_evalNegHom_exp_mul (m : ℕ) (f : K⟦X⟧) :
    (psDeriv (K := K) ^ m) (PowerSeries.evalNegHom (PowerSeries.exp K) * f) =
      PowerSeries.evalNegHom (PowerSeries.exp K) * ((psDeriv (K := K) - 1) ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' (psDeriv (K := K)) m, mul_apply_eq_comp, ih, psDeriv_evalNegHom_exp_mul]
    change PowerSeries.evalNegHom (PowerSeries.exp K) *
      ((psDeriv (K := K) - 1) * (psDeriv (K := K) - 1) ^ m) f = _
    rw [← pow_succ' (psDeriv (K := K) - 1) m]

omit [CharZero K] in
private lemma pow_psDeriv_C_mul (m : ℕ) (c : K) (g : K⟦X⟧) :
    (psDeriv (K := K) ^ m) (PowerSeries.C c * g) =
      PowerSeries.C c * (psDeriv (K := K) ^ m) g := by
  rw [← PowerSeries.smul_eq_C_mul, LinearMap.map_smul_of_tower, PowerSeries.smul_eq_C_mul]

/-- First iterated differential operator identity (Eq. (2.3)):
$q e^t (D + I)^k F_x^q + D^k F_x^q = [2]_q x^k e^{xt}$ in $K\llbracket t \rrbracket$. -/
theorem qEulerEGF_diff_op_eq {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : K) (k : ℕ) :
    PowerSeries.C q * PowerSeries.exp K *
        (((PowerSeries.derivative (R := K)).toLinearMap + 1) ^ k) (qEulerEGF q x) +
      ((PowerSeries.derivative (R := K)).toLinearMap ^ k) (qEulerEGF q x) =
      PowerSeries.C (QAnalogue.qInt q 2 * x ^ k) * PowerSeries.rescale x (PowerSeries.exp K) := by
  change PowerSeries.C q * PowerSeries.exp K * ((psDeriv (K := K) + 1) ^ k) (qEulerEGF q x) +
      (psDeriv (K := K) ^ k) (qEulerEGF q x) = _
  have hfun := congr_arg (psDeriv (K := K) ^ k) (qEulerEGF_functional_eq hq0 hq1 x)
  rw [add_mul, one_mul, map_add, mul_assoc (PowerSeries.C q), pow_psDeriv_C_mul,
    iterate_psDeriv_exp_mul, pow_psDeriv_C_mul, iterate_psDeriv_rescale_exp,
    ← mul_assoc (PowerSeries.C (QAnalogue.qInt q 2)), ← map_mul] at hfun
  simpa only [mul_assoc] using hfun

/-- Second iterated differential operator identity (Eq. (2.5)):
$q e^t D^m (D + I)^k F_x^q + D^k (D - I)^m F_x^q = [2]_q x^k (x - 1)^m e^{xt}$. -/
theorem qEulerEGF_double_diff_op_eq {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (x : K) (k m : ℕ) :
    PowerSeries.C q * PowerSeries.exp K *
        (((PowerSeries.derivative (R := K)).toLinearMap ^ m)
          ((((PowerSeries.derivative (R := K)).toLinearMap + 1) ^ k) (qEulerEGF q x))) +
      ((PowerSeries.derivative (R := K)).toLinearMap ^ k)
        ((((PowerSeries.derivative (R := K)).toLinearMap - 1) ^ m) (qEulerEGF q x)) =
      PowerSeries.C (QAnalogue.qInt q 2 * x ^ k * (x - 1) ^ m) *
        PowerSeries.rescale x (PowerSeries.exp K) := by
  change PowerSeries.C q * PowerSeries.exp K *
        ((psDeriv (K := K) ^ m) (((psDeriv (K := K) + 1) ^ k) (qEulerEGF q x))) +
      (psDeriv (K := K) ^ k) (((psDeriv (K := K) - 1) ^ m) (qEulerEGF q x)) = _
  have h3 := congr_arg (PowerSeries.evalNegHom (PowerSeries.exp K) * ·)
    (qEulerEGF_diff_op_eq hq0 hq1 x k)
  change PowerSeries.evalNegHom (PowerSeries.exp K) *
      (PowerSeries.C q * PowerSeries.exp K * ((psDeriv (K := K) + 1) ^ k) (qEulerEGF q x) +
        (psDeriv (K := K) ^ k) (qEulerEGF q x)) = _ at h3
  rw [mul_add, ← mul_assoc (PowerSeries.evalNegHom (PowerSeries.exp K)),
    ← mul_assoc (PowerSeries.evalNegHom (PowerSeries.exp K)),
    mul_comm (PowerSeries.evalNegHom (PowerSeries.exp K)) (PowerSeries.C q),
    mul_assoc (PowerSeries.C q),
    mul_comm (PowerSeries.evalNegHom (PowerSeries.exp K)) (PowerSeries.exp K),
    PowerSeries.exp_mul_exp_neg_eq_one, mul_one,
    ← mul_assoc (PowerSeries.evalNegHom (PowerSeries.exp K)),
    mul_comm (PowerSeries.evalNegHom (PowerSeries.exp K)) (PowerSeries.C _),
    mul_assoc (PowerSeries.C _)] at h3
  have hexp_shift : PowerSeries.evalNegHom (PowerSeries.exp K) *
      PowerSeries.rescale x (PowerSeries.exp K) =
        PowerSeries.rescale (x - 1) (PowerSeries.exp K) := by
    have hneg1 : PowerSeries.evalNegHom (PowerSeries.exp K) =
        PowerSeries.rescale (-1 : K) (PowerSeries.exp K) := rfl
    rw [hneg1, PowerSeries.exp_mul_exp_eq_exp_add, neg_add_eq_sub]
  rw [hexp_shift] at h3
  have hDm := congr_arg (psDeriv (K := K) ^ m) h3
  rw [map_add, pow_psDeriv_C_mul, iterate_psDeriv_evalNegHom_exp_mul, pow_psDeriv_C_mul,
    iterate_psDeriv_rescale_exp] at hDm
  have hDm_exp := congr_arg (PowerSeries.exp K * ·) hDm
  have hcomm_op : ((psDeriv (K := K) - 1) ^ m) ((psDeriv (K := K) ^ k) (qEulerEGF q x)) =
      (psDeriv (K := K) ^ k) (((psDeriv (K := K) - 1) ^ m) (qEulerEGF q x)) := by
    change ((psDeriv (K := K) - 1) ^ m * psDeriv (K := K) ^ k) (qEulerEGF q x) =
      (psDeriv (K := K) ^ k * (psDeriv (K := K) - 1) ^ m) (qEulerEGF q x)
    rw [Commute.pow_pow (Commute.sub_left (Commute.refl _) (Commute.one_left _)) m k]
  rw [mul_add, ← mul_assoc (PowerSeries.exp K),
    mul_comm (PowerSeries.exp K) (PowerSeries.C q), mul_assoc (PowerSeries.C q),
    ← mul_assoc (PowerSeries.exp K), ← mul_assoc (PowerSeries.exp K),
    mul_comm (PowerSeries.exp K) (PowerSeries.C (QAnalogue.qInt q 2 * x ^ k)),
    mul_assoc (PowerSeries.C (QAnalogue.qInt q 2 * x ^ k)),
    ← mul_assoc (PowerSeries.exp K), PowerSeries.exp_mul_exp_neg_eq_one, one_mul, hcomm_op,
    mul_comm (PowerSeries.exp K) (PowerSeries.C ((x - 1) ^ m)),
    mul_assoc (PowerSeries.C ((x - 1) ^ m)),
    ← hexp_shift, ← mul_assoc (PowerSeries.exp K), PowerSeries.exp_mul_exp_neg_eq_one,
    one_mul, ← mul_assoc (PowerSeries.C (QAnalogue.qInt q 2 * x ^ k)),
    ← map_mul] at hDm_exp
  simpa only [mul_assoc] using hDm_exp

end FormalEGF

/-! ### 2. $p$-adic analytic exponential generating function -/

section PadicEGF

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- $p$-adic analytic exponential generating function (Eq. (2.1)):
$\sum_{n=0}^\infty \widetilde{E}_{n,q}(x) \frac{t^n}{n!} =
\frac{[2]_q}{q \exp(t) + 1} \exp(x t)$. -/
theorem hasSum_qEulerPoly_div_factorial (hp2 : p ≠ 2) {q x t : K} (hq : ‖q - 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) (hxt : ‖x * t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ (qEulerPoly q n).eval x * t ^ n / (n.factorial : K))
      ((QAnalogue.qInt q 2 / (q * Padic.exp t + 1)) * Padic.exp (x * t)) := by
  have h := PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial hp2 hq ht hxt
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  have hden : q * Padic.exp t + 1 ≠ 0 := PadicInt.q_mul_exp_add_one_ne_zero hp2 hq ht
  have hsub : Padic.exp t - (-q)⁻¹ ≠ 0 := PadicInt.exp_sub_neg_inv_ne_zero hp2 hq ht
  have heq : (1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (x * t) =
      (QAnalogue.qInt q 2 / (q * Padic.exp t + 1)) * Padic.exp (x * t) := by
    congr 1
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    field_simp [hq0, hden, hsub]
    ring
  simpa only [qEulerPoly_def, heq] using h

end PadicEGF

/-! ### 3. Master polynomial identity (Eq. (2.8)) -/

section MasterIdentity

variable {K : Type*} [Field K]

/-- Base case $m = 0$ of Eq. (2.8):
$\sum_{j=0}^k \left(q \binom{k}{j} + (-1)^j \binom{0}{j}\right) \widetilde{E}_{k-j,q}(X) =
[2]_q X^k$. -/
theorem sum_choose_mul_qEulerPoly_zero_right {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * ((0 : ℕ).choose j : K)) •
        qEulerPoly q (k - j) =
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k := by
  have happ := Polynomial.frobeniusEuler_comp_X_add_C (-q⁻¹) (1 : K) k
  simp only [one_pow, mul_one, Polynomial.C_1] at happ
  change (qEulerPoly q k).comp (Polynomial.X + 1) =
    ∑ l ∈ Finset.range (k + 1), Polynomial.C (k.choose l : K) * qEulerPoly q l at happ
  have hrefl :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : K) • qEulerPoly q (k - j)) =
        (qEulerPoly q k).comp (Polynomial.X + 1) := by
    rw [happ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.choose_symm hjk, Nat.sub_sub_self hjk, Polynomial.smul_eq_C_mul]
  have hsplit :
      (∑ j ∈ Finset.range (k + 1),
          (q * (k.choose j : K) + (-1 : K) ^ j * ((0 : ℕ).choose j : K)) •
            qEulerPoly q (k - j)) =
        Polynomial.C q *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : K) • qEulerPoly q (k - j)) +
          qEulerPoly q k := by
    simp only [add_smul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul, mul_assoc]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
        simp
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  rw [hsplit, hrefl]
  have hdiff := Polynomial.frobeniusEuler_comp_X_add_one_sub
    (neg_inv_ne_one_of_add_ne_zero hq0 hq1) k
  change (qEulerPoly q k).comp (Polynomial.X + 1) - Polynomial.C (-q⁻¹) * qEulerPoly q k =
    Polynomial.C (1 - -q⁻¹) * Polynomial.X ^ k at hdiff
  have hqdiff := congr_arg (Polynomial.C q * ·) hdiff
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  have hmul : Polynomial.C q * (Polynomial.C (1 - -q⁻¹) * Polynomial.X ^ k) =
      Polynomial.C (1 + q) * Polynomial.X ^ k := by
    rw [← mul_assoc, ← map_mul]
    congr 2
    field_simp [hq0]
    ring
  rw [hmul] at hqdiff
  have hmul' : Polynomial.C q *
      ((qEulerPoly q k).comp (Polynomial.X + 1) - Polynomial.C (-q⁻¹) * qEulerPoly q k) =
        Polynomial.C q * (qEulerPoly q k).comp (Polynomial.X + 1) + qEulerPoly q k := by
    rw [mul_sub, ← mul_assoc, ← map_mul]
    have hqq : q * -q⁻¹ = -1 := by field_simp [hq0]
    rw [hqq, map_neg, map_one]
    ring
  rw [hmul'] at hqdiff
  exact hqdiff

private noncomputable def eq6Sum (q : K) (k m : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (max k m + 1),
    (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) • qEulerPoly q (k + m - j)

private lemma eq6Sum_eq_sum_of_le (q : K) {k m N : ℕ} (hN : max k m ≤ N) :
    eq6Sum q k m =
      ∑ j ∈ Finset.range (N + 1),
        (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) • qEulerPoly q (k + m - j) := by
  rw [eq6Sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun j _ hj ↦ ?_
  have hgt : max k m < j := by
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
    exact hj
  have hjk : k < j := lt_of_le_of_lt (le_max_left k m) hgt
  have hjm : m < j := lt_of_le_of_lt (le_max_right k m) hgt
  rw [Nat.choose_eq_zero_of_lt hjk, Nat.choose_eq_zero_of_lt hjm]
  simp

private lemma eq6Sum_succ_right (q : K) (k m : ℕ) :
    eq6Sum q k (m + 1) = eq6Sum q (k + 1) m - eq6Sum q k m := by
  let N := max (k + 1) (m + 1)
  have h1 : eq6Sum q k (m + 1) =
      ∑ j ∈ Finset.range (N + 1),
        (q * (k.choose j : K) + (-1 : K) ^ j * ((m + 1).choose j : K)) •
          qEulerPoly q (k + (m + 1) - j) :=
    eq6Sum_eq_sum_of_le q (max_le_max (Nat.le_succ k) le_rfl)
  have h2 : eq6Sum q (k + 1) m =
      ∑ j ∈ Finset.range (N + 1),
        (q * ((k + 1).choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
          qEulerPoly q (k + 1 + m - j) :=
    eq6Sum_eq_sum_of_le q (max_le_max le_rfl (Nat.le_succ m))
  have h3 : eq6Sum q k m =
      ∑ j ∈ Finset.range (N + 1),
        (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
          qEulerPoly q (k + m - j) :=
    eq6Sum_eq_sum_of_le q (max_le_max (Nat.le_succ k) (Nat.le_succ m))
  rw [h1, h2, h3, Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N,
    Finset.sum_range_succ _ N]
  have hN_gt : max k m < N := by
    dsimp [N]
    omega
  have h3_last :
      (q * (k.choose N : K) + (-1 : K) ^ N * (m.choose N : K)) • qEulerPoly q (k + m - N) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_left k m) hN_gt),
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (le_max_right k m) hN_gt)]
    simp
  rw [h3_last, add_zero]
  have h0 :
      (q * ((k + 1).choose 0 : K) + (-1 : K) ^ 0 * (m.choose 0 : K)) •
          qEulerPoly q (k + 1 + m - 0) =
        (q * (k.choose 0 : K) + (-1 : K) ^ 0 * ((m + 1).choose 0 : K)) •
          qEulerPoly q (k + (m + 1) - 0) := by
    have hidx : k + 1 + m - 0 = k + (m + 1) - 0 := by omega
    rw [hidx]
    simp only [Nat.choose_zero_right]
  rw [h0, add_sub_right_comm]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx1 : k + 1 + m - (j + 1) = k + m - j := by omega
  have hidx2 : k + (m + 1) - (j + 1) = k + m - j := by omega
  rw [hidx1, hidx2, Nat.choose_succ_succ k j, Nat.choose_succ_succ m j, Nat.cast_add,
    Nat.cast_add, pow_succ (-1 : K), ← sub_smul]
  congr 1
  ring

/-- Master polynomial identity (Eq. (2.8)): for all $k, m \in \mathbb{N}$,
$$\sum_{j=0}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
\widetilde{E}_{k+m-j,q}(X) = [2]_q X^k (X - 1)^m.$$ -/
theorem sum_max_choose_mul_qEulerPoly {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k m : ℕ) :
    ∑ j ∈ Finset.range (max k m + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
        qEulerPoly q (k + m - j) =
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k * (Polynomial.X - 1) ^ m := by
  change eq6Sum q k m = _
  induction m generalizing k with
  | zero =>
    have hmax : max k 0 = k := max_eq_left (Nat.zero_le k)
    rw [pow_zero, mul_one, eq6Sum, hmax, add_zero]
    exact sum_choose_mul_qEulerPoly_zero_right hq0 hq1 k
  | succ m ih =>
    rw [eq6Sum_succ_right, ih (k + 1), ih k]
    rw [pow_succ (Polynomial.X : K[X]), pow_succ (Polynomial.X - 1 : K[X])]
    ring

/-- Pointwise evaluation of Eq. (2.8) at any $x \in K$. -/
theorem sum_max_choose_mul_qEulerPoly_eval {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    (x : K) (k m : ℕ) :
    ∑ j ∈ Finset.range (max k m + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
        (qEulerPoly q (k + m - j)).eval x =
      QAnalogue.qInt q 2 * x ^ k * (x - 1) ^ m := by
  have h := congr_arg (Polynomial.eval x) (sum_max_choose_mul_qEulerPoly hq0 hq1 k m)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at h
  exact h

end MasterIdentity

/-! ### 4. Formal derivatives, $[0, 1]$-integrals, Beta identity, and Theorem 1 -/

section DerivativesAndTheorem1

variable {K : Type*} [Field K]

/-- Formal derivative of $\widetilde{E}_{n+1,q}(X)$ (Eq. (2.9)):
$\frac{d}{dX} \widetilde{E}_{n+1,q}(X) = (n + 1) \widetilde{E}_{n,q}(X)$. -/
theorem derivative_qEulerPoly_succ (q : K) (n : ℕ) :
    Polynomial.derivative (qEulerPoly q (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : K) * qEulerPoly q n :=
  Polynomial.derivative_frobeniusEuler_succ (-q⁻¹) n

/-- Formal derivative of $\widetilde{E}_{n,q}(X)$ (Eq. (2.9)):
$\frac{d}{dX} \widetilde{E}_{n,q}(X) = n \widetilde{E}_{n-1,q}(X)$. -/
theorem derivative_qEulerPoly (q : K) (n : ℕ) :
    Polynomial.derivative (qEulerPoly q n) =
      Polynomial.C (n : K) * qEulerPoly q (n - 1) :=
  Polynomial.derivative_frobeniusEuler (-q⁻¹) n

/-- Unnumbered derivative identity at lines 418–425 obtained by differentiating
Eq. (2.8): for $k, m \ge 1$,
$$\sum_{j=0}^{\max\{k,m\}} (k + m - j) \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
\widetilde{E}_{k+m-j-1,q}(X) = [2]_q X^{k-1} (X - 1)^{m-1} ((k + m) X - k).$$ -/
theorem sum_max_choose_mul_derivative_qEulerPoly {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (max k m + 1),
      (((k + m - j : ℕ) : K) * (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K))) •
        qEulerPoly q (k + m - j - 1) =
      Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ (k - 1) * (Polynomial.X - 1) ^ (m - 1) *
        (Polynomial.C ((k + m : ℕ) : K) * Polynomial.X - Polynomial.C (k : K)) := by
  have h := congr_arg Polynomial.derivative (sum_max_choose_mul_qEulerPoly hq0 hq1 k m)
  rw [map_sum] at h
  have hlhs :
      (∑ j ∈ Finset.range (max k m + 1),
          Polynomial.derivative
            ((q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
              qEulerPoly q (k + m - j))) =
        ∑ j ∈ Finset.range (max k m + 1),
          (((k + m - j : ℕ) : K) * (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K))) •
            qEulerPoly q (k + m - j - 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.derivative_smul, derivative_qEulerPoly, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_comm (q * _ + _)]
  rw [hlhs] at h
  rw [h]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, sub_zero, mul_one, Nat.cast_add, Nat.cast_succ,
    Nat.succ_eq_add_one, map_add, map_one]
  ring

section CharacteristicZero

variable [CharZero K]

/-- Definite integral of $\widetilde{E}_{n,q}(X)$ over $[0, 1]$ (Eq. (2.10)) via
the polynomial antiderivative on any field of characteristic zero:
$$\int_0^1 \widetilde{E}_{n,q}(X) \, dX = -\frac{[2]_{q^{-1}}}{n + 1} \widetilde{E}_{n+1,q}.$$ -/
theorem antideriv_qEulerPoly_eval_sub {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    (Polynomial.antideriv (qEulerPoly q n)).eval 1 -
        (Polynomial.antideriv (qEulerPoly q n)).eval 0 =
      -QAnalogue.qInt q⁻¹ 2 * qEulerNumber q (n + 1) / ((n + 1 : ℕ) : K) := by
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hderiv := derivative_qEulerPoly_succ q n
  rw [← Polynomial.smul_eq_C_mul] at hderiv
  have hantideriv := congr_arg Polynomial.antideriv hderiv
  rw [Polynomial.antideriv_derivative, Polynomial.antideriv_smul] at hantideriv
  have heval1 := congr_arg (Polynomial.eval 1) hantideriv
  have heval0 := congr_arg (Polynomial.eval 0) hantideriv
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul] at heval1
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_smul, smul_eq_mul] at heval0
  have hsub : ((n + 1 : ℕ) : K) * ((Polynomial.antideriv (qEulerPoly q n)).eval 1 -
      (Polynomial.antideriv (qEulerPoly q n)).eval 0) =
      (qEulerPoly q (n + 1)).eval 1 - (qEulerPoly q (n + 1)).eval 0 := by
    linear_combination -heval1 + heval0
  rw [qEulerPoly_eval_one_sub_eval_zero hq0 hq1 n] at hsub
  rw [eq_div_iff hn1, mul_comm]
  exact hsub

/-- Beta-function polynomial integral over $[0, 1]$:
$\int_0^1 X^k (1 - X)^m \, dX = \frac{1}{(k + m + 1) \binom{k + m}{k}}$
(lines 380–390). -/
theorem antideriv_X_pow_mul_one_sub_pow_eval_sub (k m : ℕ) :
    (Polynomial.antideriv ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ m)).eval 1 -
        (Polynomial.antideriv ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ m)).eval 0 =
      (((k + m + 1) * (k + m).choose k : ℕ) : K)⁻¹ := by
  induction m generalizing k with
  | zero =>
    simp [Polynomial.antideriv_X_pow]
  | succ m ih =>
    let P : K[X] := (Polynomial.X : K[X]) ^ (k + 1) * (1 - Polynomial.X) ^ (m + 1)
    have hP0 : P.eval 0 = 0 := by
      simp [P, zero_pow (Nat.succ_ne_zero k)]
    have hP1 : P.eval 1 = 0 := by
      simp [P, zero_pow (Nat.succ_ne_zero m)]
    have hderiv : Polynomial.derivative P =
        ((k + 1 : ℕ) : K) • ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ (m + 1)) -
          ((m + 1 : ℕ) : K) • ((Polynomial.X : K[X]) ^ (k + 1) * (1 - Polynomial.X) ^ m) := by
      simp only [P, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, mul_neg, mul_one,
        Polynomial.C_eq_natCast, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
      ring
    have hantideriv := congr_arg Polynomial.antiderivLinearMap hderiv
    rw [Polynomial.antiderivLinearMap_apply, Polynomial.antideriv_derivative, hP0, map_zero,
      sub_zero, map_sub, Polynomial.antiderivLinearMap_apply, Polynomial.antiderivLinearMap_apply,
      Polynomial.antideriv_smul, Polynomial.antideriv_smul] at hantideriv
    have he1 := congr_arg (Polynomial.eval 1) hantideriv
    have he0 := congr_arg (Polynomial.eval 0) hantideriv
    simp only [hP1, hP0, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul] at he1 he0
    let diff : K :=
      (Polynomial.antideriv ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ (m + 1))).eval 1 -
        (Polynomial.antideriv ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ (m + 1))).eval 0
    have hrel : ((k + 1 : ℕ) : K) * diff =
        ((m + 1 : ℕ) : K) *
          ((Polynomial.antideriv
              ((Polynomial.X : K[X]) ^ (k + 1) * (1 - Polynomial.X) ^ m)).eval 1 -
            (Polynomial.antideriv
              ((Polynomial.X : K[X]) ^ (k + 1) * (1 - Polynomial.X) ^ m)).eval 0) := by
      dsimp [diff]
      linear_combination he1.symm - he0.symm
    rw [ih (k + 1)] at hrel
    have hden1 : (((k + 1 + m + 1) * (k + 1 + m).choose (k + 1) : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega)
        (Nat.choose_pos (by omega)).ne')
    have hcomb : ((k + 1 : ℕ) : K) * (((k + 1 + m + 1) * (k + 1 + m).choose (k + 1) : ℕ) : K) =
        ((m + 1 : ℕ) : K) * (((k + (m + 1) + 1) * (k + (m + 1)).choose k : ℕ) : K) := by
      have hnat : (k + 1) * ((k + 1 + m + 1) * (k + 1 + m).choose (k + 1)) =
          (m + 1) * ((k + (m + 1) + 1) * (k + (m + 1)).choose k) := by
        have h1 := Nat.choose_succ_right_eq (k + m + 1) k
        have h2 : k + m + 1 - k = m + 1 := by omega
        rw [h2] at h1
        calc (k + 1) * ((k + 1 + m + 1) * (k + 1 + m).choose (k + 1))
            = (k + 1 + m + 1) * ((k + m + 1).choose (k + 1) * (k + 1)) := by
              rw [show k + 1 + m = k + m + 1 by omega]; ring
          _ = (k + 1 + m + 1) * ((k + m + 1).choose k * (m + 1)) := by rw [h1]
          _ = (m + 1) * ((k + (m + 1) + 1) * (k + (m + 1)).choose k) := by
              rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega,
                show k + m + 1 = k + (m + 1) by omega]; ring
      exact_mod_cast hnat
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmul_d1 := congr_arg (· * (((k + 1 + m + 1) * (k + 1 + m).choose (k + 1) : ℕ) : K)) hrel
    rw [mul_assoc ((m + 1 : ℕ) : K), inv_mul_cancel₀ hden1, mul_one] at hmul_d1
    have hmul_d1' : ((m + 1 : ℕ) : K) *
        ((((k + (m + 1) + 1) * (k + (m + 1)).choose k : ℕ) : K) * diff) =
        ((m + 1 : ℕ) : K) * 1 := by
      calc ((m + 1 : ℕ) : K) *
            ((((k + (m + 1) + 1) * (k + (m + 1)).choose k : ℕ) : K) * diff)
          = (((m + 1 : ℕ) : K) * (((k + (m + 1) + 1) * (k + (m + 1)).choose k : ℕ) : K)) *
              diff := by ring
        _ = (((k + 1 : ℕ) : K) * (((k + 1 + m + 1) * (k + 1 + m).choose (k + 1) : ℕ) : K)) *
              diff := by rw [hcomb]
        _ = ((k + 1 : ℕ) : K) * diff *
              (((k + 1 + m + 1) * (k + 1 + m).choose (k + 1) : ℕ) : K) := by ring
        _ = ((m + 1 : ℕ) : K) := hmul_d1
        _ = ((m + 1 : ℕ) : K) * 1 := (mul_one _).symm
    exact eq_inv_of_mul_eq_one_right (mul_left_cancel₀ hm1 hmul_d1')

/-- Integral identity (Eq. (2.11), lines 377–383):
$$-[2]_{q^{-1}} \sum_{j=0}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
\frac{\widetilde{E}_{k+m-j+1,q}}{k + m - j + 1} =
\frac{[2]_q (-1)^m}{(k + m + 1) \binom{k + m}{k}}.$$ -/
theorem eq9_antideriv_identity {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k m : ℕ) :
    -QAnalogue.qInt q⁻¹ 2 *
        ∑ j ∈ Finset.range (max k m + 1),
          (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
            (qEulerNumber q (k + m - j + 1) / ((k + m - j + 1 : ℕ) : K)) =
      QAnalogue.qInt q 2 * (-1 : K) ^ m *
        (((k + m + 1) * (k + m).choose k : ℕ) : K)⁻¹ := by
  have h := sum_max_choose_mul_qEulerPoly hq0 hq1 k m
  have hrhs_poly : (Polynomial.X - 1 : K[X]) ^ m = (-1 : K) ^ m • (1 - Polynomial.X) ^ m := by
    have hneg : (Polynomial.X - 1 : K[X]) = (-1 : K) • (1 - Polynomial.X) := by
      rw [neg_one_smul, neg_sub]
    rw [hneg, smul_pow]
  rw [hrhs_poly] at h
  have hantideriv := congr_arg Polynomial.antiderivLinearMap h
  rw [map_sum, Polynomial.antiderivLinearMap_apply] at hantideriv
  have he1 := congr_arg (Polynomial.eval 1) hantideriv
  have he0 := congr_arg (Polynomial.eval 0) hantideriv
  have hlhs :
      (Polynomial.eval 1
          (∑ j ∈ Finset.range (max k m + 1),
            Polynomial.antiderivLinearMap
              ((q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
                qEulerPoly q (k + m - j)))) -
        (Polynomial.eval 0
          (∑ j ∈ Finset.range (max k m + 1),
            Polynomial.antiderivLinearMap
              ((q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) •
                qEulerPoly q (k + m - j)))) =
      -QAnalogue.qInt q⁻¹ 2 *
        ∑ j ∈ Finset.range (max k m + 1),
          (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
            (qEulerNumber q (k + m - j + 1) / ((k + m - j + 1 : ℕ) : K)) := by
    simp only [Polynomial.antiderivLinearMap_apply, Polynomial.eval_finsetSum,
      Polynomial.antideriv_smul, Polynomial.eval_smul, smul_eq_mul, ← Finset.sum_sub_distrib,
      ← mul_sub, antideriv_qEulerPoly_eval_sub hq0 hq1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs :
      (Polynomial.eval 1
          (Polynomial.antideriv
            (Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k *
              ((-1 : K) ^ m • (1 - Polynomial.X) ^ m)))) -
        (Polynomial.eval 0
          (Polynomial.antideriv
            (Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k *
              ((-1 : K) ^ m • (1 - Polynomial.X) ^ m)))) =
      QAnalogue.qInt q 2 * (-1 : K) ^ m *
        (((k + m + 1) * (k + m).choose k : ℕ) : K)⁻¹ := by
    have hrearr :
        Polynomial.C (QAnalogue.qInt q 2) * Polynomial.X ^ k *
            ((-1 : K) ^ m • (1 - Polynomial.X) ^ m) =
          (QAnalogue.qInt q 2 * (-1 : K) ^ m) •
            ((Polynomial.X : K[X]) ^ k * (1 - Polynomial.X) ^ m) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_mul]
      ring
    rw [hrearr, Polynomial.antideriv_smul, Polynomial.eval_smul, Polynomial.eval_smul,
      smul_eq_mul, smul_eq_mul, ← mul_sub, antideriv_X_pow_mul_one_sub_pow_eval_sub k m]
  rw [← hlhs, ← hrhs]
  exact congr_arg₂ (· - ·) he1 he0

/-- **Theorem 1** (`main.tex:394-408`): for all $k, m \in \mathbb{N}$ and $q \neq 0$ with
$1 + q \neq 0$ in a field $K$ of characteristic zero,
$$\sum_{j=1}^{\max\{k,m\}} \left[ q \binom{k}{j} + (-1)^j \binom{m}{j} \right]
\frac{\widetilde{E}_{k+m-j+1,q}}{k + m - j + 1} =
q \frac{(-1)^{m+1}}{(k + m + 1) \binom{k + m}{k}}
  - [2]_q \frac{\widetilde{E}_{k+m+1,q}}{k + m + 1}.$$
(Note: the source states "For $n \in \mathbb{N}$" as a variable-name slip for $k, m$.) -/
theorem theorem1_sum_choose_div {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (max k m),
      (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
        (qEulerNumber q (k + m - j + 1) / ((k + m - j + 1 : ℕ) : K)) =
      q * ((-1 : K) ^ (m + 1) / (((k + m + 1) * (k + m).choose k : ℕ) : K)) -
        QAnalogue.qInt q 2 * (qEulerNumber q (k + m + 1) / ((k + m + 1 : ℕ) : K)) := by
  have h9 := eq9_antideriv_identity hq0 hq1 k m
  rw [Finset.sum_range_succ' _ (max k m)] at h9
  have hshift :
      (∑ j ∈ Finset.range (max k m),
          (q * (k.choose (j + 1) : K) + (-1 : K) ^ (j + 1) * (m.choose (j + 1) : K)) *
            (qEulerNumber q (k + m - (j + 1) + 1) / ((k + m - (j + 1) + 1 : ℕ) : K))) =
        ∑ j ∈ Finset.Icc 1 (max k m),
          (q * (k.choose j : K) + (-1 : K) ^ j * (m.choose j : K)) *
            (qEulerNumber q (k + m - j + 1) / ((k + m - j + 1 : ℕ) : K)) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hshift] at h9
  have hq2_inv : -QAnalogue.qInt q⁻¹ 2 = -(QAnalogue.qInt q 2 / q) := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right, pow_one]
    field_simp [hq0]
    ring
  have hq2_ne : QAnalogue.qInt q 2 ≠ 0 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    intro h
    apply hq1
    linear_combination h
  have hden : (((k + m + 1) * (k + m).choose k : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.choose_pos (by omega)).ne')
  have hkm1 : ((k + m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simp only [hq2_inv, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, mul_one,
    Nat.cast_add] at h9 hkm1 ⊢
  have hq2_eq : q + 1 = QAnalogue.qInt q 2 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; ring
  rw [← hq2_eq] at h9 hq2_ne ⊢
  have hsign : (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) := by
    rw [pow_succ]; ring
  rw [hsign]
  field_simp [hq0, hq2_ne, hden, hkm1] at h9 ⊢
  linear_combination -h9

/-- Unnumbered corollary to Theorem 1 (`main.tex:410-416`), substituting $m = k + 1$:
$$\sum_{j=1}^{k+1} \left[ q \binom{k}{j} + (-1)^j \binom{k+1}{j} \right]
\frac{\widetilde{E}_{2k+2-j,q}}{2k + 2 - j} =
q \frac{(-1)^k}{(2k + 2) \binom{2k + 1}{k}} - [2]_q \frac{\widetilde{E}_{2k+2,q}}{2k + 2}.$$ -/
theorem theorem1_succ_right {q : K} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k + 1),
      (q * (k.choose j : K) + (-1 : K) ^ j * ((k + 1).choose j : K)) *
        (qEulerNumber q (2 * k + 2 - j) / ((2 * k + 2 - j : ℕ) : K)) =
      q * ((-1 : K) ^ k / (((2 * k + 2) * (2 * k + 1).choose k : ℕ) : K)) -
        QAnalogue.qInt q 2 * (qEulerNumber q (2 * k + 2) / ((2 * k + 2 : ℕ) : K)) := by
  have h := theorem1_sum_choose_div hq0 hq1 k (k + 1)
  have hmax : max k (k + 1) = k + 1 := max_eq_right (Nat.le_succ k)
  have hidx1 : k + (k + 1) + 1 = 2 * k + 2 := by omega
  have hidx2 : k + (k + 1) = 2 * k + 1 := by omega
  have hsign : (-1 : K) ^ (k + 1 + 1) = (-1 : K) ^ k := by
    rw [pow_succ (-1 : K), pow_succ (-1 : K)]
    ring
  rw [hmax, hidx1, hidx2, hsign] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k + 1 := (Finset.mem_Icc.mp hj).2
  have hidx3 : 2 * k + 2 - j = 2 * k + 1 - j + 1 := by omega
  rw [hidx3]

end CharacteristicZero

end DerivativesAndTheorem1

/-! ### 5. Real Lebesgue interval integral bridge (Eq. (2.10)) -/

section RealIntervalIntegral

/-- Real Lebesgue interval integral of $\widetilde{E}_{n,q}(x)$ over $[0, 1]$
(Eq. (2.10)):
$\int_0^1 \widetilde{E}_{n,q}(x) \, dx = -\frac{[2]_{q^{-1}}}{n + 1} \widetilde{E}_{n+1,q}$. -/
theorem intervalIntegral_qEulerPoly {q : ℝ} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (qEulerPoly q n).eval x =
      -QAnalogue.qInt q⁻¹ 2 * qEulerNumber q (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (qEulerPoly q (n + 1)).eval t / ((n + 1 : ℕ) : ℝ))
        ((qEulerPoly q n).eval x) x := by
    intro x _
    have hd := (qEulerPoly q (n + 1)).hasDerivAt x
    rw [derivative_qEulerPoly_succ, Polynomial.eval_mul, Polynomial.eval_C] at hd
    have hdiv := hd.div_const ((n + 1 : ℕ) : ℝ)
    simpa only [mul_div_cancel_left₀ _ hn1] using hdiv
  have hint : IntervalIntegrable (fun x : ℝ ↦ (qEulerPoly q n).eval x)
      MeasureTheory.volume 0 1 :=
    (qEulerPoly q n).continuous.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div,
    qEulerPoly_eval_one_sub_eval_zero hq0 hq1 n]

end RealIntervalIntegral

end Papers.arxiv_1203_6399

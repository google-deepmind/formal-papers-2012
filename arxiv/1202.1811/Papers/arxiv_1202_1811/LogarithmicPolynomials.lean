module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Logarithmic Polynomials $R_p^k(x)$ (Cohl, arXiv:1202.1811v1, Appendix B & Section 3)

This module formalizes the two-index logarithmic polynomials $R_p^k(x)$ (`logPoly p k`) from
Appendix B and Section 3 of Howard S. Cohl's paper *"Fourier expansions for a logarithmic
fundamental solution of the polyharmonic equation"* (`arXiv:1202.1811v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `logPoly`: recursive definition of $R_p^k(x) \in \mathbb{R}[X]$ for $p \in \mathbb{N}$ and
  $k \in \mathbb{Z}$, with `logPoly_zero`, `logPoly_succ`, `logPoly_recurrence`, and support
  vanishing (`logPoly_eq_zero_of_lt`, `logPoly_eq_zero_of_gt`, `logPoly_eq_zero_of_natAbs_gt`).
* `logPoly_neg`: index evenness $R_p^{-k}(x) = R_p^k(x)$.
* `derivative_logPoly`, `hasDerivAt_logPoly_eval`, `deriv_logPoly_eval`: unconditional proof of
  Cohl's derivative conjecture $\frac{d}{dx} R_p^{\pm k}(x) = p R_{p-1}^{\pm k}(x)$ for
  $1 \le p$.
* Explicit low-degree evaluations (`logPoly_one_zero` through `logPoly_three_three`) for
  $p = 0, 1, 2, 3$.
* `logPolyRowGen`, `logPolyRowGen_recurrence`, `logPolyRowGen_eq`, `hasSum_logPoly_generating`:
  row generating function $S_p(x, y)$ and bivariate generating function $F(x, y, z)$.
* `logPolyDiag` and diagonal recurrences (`logPolyDiag_zero`, `logPolyDiag_one`,
  `logPolyDiag_succ_succ`, `logPolyDiag_zero_zero`, `logPolyDiag_one_one`, `logPolyDiag_self`)
  plus closed forms `logPoly_diag_zero`, `logPoly_diag_one`, `logPoly_diag_two`.
* `sum_logPoly_mul_sub_cos_eq`, `cosh_sub_cos_pow_mul_cos_eq_sum_logPoly`, and
  `cosh_sub_cos_pow_eq_sum_logPoly`: trigonometric power bridge for Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Finset Polynomial

/-! ### 1. Definition and Basic API of Logarithmic Polynomials -/

/-- The logarithmic polynomial $R_p^k(x) \in \mathbb{R}[X]$ for degree index `p : ℕ` and
order index `k : ℤ`, defined recursively by $R_0^0 = 1$, $R_0^k = 0$ ($k \ne 0$), and
$R_{p+1}^k(x) = \frac{1}{2} R_p^{k-1}(x) + x R_p^k(x) + \frac{1}{2} R_p^{k+1}(x)$. -/
def logPoly : ℕ → ℤ → ℝ[X]
  | 0, k => if k = 0 then 1 else 0
  | p + 1, k =>
    C (1 / 2 : ℝ) * logPoly p (k - 1) + X * logPoly p k + C (1 / 2 : ℝ) * logPoly p (k + 1)

/-- Definitional formula for `logPoly` at `p = 0`. -/
@[simp, grind =]
theorem logPoly_zero (k : ℤ) : logPoly 0 k = if k = 0 then 1 else 0 :=
  (rfl)

/-- At `(0, 0)`, the logarithmic polynomial is `1`. -/
theorem logPoly_zero_zero : logPoly 0 0 = 1 := by
  simp

/-- At `p = 0` and `k ≠ 0`, `logPoly 0 k = 0`. -/
theorem logPoly_zero_ne {k : ℤ} (hk : k ≠ 0) : logPoly 0 k = 0 := by
  simp [hk]

/-- Three-term recurrence relation defining `logPoly (p + 1) k`. -/
theorem logPoly_succ (p : ℕ) (k : ℤ) :
    logPoly (p + 1) k =
      C (1 / 2 : ℝ) * logPoly p (k - 1) + X * logPoly p k + C (1 / 2 : ℝ) * logPoly p (k + 1) :=
  (rfl)

/-- Recurrence relation for `logPoly p k` when `1 ≤ p`. -/
theorem logPoly_recurrence {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    logPoly p k =
      C (1 / 2 : ℝ) * logPoly (p - 1) (k - 1) + X * logPoly (p - 1) k +
        C (1 / 2 : ℝ) * logPoly (p - 1) (k + 1) := by
  cases p with
  | zero => cases hp
  | succ m => exact logPoly_succ m k

/-- Pointwise evaluation of the successor recurrence for `logPoly`. -/
theorem logPoly_eval_succ (p : ℕ) (k : ℤ) (x : ℝ) :
    (logPoly (p + 1) k).eval x =
      (1 / 2 : ℝ) * (logPoly p (k - 1)).eval x + x * (logPoly p k).eval x +
        (1 / 2 : ℝ) * (logPoly p (k + 1)).eval x := by
  rw [logPoly_succ]
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Pointwise evaluation of the recurrence for `logPoly p k` when `1 ≤ p`. -/
theorem logPoly_eval_recurrence {p : ℕ} (hp : 1 ≤ p) (k : ℤ) (x : ℝ) :
    (logPoly p k).eval x =
      (1 / 2 : ℝ) * (logPoly (p - 1) (k - 1)).eval x + x * (logPoly (p - 1) k).eval x +
        (1 / 2 : ℝ) * (logPoly (p - 1) (k + 1)).eval x := by
  rw [logPoly_recurrence hp k]
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Vanishing of `logPoly p k` for `k < -p`. -/
theorem logPoly_eq_zero_of_lt {p : ℕ} {k : ℤ} (hk : k < -(p : ℤ)) : logPoly p k = 0 := by
  induction p generalizing k with
  | zero => exact logPoly_zero_ne (by omega)
  | succ p ih =>
    rw [logPoly_succ, ih (by omega), ih (by omega), ih (by omega)]
    simp

/-- Vanishing of `logPoly p k` for `p < k`. -/
theorem logPoly_eq_zero_of_gt {p : ℕ} {k : ℤ} (hk : (p : ℤ) < k) : logPoly p k = 0 := by
  induction p generalizing k with
  | zero => exact logPoly_zero_ne (by omega)
  | succ p ih =>
    rw [logPoly_succ, ih (by omega), ih (by omega), ih (by omega)]
    simp

/-- Vanishing of `logPoly p k` outside `|k| ≤ p`. -/
theorem logPoly_eq_zero_of_natAbs_gt {p : ℕ} {k : ℤ} (hk : p < k.natAbs) :
    logPoly p k = 0 := by
  rcases lt_or_ge k 0 with h | h
  · exact logPoly_eq_zero_of_lt (by omega)
  · exact logPoly_eq_zero_of_gt (by omega)

/-- Pointwise vanishing of `(logPoly p k).eval x` for `k < -p`. -/
theorem logPoly_eval_eq_zero_of_lt {p : ℕ} {k : ℤ} (hk : k < -(p : ℤ)) (x : ℝ) :
    (logPoly p k).eval x = 0 := by
  rw [logPoly_eq_zero_of_lt hk, eval_zero]

/-- Pointwise vanishing of `(logPoly p k).eval x` for `p < k`. -/
theorem logPoly_eval_eq_zero_of_gt {p : ℕ} {k : ℤ} (hk : (p : ℤ) < k) (x : ℝ) :
    (logPoly p k).eval x = 0 := by
  rw [logPoly_eq_zero_of_gt hk, eval_zero]

/-- Pointwise vanishing of `(logPoly p k).eval x` outside `|k| ≤ p`. -/
theorem logPoly_eval_eq_zero_of_natAbs_gt {p : ℕ} {k : ℤ} (hk : p < k.natAbs) (x : ℝ) :
    (logPoly p k).eval x = 0 := by
  rw [logPoly_eq_zero_of_natAbs_gt hk, eval_zero]

/-! ### 2. Index Evenness and Derivative Identity -/

/-- Evenness of the logarithmic polynomials in the order index: $R_p^{-k}(x) = R_p^k(x)$. -/
theorem logPoly_neg (p : ℕ) (k : ℤ) : logPoly p (-k) = logPoly p k := by
  induction p generalizing k with
  | zero => simp [neg_eq_zero]
  | succ p ih =>
    rw [logPoly_succ, logPoly_succ]
    have h1 : -k - 1 = -(k + 1) := by ring
    have h2 : -k + 1 = -(k - 1) := by ring
    rw [h1, h2, ih (k + 1), ih k, ih (k - 1)]
    ring

/-- Pointwise evenness of `(logPoly p k).eval x` in `k`. -/
theorem logPoly_eval_neg (p : ℕ) (k : ℤ) (x : ℝ) :
    (logPoly p (-k)).eval x = (logPoly p k).eval x := by
  rw [logPoly_neg]

private lemma derivative_logPoly_zero (k : ℤ) :
    Polynomial.derivative (logPoly 0 k) = 0 := by
  rw [logPoly_zero]
  split_ifs <;> simp

/-- Successor form of Cohl's derivative identity:
$\frac{d}{dx} R_{p+1}^k(x) = (p + 1) R_p^k(x)$. -/
theorem derivative_logPoly_succ (p : ℕ) (k : ℤ) :
    Polynomial.derivative (logPoly (p + 1) k) = C ((p + 1 : ℕ) : ℝ) * logPoly p k := by
  induction p generalizing k with
  | zero =>
    rw [logPoly_succ]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, one_mul, derivative_logPoly_zero, mul_zero, add_zero]
    simp
  | succ p ih =>
    rw [logPoly_succ (p + 1) k]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, one_mul, ih]
    have hsucc := logPoly_succ p k
    have hcast : C (((p + 1 + 1 : ℕ) : ℝ)) = C ((p + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      rw [map_add, map_one]
    rw [hcast]
    calc C (1 / 2 : ℝ) * (C ((p + 1 : ℕ) : ℝ) * logPoly p (k - 1)) +
          (logPoly (p + 1) k + X * (C ((p + 1 : ℕ) : ℝ) * logPoly p k)) +
          C (1 / 2 : ℝ) * (C ((p + 1 : ℕ) : ℝ) * logPoly p (k + 1))
        = logPoly (p + 1) k + C ((p + 1 : ℕ) : ℝ) *
            (C (1 / 2 : ℝ) * logPoly p (k - 1) + X * logPoly p k +
              C (1 / 2 : ℝ) * logPoly p (k + 1)) := by ring
      _ = (C ((p + 1 : ℕ) : ℝ) + 1) * logPoly (p + 1) k := by rw [← hsucc]; ring

/-- Unconditional proof of Cohl's derivative conjecture: for $1 \le p$,
$\frac{d}{dx} R_p^k(x) = p R_{p-1}^k(x)$. -/
theorem derivative_logPoly {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    Polynomial.derivative (logPoly p k) = C (p : ℝ) * logPoly (p - 1) k := by
  cases p with
  | zero => cases hp
  | succ m => simpa using derivative_logPoly_succ m k

/-- `HasDerivAt` version of Cohl's derivative formula for `(logPoly p k).eval`. -/
theorem hasDerivAt_logPoly_eval {p : ℕ} (hp : 1 ≤ p) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ (logPoly p k).eval t) ((p : ℝ) * (logPoly (p - 1) k).eval x) x := by
  have h := (logPoly p k).hasDerivAt x
  rwa [derivative_logPoly hp k, eval_mul, eval_C] at h

/-- `deriv` version of Cohl's derivative formula for `(logPoly p k).eval`. -/
theorem deriv_logPoly_eval {p : ℕ} (hp : 1 ≤ p) (k : ℤ) (x : ℝ) :
    deriv (fun t ↦ (logPoly p k).eval t) x = (p : ℝ) * (logPoly (p - 1) k).eval x :=
  (hasDerivAt_logPoly_eval hp k x).deriv

/-! ### 3. Explicit Evaluations for $p = 0, 1, 2, 3$ -/

/-- $R_1^0(x) = x$. -/
theorem logPoly_one_zero : logPoly 1 0 = X := by
  rw [logPoly_succ]; simp [logPoly_zero]

/-- $R_1^1(x) = \frac{1}{2}$. -/
theorem logPoly_one_one : logPoly 1 1 = C (1 / 2 : ℝ) := by
  rw [logPoly_succ]; simp [logPoly_zero]

/-- $R_1^{-1}(x) = \frac{1}{2}$. -/
theorem logPoly_one_neg_one : logPoly 1 (-1) = C (1 / 2 : ℝ) := by
  rw [logPoly_neg, logPoly_one_one]

/-- $R_2^0(x) = \frac{1}{2} + x^2$. -/
theorem logPoly_two_zero : logPoly 2 0 = C (1 / 2 : ℝ) + X ^ 2 := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_one_neg_one, logPoly_one_zero, logPoly_one_one, ← C_mul, ← add_comm (X * X),
    add_assoc, ← C_add]
  norm_num; ring

/-- $R_2^1(x) = x$. -/
theorem logPoly_two_one : logPoly 2 1 = X := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_one_zero, logPoly_one_one, logPoly_eq_zero_of_gt (p := 1) (k := 2) (by omega),
    mul_zero, add_zero, mul_comm X, ← add_mul, ← C_add]
  norm_num

/-- $R_2^{-1}(x) = x$. -/
theorem logPoly_two_neg_one : logPoly 2 (-1) = X := by
  rw [logPoly_neg, logPoly_two_one]

/-- $R_2^2(x) = \frac{1}{4}$. -/
theorem logPoly_two_two : logPoly 2 2 = C (1 / 4 : ℝ) := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_one_one, logPoly_eq_zero_of_gt (p := 1) (k := 2) (by omega),
    logPoly_eq_zero_of_gt (p := 1) (k := 3) (by omega), mul_zero, mul_zero, add_zero, add_zero,
    ← C_mul]
  norm_num

/-- $R_2^{-2}(x) = \frac{1}{4}$. -/
theorem logPoly_two_neg_two : logPoly 2 (-2) = C (1 / 4 : ℝ) := by
  rw [logPoly_neg, logPoly_two_two]

/-- $R_3^0(x) = \frac{3}{2} x + x^3$. -/
theorem logPoly_three_zero : logPoly 3 0 = C (3 / 2 : ℝ) * X + X ^ 3 := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_two_neg_one, logPoly_two_zero, logPoly_two_one]
  calc C (1 / 2 : ℝ) * X + X * (C (1 / 2 : ℝ) + X ^ 2) + C (1 / 2 : ℝ) * X
      = (C (1 / 2 : ℝ) + C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) * X + X ^ 3 := by ring
    _ = C (3 / 2 : ℝ) * X + X ^ 3 := by rw [← C_add, ← C_add]; norm_num

/-- $R_3^1(x) = \frac{3}{8} + \frac{3}{2} x^2$. -/
theorem logPoly_three_one : logPoly 3 1 = C (3 / 8 : ℝ) + C (3 / 2 : ℝ) * X ^ 2 := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_two_zero, logPoly_two_one, logPoly_two_two]
  calc C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) + X ^ 2) + X * X + C (1 / 2 : ℝ) * C (1 / 4 : ℝ)
      = (C (1 / 2 : ℝ) * C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * C (1 / 4 : ℝ)) +
          (C (1 / 2 : ℝ) + 1) * X ^ 2 := by ring
    _ = C (3 / 8 : ℝ) + C (3 / 2 : ℝ) * X ^ 2 := by
        rw [← C_mul, ← C_mul, ← C_add, ← C_1, ← C_add]; norm_num

/-- $R_3^{-1}(x) = \frac{3}{8} + \frac{3}{2} x^2$. -/
theorem logPoly_three_neg_one : logPoly 3 (-1) = C (3 / 8 : ℝ) + C (3 / 2 : ℝ) * X ^ 2 := by
  rw [logPoly_neg, logPoly_three_one]

/-- $R_3^2(x) = \frac{3}{4} x$. -/
theorem logPoly_three_two : logPoly 3 2 = C (3 / 4 : ℝ) * X := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_two_one, logPoly_two_two, logPoly_eq_zero_of_gt (p := 2) (k := 3) (by omega),
    mul_zero, add_zero, mul_comm X, ← add_mul, ← C_add]
  norm_num

/-- $R_3^{-2}(x) = \frac{3}{4} x$. -/
theorem logPoly_three_neg_two : logPoly 3 (-2) = C (3 / 4 : ℝ) * X := by
  rw [logPoly_neg, logPoly_three_two]

/-- $R_3^3(x) = \frac{1}{8}$. -/
theorem logPoly_three_three : logPoly 3 3 = C (1 / 8 : ℝ) := by
  rw [logPoly_succ]; norm_num
  rw [logPoly_two_two, logPoly_eq_zero_of_gt (p := 2) (k := 3) (by omega),
    logPoly_eq_zero_of_gt (p := 2) (k := 4) (by omega), mul_zero, mul_zero, add_zero, add_zero,
    ← C_mul]
  norm_num

/-- $R_3^{-3}(x) = \frac{1}{8}$. -/
theorem logPoly_three_neg_three : logPoly 3 (-3) = C (1 / 8 : ℝ) := by
  rw [logPoly_neg, logPoly_three_three]

/-! ### 4. Generating Functions $S_p(x, y)$ and $F(x, y, z)$ -/

/-- Row generating polynomial $S_p(x, y) = \sum_{k=-p}^p R_p^k(x) y^k$ (equals
$\sum_{k=-\infty}^{\infty} R_p^k(x) y^k$ by finite support). -/
def logPolyRowGen (p : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (logPoly p k).eval x * y ^ k

/-- Definitional unfolding of `logPolyRowGen`. -/
theorem logPolyRowGen_def (p : ℕ) (x y : ℝ) :
    logPolyRowGen p x y = ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (logPoly p k).eval x * y ^ k :=
  (rfl)

/-- At `p = 0`, `logPolyRowGen 0 x y = 1`. -/
@[simp, grind =]
theorem logPolyRowGen_zero (x y : ℝ) : logPolyRowGen 0 x y = 1 := by
  simp [logPolyRowGen_def]

/-- Infinite-sum characterization of the row generating function $S_p(x, y)$ over `ℤ`. -/
theorem hasSum_logPolyRowGen (p : ℕ) (x y : ℝ) :
    HasSum (fun k : ℤ ↦ (logPoly p k).eval x * y ^ k) (logPolyRowGen p x y) := by
  rw [logPolyRowGen_def]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk | hk
  · rw [logPoly_eval_eq_zero_of_lt hk, zero_mul]
  · rw [logPoly_eval_eq_zero_of_gt hk, zero_mul]

/-- The `tsum` over `k : ℤ` of $R_p^k(x) y^k$ equals `logPolyRowGen p x y`. -/
theorem tsum_logPolyRowGen (p : ℕ) (x y : ℝ) :
    (∑' k : ℤ, (logPoly p k).eval x * y ^ k) = logPolyRowGen p x y :=
  (hasSum_logPolyRowGen p x y).tsum_eq

private lemma sum_Icc_logPoly_eval_eq {p : ℕ} {x : ℝ} {a b : ℤ}
    (ha : a ≤ -(p : ℤ)) (hb : (p : ℤ) ≤ b) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, (logPoly p k).eval x * g k =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (logPoly p k).eval x * g k := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc ha hb) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk | hk
  · rw [logPoly_eval_eq_zero_of_lt hk, zero_mul]
  · rw [logPoly_eval_eq_zero_of_gt hk, zero_mul]

/-- Successor step for the row generating function:
$S_{p+1}(x, y) = \left(x + \frac{y + y^{-1}}{2}\right) S_p(x, y)$ for $y \ne 0$. -/
theorem logPolyRowGen_succ (p : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    logPolyRowGen (p + 1) x y = (x + (y + y⁻¹) / 2) * logPolyRowGen p x y := by
  rw [logPolyRowGen_def]
  push_cast
  have hsplit :
      ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly (p + 1) k).eval x * y ^ k =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1),
          (logPoly p (k - 1)).eval x * y ^ k +
        x * ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p k).eval x * y ^ k +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1),
          (logPoly p (k + 1)).eval x * y ^ k := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [logPoly_eval_succ]
    ring
  have hleft :
      ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p (k - 1)).eval x * y ^ k =
        y * logPolyRowGen p x y := by
    have hbij :
        ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p (k - 1)).eval x * y ^ k =
          ∑ j ∈ Finset.Icc (-(p : ℤ) - 2) p, (logPoly p j).eval x * (y * y ^ j) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by ring⟩) fun k _ ↦ ?_
      have hk : k = (k - 1) + 1 := by ring
      conv_lhs => rhs; rw [hk, zpow_add_one₀ hy (k - 1)]
      ring
    rw [hbij]
    simp_rw [← mul_assoc, mul_comm _ y, mul_assoc]
    rw [← mul_sum, sum_Icc_logPoly_eval_eq (by omega) le_rfl, ← logPolyRowGen_def]
  have hmid :
      ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p k).eval x * y ^ k =
        logPolyRowGen p x y := by
    rw [sum_Icc_logPoly_eval_eq (by omega) (by omega), ← logPolyRowGen_def]
  have hright :
      ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p (k + 1)).eval x * y ^ k =
        y⁻¹ * logPolyRowGen p x y := by
    have hbij :
        ∑ k ∈ Finset.Icc (-(p : ℤ) - 1) ((p : ℤ) + 1), (logPoly p (k + 1)).eval x * y ^ k =
          ∑ j ∈ Finset.Icc (-(p : ℤ)) (p + 2), (logPoly p j).eval x * (y⁻¹ * y ^ j) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by ring⟩) fun k _ ↦ ?_
      have hk : k = (k + 1) - 1 := by ring
      conv_lhs => rhs; rw [hk, zpow_sub_one₀ hy (k + 1)]
      ring
    rw [hbij]
    simp_rw [← mul_assoc, mul_comm _ y⁻¹, mul_assoc]
    rw [← mul_sum, sum_Icc_logPoly_eval_eq le_rfl (by omega), ← logPolyRowGen_def]
  have heq : -(p : ℤ) - 1 = -((p : ℤ) + 1) := by ring
  rw [← heq, hsplit, hleft, hmid, hright]
  ring

/-- Recurrence relation for the row generating function when `1 ≤ p` and `y ≠ 0`. -/
theorem logPolyRowGen_recurrence {p : ℕ} (hp : 1 ≤ p) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    logPolyRowGen p x y = (x + (y + y⁻¹) / 2) * logPolyRowGen (p - 1) x y := by
  cases p with
  | zero => cases hp
  | succ m => exact logPolyRowGen_succ m x hy

/-- Closed-form expression for the row generating function:
$S_p(x, y) = \left(x + \frac{y + y^{-1}}{2}\right)^p$ for $y \ne 0$. -/
theorem logPolyRowGen_eq (p : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    logPolyRowGen p x y = (x + (y + y⁻¹) / 2) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [logPolyRowGen_succ p x hy, ih, pow_succ']

/-- Generating function $F(x, y, z) = \sum_{p=0}^\infty S_p(x, y) z^p =
\frac{1}{1 - z(x + \frac{1}{2}(y + y^{-1}))}$ for $|z(x + \frac{1}{2}(y + y^{-1}))| < 1$. -/
theorem hasSum_logPoly_generating (x : ℝ) {y : ℝ} (hy : y ≠ 0) {z : ℝ}
    (hz : |z * (x + (y + y⁻¹) / 2)| < 1) :
    HasSum (fun p : ℕ ↦ logPolyRowGen p x y * z ^ p) (1 / (1 - z * (x + (y + y⁻¹) / 2))) := by
  have hterm : ∀ p : ℕ, logPolyRowGen p x y * z ^ p = (z * (x + (y + y⁻¹) / 2)) ^ p := by
    intro p
    rw [logPolyRowGen_eq p x hy, mul_pow, mul_comm _ (z ^ p)]
  simp_rw [hterm, one_div]
  exact hasSum_geometric_of_abs_lt_one hz

/-- Double `tsum` form of the bivariate generating function $F(x, y, z)$. -/
theorem tsum_logPoly_generating (x : ℝ) {y : ℝ} (hy : y ≠ 0) {z : ℝ}
    (hz : |z * (x + (y + y⁻¹) / 2)| < 1) :
    (∑' p : ℕ, (∑' k : ℤ, (logPoly p k).eval x * y ^ k) * z ^ p) =
      1 / (1 - z * (x + (y + y⁻¹) / 2)) := by
  simp_rw [tsum_logPolyRowGen]
  exact (hasSum_logPoly_generating x hy hz).tsum_eq

/-! ### 5. Diagonal Algorithm and Closed Forms -/

/-- Diagonal sequence $a_n(p)(x) := R_p^{p - n}(x)$, so that $R_p^k(x) = a_{p - |k|}(p)(x)$
along fixed diagonals $n = p - |k|$ for $|k| \le p$. -/
def logPolyDiag (n p : ℕ) (x : ℝ) : ℝ :=
  (logPoly p ((p : ℤ) - n)).eval x

/-- Definitional unfolding of `logPolyDiag`. -/
theorem logPolyDiag_def (n p : ℕ) (x : ℝ) :
    logPolyDiag n p x = (logPoly p ((p : ℤ) - n)).eval x :=
  (rfl)

/-- Compatibility of `logPolyDiag` with $R_p^k(x) = a_{p - |k|}(p)(x)$ for $|k| \le p$. -/
theorem logPolyDiag_eq_eval_abs {p : ℕ} {k : ℤ} (hk : k.natAbs ≤ p) (x : ℝ) :
    logPolyDiag (p - k.natAbs) p x = (logPoly p k).eval x := by
  rw [logPolyDiag_def]
  have hdiff : (p : ℤ) - ((p - k.natAbs : ℕ) : ℤ) = (k.natAbs : ℤ) := by omega
  rw [hdiff]
  rcases Int.natAbs_eq k with hk_eq | hk_eq
  · rw [← hk_eq]
  · have hneg : (k.natAbs : ℤ) = -k := by omega
    rw [hneg, logPoly_eval_neg]

/-- Zero-th diagonal recurrence: $a_0(p) = \frac{1}{2} a_0(p - 1)$ for $1 \le p$. -/
theorem logPolyDiag_zero (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    logPolyDiag 0 p x = (1 / 2 : ℝ) * logPolyDiag 0 (p - 1) x := by
  rw [logPolyDiag_def, logPolyDiag_def, logPoly_eval_recurrence hp]
  have h0 : ((p : ℤ) - (0 : ℕ)) - 1 = ((p - 1 : ℕ) : ℤ) - (0 : ℕ) := by omega
  have h1 : ((p : ℤ) - (0 : ℕ)) > ((p - 1 : ℕ) : ℤ) := by omega
  have h2 : ((p : ℤ) - (0 : ℕ)) + 1 > ((p - 1 : ℕ) : ℤ) := by omega
  rw [logPoly_eval_eq_zero_of_gt h2, logPoly_eval_eq_zero_of_gt h1, h0]
  ring

/-- First diagonal recurrence: $a_1(p) = \frac{1}{2} a_1(p - 1) + x a_0(p - 1)$ for $2 \le p$. -/
theorem logPolyDiag_one {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    logPolyDiag 1 p x =
      (1 / 2 : ℝ) * logPolyDiag 1 (p - 1) x + x * logPolyDiag 0 (p - 1) x := by
  rw [logPolyDiag_def, logPolyDiag_def, logPolyDiag_def, logPoly_eval_recurrence (by omega)]
  have h0 : ((p : ℤ) - (1 : ℕ)) - 1 = ((p - 1 : ℕ) : ℤ) - (1 : ℕ) := by omega
  have h1 : ((p : ℤ) - (1 : ℕ)) = ((p - 1 : ℕ) : ℤ) - (0 : ℕ) := by omega
  have h2 : ((p : ℤ) - (1 : ℕ)) + 1 > ((p - 1 : ℕ) : ℤ) := by omega
  rw [logPoly_eval_eq_zero_of_gt h2, h0, h1]
  ring

/-- General diagonal recurrence:
$a_n(p) = \frac{1}{2} a_n(p - 1) + x a_{n - 1}(p - 1) + \frac{1}{2} a_{n - 2}(p - 1)$
for $2 \le n < p$. -/
theorem logPolyDiag_succ_succ {n p : ℕ} (hn : 2 ≤ n) (hp : n < p) (x : ℝ) :
    logPolyDiag n p x =
      (1 / 2 : ℝ) * logPolyDiag n (p - 1) x + x * logPolyDiag (n - 1) (p - 1) x +
        (1 / 2 : ℝ) * logPolyDiag (n - 2) (p - 1) x := by
  rw [logPolyDiag_def, logPolyDiag_def, logPolyDiag_def, logPolyDiag_def,
    logPoly_eval_recurrence (by omega)]
  have h0 : ((p : ℤ) - n) - 1 = ((p - 1 : ℕ) : ℤ) - n := by omega
  have h1 : ((p : ℤ) - n) = ((p - 1 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) := by omega
  have h2 : ((p : ℤ) - n) + 1 = ((p - 1 : ℕ) : ℤ) - ((n - 2 : ℕ) : ℤ) := by omega
  rw [h0, h2, h1]

/-- Boundary value $a_0(0) = 1$. -/
theorem logPolyDiag_zero_zero (x : ℝ) : logPolyDiag 0 0 x = 1 := by
  simp [logPolyDiag_def]

/-- Boundary value $a_1(1) = x a_0(0)$. -/
theorem logPolyDiag_one_one (x : ℝ) : logPolyDiag 1 1 x = x * logPolyDiag 0 0 x := by
  simp [logPolyDiag_def, logPoly_one_zero]

/-- Boundary recurrence along the main diagonal:
$a_n(n) = x a_{n-1}(n - 1) + a_{n-2}(n - 1)$ for $2 \le n$. -/
theorem logPolyDiag_self {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    logPolyDiag n n x =
      x * logPolyDiag (n - 1) (n - 1) x + logPolyDiag (n - 2) (n - 1) x := by
  rw [logPolyDiag_def, logPolyDiag_def, logPolyDiag_def, logPoly_eval_recurrence (by omega)]
  have h0 : ((n : ℤ) - (n : ℕ)) - 1 = -1 := by omega
  have h1 : ((n : ℤ) - (n : ℕ)) = ((n - 1 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) := by omega
  have h2 : ((n : ℤ) - (n : ℕ)) + 1 = ((n - 1 : ℕ) : ℤ) - ((n - 2 : ℕ) : ℤ) := by omega
  have h3 : ((n - 1 : ℕ) : ℤ) - ((n - 2 : ℕ) : ℤ) = 1 := by omega
  rw [h0, h2, h1, logPoly_eval_neg, ← h3]
  ring

/-- Closed form along the outermost diagonal: $R_p^p(x) = \frac{1}{2^p}$. -/
theorem logPoly_diag_zero (p : ℕ) (x : ℝ) : (logPoly p (p : ℤ)).eval x = (1 / 2 : ℝ) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hdiag := logPolyDiag_zero (p + 1) (Nat.succ_pos p) x
    simp only [logPolyDiag_def, Nat.cast_zero, sub_zero, Nat.add_sub_cancel] at hdiag
    rw [hdiag, ih, pow_succ']

/-- Closed form along the outermost negative diagonal: $R_p^{-p}(x) = \frac{1}{2^p}$. -/
theorem logPoly_diag_zero_neg (p : ℕ) (x : ℝ) :
    (logPoly p (-(p : ℤ))).eval x = (1 / 2 : ℝ) ^ p := by
  rw [logPoly_eval_neg, logPoly_diag_zero]

/-- Closed form along the first subdiagonal:
$R_p^{p-1}(x) = \frac{p}{2^{p-1}} x$ for $1 \le p$. -/
theorem logPoly_diag_one {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (logPoly p ((p : ℤ) - 1)).eval x = (p : ℝ) / 2 ^ (p - 1) * x := by
  cases p with
  | zero => cases hp
  | succ m =>
    induction m with
    | zero =>
      simp [logPoly_one_zero]
    | succ m ih =>
      have hdiag := logPolyDiag_one (p := m + 2) (by omega) x
      simp only [logPolyDiag_def, Nat.cast_one, Nat.cast_zero, sub_zero,
        show m + 2 - 1 = m + 1 from rfl] at hdiag
      rw [hdiag, ih (by omega), logPoly_diag_zero (m + 1) x, one_div_pow]
      have hpow : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hpow]
      ring

/-- Closed form along the negative first subdiagonal:
$R_p^{-(p-1)}(x) = \frac{p}{2^{p-1}} x$ for $1 \le p$. -/
theorem logPoly_diag_one_neg {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    (logPoly p (-((p : ℤ) - 1))).eval x = (p : ℝ) / 2 ^ (p - 1) * x := by
  rw [logPoly_eval_neg, logPoly_diag_one hp]

/-- Closed form along the second subdiagonal:
$R_p^{p-2}(x) = \frac{p}{2^p} + \frac{p(p - 1)}{2^{p-1}} x^2$ for $2 \le p$. -/
theorem logPoly_diag_two {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    (logPoly p ((p : ℤ) - 2)).eval x =
      (p : ℝ) / 2 ^ p + (p : ℝ) * ((p : ℝ) - 1) / 2 ^ (p - 1) * x ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero =>
    simp only [zero_add, Nat.cast_ofNat, sub_self, logPoly_two_zero, eval_add, eval_C, eval_pow,
      eval_X]
    norm_num
  | succ m ih =>
    have hdiag := logPolyDiag_succ_succ (n := 2) (p := m + 3) le_rfl (by omega) x
    simp only [logPolyDiag_def, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, sub_zero,
      show m + 3 - 1 = m + 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      show (2 : ℕ) - 2 = 0 from rfl] at hdiag
    rw [hdiag, ih (by omega), logPoly_diag_one (by omega) x, logPoly_diag_zero (m + 2) x,
      one_div_pow]
    rw [show (m + 2 : ℕ) - 1 = m + 1 from rfl, show m + 1 + 2 - 1 = m + 2 from by omega,
      show m + 1 + 2 = m + 3 from by omega]
    have hpow1 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
    have hpow3 : (2 : ℝ) ^ (m + 3) ≠ 0 := by positivity
    push_cast
    field_simp [hpow1, hpow2, hpow3]
    ring

/-- Closed form along the negative second subdiagonal:
$R_p^{-(p-2)}(x) = \frac{p}{2^p} + \frac{p(p - 1)}{2^{p-1}} x^2$ for $2 \le p$. -/
theorem logPoly_diag_two_neg {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    (logPoly p (-((p : ℤ) - 2))).eval x =
      (p : ℝ) / 2 ^ p + (p : ℝ) * ((p : ℝ) - 1) / 2 ^ (p - 1) * x ^ 2 := by
  rw [logPoly_eval_neg, logPoly_diag_two hp]

/-! ### 6. Trigonometric Power Bridge for Section 3 -/

private lemma neg_one_zpow_eq_pow_natAbs (k : ℤ) : (-1 : ℝ) ^ k = (-1 : ℝ) ^ k.natAbs := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow]
    norm_num

private lemma mul_cos_add_int_eq (x θ ψ : ℝ) (k : ℤ) :
    (x - Real.cos ψ) * Real.cos (θ + (k : ℝ) * ψ) =
      x * Real.cos (θ + (k : ℝ) * ψ) -
        (1 / 2 : ℝ) * Real.cos (θ + ((k - 1 : ℤ) : ℝ) * ψ) -
        (1 / 2 : ℝ) * Real.cos (θ + ((k + 1 : ℤ) : ℝ) * ψ) := by
  have h2 := Real.two_mul_cos_mul_cos (θ + (k : ℝ) * ψ) ψ
  have hsub : θ + (k : ℝ) * ψ - ψ = θ + ((k - 1 : ℤ) : ℝ) * ψ := by push_cast; ring
  have hadd : θ + (k : ℝ) * ψ + ψ = θ + ((k + 1 : ℤ) : ℝ) * ψ := by push_cast; ring
  rw [hsub, hadd] at h2
  linarith

/-- One-step multiplication of a trigonometric `logPoly` sum by `(x - cos ψ)`. -/
theorem sum_logPoly_mul_sub_cos_eq (p : ℕ) (x θ ψ : ℝ) :
    (x - Real.cos ψ) *
        (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (-1 : ℝ) ^ k * (logPoly p k).eval x * Real.cos (θ + (k : ℝ) * ψ)) =
      ∑ k ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ)) (p + 1),
        (-1 : ℝ) ^ k * (logPoly (p + 1) k).eval x * Real.cos (θ + (k : ℝ) * ψ) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hsplit :
      (x - Real.cos ψ) *
          (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
            (-1 : ℝ) ^ k * (logPoly p k).eval x * Real.cos (θ + (k : ℝ) * ψ)) =
        x * (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
            (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + (k : ℝ) * ψ))) -
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
            (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + ((k - 1 : ℤ) : ℝ) * ψ))) -
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
            (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + ((k + 1 : ℤ) : ℝ) * ψ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcos := mul_cos_add_int_eq x θ ψ k
    calc (x - Real.cos ψ) * ((-1 : ℝ) ^ k * (logPoly p k).eval x * Real.cos (θ + (k : ℝ) * ψ))
        = (-1 : ℝ) ^ k * (logPoly p k).eval x *
            ((x - Real.cos ψ) * Real.cos (θ + (k : ℝ) * ψ)) := by ring
      _ = _ := by rw [hcos]; ring
  have hmid :
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + (k : ℝ) * ψ)) =
        ∑ k ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ)) (p + 1),
          (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + (k : ℝ) * ψ)) :=
    (sum_Icc_logPoly_eval_eq (by omega) (by omega) _).symm
  have hleft :
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + ((k - 1 : ℤ) : ℝ) * ψ)) =
        ∑ j ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ)) (p + 1),
          (logPoly p (j + 1)).eval x * (-((-1 : ℝ) ^ j * Real.cos (θ + (j : ℝ) * ψ))) := by
    rw [← sum_Icc_logPoly_eval_eq (a := -(p : ℤ)) (b := p + 2) le_rfl (by omega)]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by ring⟩) fun k _ ↦ ?_
    have hk : k = (k - 1) + 1 := by ring
    conv_lhs => rhs; lhs; rw [hk, zpow_add_one₀ hne (k - 1)]
    ring
  have hright :
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (logPoly p k).eval x * ((-1 : ℝ) ^ k * Real.cos (θ + ((k + 1 : ℤ) : ℝ) * ψ)) =
        ∑ j ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ)) (p + 1),
          (logPoly p (j - 1)).eval x * (-((-1 : ℝ) ^ j * Real.cos (θ + (j : ℝ) * ψ))) := by
    rw [← sum_Icc_logPoly_eval_eq (a := -(p : ℤ) - 2) (b := p) (by omega) le_rfl]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by ring⟩) fun k _ ↦ ?_
    have hk : k = (k + 1) - 1 := by ring
    have hinv : (-1 : ℝ) ^ ((k + 1) - 1) = -((-1 : ℝ) ^ (k + 1)) := by
      rw [zpow_sub_one₀ hne (k + 1)]; norm_num
    rw [hk, hinv]
    ring
  rw [hsplit, hmid, hleft, hright, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [logPoly_eval_succ]
  ring

/-- General cosine power-multiplication identity:
$(x - \cos\psi)^p \cos\theta = \sum_{k=-p}^p (-1)^k R_p^k(x) \cos(\theta + k\psi)$. -/
theorem sub_cos_pow_mul_cos_eq_sum_logPoly (p : ℕ) (x θ ψ : ℝ) :
    (x - Real.cos ψ) ^ p * Real.cos θ =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        (-1 : ℝ) ^ k * (logPoly p k).eval x * Real.cos (θ + (k : ℝ) * ψ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_assoc, ih, sum_logPoly_mul_sub_cos_eq]
    push_cast
    rfl

private lemma neg_sum_logPoly_cos_eq (q : ℕ) (x ψ : ℝ) (n : ℤ) :
    -(∑ k ∈ Finset.Icc (-(q : ℤ)) q,
        (-1 : ℝ) ^ k * (logPoly q k).eval x * Real.cos ((n : ℝ) * ψ + (k : ℝ) * ψ)) =
      ∑ k ∈ Finset.Icc (-(q : ℤ)) q,
        (-1 : ℝ) ^ (k + 1) * (logPoly q k).eval x * Real.cos (((n + k : ℤ) : ℝ) * ψ) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcos : Real.cos ((n : ℝ) * ψ + (k : ℝ) * ψ) = Real.cos (((n + k : ℤ) : ℝ) * ψ) := by
    push_cast; ring_nf
  rw [hcos, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0) k]
  ring

/-- Section 3 step identity in the `(-1)^{k+1}` normalization used in Cohl's Fourier series
for $(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$. -/
theorem sum_logPoly_mul_cosh_sub_cos_eq (p : ℕ) (η ψ : ℝ) (n : ℤ) :
    (Real.cosh η - Real.cos ψ) *
        (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
            Real.cos (((n + k : ℤ) : ℝ) * ψ)) =
      ∑ k ∈ Finset.Icc (-((p + 1 : ℕ) : ℤ)) (p + 1),
        (-1 : ℝ) ^ (k + 1) * (logPoly (p + 1) k).eval (Real.cosh η) *
          Real.cos (((n + k : ℤ) : ℝ) * ψ) := by
  have h := congrArg (- ·) (sum_logPoly_mul_sub_cos_eq p (Real.cosh η) ((n : ℝ) * ψ) ψ)
  have hcast : ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ← mul_neg, neg_sum_logPoly_cos_eq p (Real.cosh η) ψ n,
    neg_sum_logPoly_cos_eq (p + 1) (Real.cosh η) ψ n] at h
  exact h

/-- Iterated Section 3 bridge identity for arbitrary mode `n : ℤ`:
$-(\cosh\eta - \cos\psi)^p \cos(n\psi) =
\sum_{k=-p}^p (-1)^{k+1} R_p^k(\cosh\eta) \cos((n+k)\psi)$. -/
theorem cosh_sub_cos_pow_mul_cos_eq_sum_logPoly (p : ℕ) (η ψ : ℝ) (n : ℤ) :
    (Real.cosh η - Real.cos ψ) ^ p * (-Real.cos ((n : ℝ) * ψ)) =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
          Real.cos (((n + k : ℤ) : ℝ) * ψ) := by
  have h := congrArg (- ·) (sub_cos_pow_mul_cos_eq_sum_logPoly p (Real.cosh η) ((n : ℝ) * ψ) ψ)
  rwa [← mul_neg, neg_sum_logPoly_cos_eq p (Real.cosh η) ψ n] at h

/-- Trigonometric power identity with `zpow` sign `(-1) ^ k`:
$(\cosh\eta - \cos\psi)^p = \sum_{k=-p}^p (-1)^k R_p^k(\cosh\eta) \cos(k\psi)$. -/
theorem cosh_sub_cos_pow_eq_sum_logPoly_zpow (p : ℕ) (η ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        (-1 : ℝ) ^ k * (logPoly p k).eval (Real.cosh η) * Real.cos ((k : ℝ) * ψ) := by
  have h := sub_cos_pow_mul_cos_eq_sum_logPoly p (Real.cosh η) 0 ψ
  simpa using h

/-- Trigonometric power identity with `natAbs` sign `(-1) ^ |k|`:
$(\cosh\eta - \cos\psi)^p = \sum_{k=-p}^p (-1)^{|k|} R_p^k(\cosh\eta) \cos(k\psi)$. -/
theorem cosh_sub_cos_pow_eq_sum_logPoly (p : ℕ) (η ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        (-1 : ℝ) ^ k.natAbs * (logPoly p k).eval (Real.cosh η) * Real.cos ((k : ℝ) * ψ) := by
  rw [cosh_sub_cos_pow_eq_sum_logPoly_zpow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_one_zpow_eq_pow_natAbs]

end Papers.arxiv_1202_1811

end

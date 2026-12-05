module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1202_1811.AlgebraicApproach
public import Papers.arxiv_1202_1811.LimitDerivativeApproach

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Comparison of the Algebraic and Limit-Derivative Approaches (`arXiv:1202.1811v1`)

This module formalizes Section 5 (*"Comparison of the two approaches"*) of Howard S. Cohl's paper
*"Fourier expansions for a logarithmic fundamental solution of the polyharmonic equation"*
(`arXiv:1202.1811v1`), together with the concrete counterexample documenting the typographical
index mismatch in Appendix A, Eq. (A3). All proofs proceed under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1202_1811`.

## Main declarations

* Equating azimuthal Fourier cosine coefficients:
  `frakP_cosh_eq_limitDerivResidualCoeff`, `frakQ_cosh_eq_limitDerivCoeff`.
* Finite summation identities for the logarithmic polynomials $R_p^k(\cosh\eta)$:
  `logPoly_sum_mode_zero`, `logPoly_sum_mode_between`, `logPoly_sum_mode_self`,
  `logPoly_sum_mode_above`.
* Closed-form associated Legendre representation of the ending function $\Re_{n,p}(\cosh\eta)$
  for all $p, n \in \mathbb{N}$ and companion reciprocal power series:
  `endingFn_cosh_eq_assocLegendreFirst_of_ge`, `endingFn_cosh_eq_assocLegendreFirst`,
  `hasSum_endingFn_inv_cosh_sub_cos_pow`.
* Concrete counterexample for the mismatched order index on the right-hand side of Appendix A,
  Eq. (A3) when $m \ne n$:
  `deriv_assocLegendreFirst_index_mismatch_counterexample`,
  `exists_deriv_assocLegendreFirst_index_mismatch`.

## Source correspondence

* Section 5: coefficient identities, four $R_p^k(\cosh\eta)$ summation identities (including
  Eq. (30)), closed-form Legendre identity for $\Re_{n,p}(\cosh\eta)$, and reciprocal cosine
  series for $(\cosh\eta - \cos\psi)^{-q}$.
* Appendix A, Eq. (A3): concrete index-mismatch witness when $m \ne n$ (complementing the amended
  $n = m$ formula `deriv_assocLegendreFirst_degree_of_lt` in `LimitDerivativeApproach.lean`; see
  `README.md` under `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Finset Polynomial
open scoped Nat

/-! ### 1. Equating Azimuthal Fourier Cosine Coefficients -/

/-- Equality of the residual azimuthal Fourier cosine coefficients obtained via the algebraic
approach and the limit-derivative approach for all degrees $p \in \mathbb{N}$, modes
$n \in \mathbb{N}$, and hyperbolic parameters $0 < \eta$:
`frakP n p (Real.cosh η) = limitDerivResidualCoeff p n η`. -/
theorem frakP_cosh_eq_limitDerivResidualCoeff (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    frakP n p (Real.cosh η) = limitDerivResidualCoeff p n η := by
  refine Real.eq_of_hasSum_cos_mul (summable_abs_frakP p hη)
    (summable_abs_limitDerivResidualCoeff p hη) (fun ψ ↦ ?_) n
  have h1 := (hasSum_frakP_cosh_sub_cos_pow_log p hη ψ).congr_fun fun m ↦ mul_comm _ _
  have h2 := hasSum_limitDerivResidual p hη ψ
  exact h1.tsum_eq.trans h2.tsum_eq.symm

/-- Equality of the full azimuthal Fourier cosine coefficients of
$(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$ obtained via the algebraic approach and the
limit-derivative approach for all $p, n \in \mathbb{N}$ and $0 < \eta$:
`frakQ n p (Real.cosh η) = limitDerivCoeff p n η`. -/
theorem frakQ_cosh_eq_limitDerivCoeff (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    frakQ n p (Real.cosh η) = limitDerivCoeff p n η := by
  refine Real.eq_of_hasSum_cos_mul (summable_abs_frakQ p hη)
    (summable_abs_limitDerivCoeff p hη) (fun ψ ↦ ?_) n
  have h1 := (hasSum_frakQ_cosh_sub_cos_pow_log p hη ψ).congr_fun fun m ↦ mul_comm _ _
  have h2 := hasSum_limitDeriv_cosh_sub_cos_pow_log p hη ψ
  exact h1.tsum_eq.trans h2.tsum_eq.symm

/-! ### 2. Summation Identities for Logarithmic Polynomials $R_p^k(\cosh\eta)$ -/

private lemma neg_one_zpow_neg_nat_add_one (k : ℕ) :
    (-1 : ℝ) ^ (-(k : ℤ) + 1) = (-1 : ℝ) ^ (k + 1) := by
  rw [show -(k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) + (k : ℤ) * (-2 : ℤ) by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_natCast, mul_comm (k : ℤ), zpow_mul]
  norm_num

/-- Summation identity for the logarithmic polynomials $R_p^k(\cosh\eta)$ at azimuthal mode
$n = 0$ for $1 \le p$ and $0 < \eta$: expresses
$\sum_{k=1}^p \frac{(-1)^{k+1} e^{-k\eta} R_p^k(\cosh\eta)}{k}$ in terms of digamma values and
Legendre functions $P_k(\coth\eta)$ ($0 \le k \le p$). -/
theorem logPoly_sum_mode_zero {p : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 < η) :
    ∑ k ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (k + 1) * Real.exp (-(k : ℝ) * η) *
          (logPoly p (k : ℤ)).eval (Real.cosh η) / (k : ℝ) =
      (Real.sinh η) ^ p * (Real.digamma (2 * p + 1) - Real.digamma (p + 1)) *
          Real.assocLegendreFirst (p : ℝ) 0 (Real.coth η) +
        (-1 : ℝ) ^ p * (Real.sinh η) ^ p *
          ∑ k ∈ Finset.range p,
            (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
              Real.assocLegendreFirst (k : ℝ) 0 (Real.coth η) := by
  cases p with
  | zero => cases hp
  | succ q =>
    set m : ℕ := q + 1
    have heq := frakP_cosh_eq_limitDerivResidualCoeff m 0 hη
    rw [frakP_zero_left, frakr_cosh 0 m (-(m : ℤ)) (-1) hη] at heq
    have hlhs : ∑ j ∈ Finset.Icc (-(m : ℤ)) (-1),
          (-1 : ℝ) ^ (j + 1) * Real.exp ((j : ℝ) * η) *
            (logPoly m j).eval (Real.cosh η) / (((0 : ℤ) : ℝ) - (j : ℝ)) =
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℝ) ^ (k + 1) * Real.exp (-(k : ℝ) * η) *
            (logPoly m (k : ℤ)).eval (Real.cosh η) / (k : ℝ) :=
      Finset.sum_bij (fun j _ ↦ (-j).toNat)
        (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨-(k : ℤ), by rw [mem_Icc] at hk ⊢; omega, by omega⟩)
        (fun j hj ↦ by
          rw [mem_Icc] at hj
          set k : ℕ := (-j).toNat
          have hjk : j = -(k : ℤ) := by omega
          rw [hjk, neg_one_zpow_neg_nat_add_one, logPoly_eval_neg]
          push_cast; ring)
    rw [hlhs, limitDerivResidualCoeff_of_le (Nat.zero_le m) η, Real.neumannFactor_zero] at heq
    simp only [Nat.sub_zero, pow_zero, mul_one,
      Nat.cast_zero, add_zero, zero_add, sub_zero, range_zero, sum_empty, mul_zero] at heq
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hsum : ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) *
            (1 + (k ! : ℝ) * (m ! : ℝ) / ((k ! : ℝ) * (m ! : ℝ))) /
            (((m : ℝ) - k) * ((m : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) 0 (Real.coth η) =
        2 * ∑ k ∈ Finset.range m,
          (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((m : ℝ) - k) * ((m : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) 0 (Real.coth η) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [div_self (mul_ne_zero hk_ne hm_ne)]
      ring
    rw [hsum] at heq
    have hrhs : (m ! : ℝ) * (Real.sinh η) ^ m *
          (1 / (m ! : ℝ) *
              (2 * Real.digamma (2 * (m : ℝ) + 1) - Real.digamma ((m : ℝ) + 1) -
                Real.digamma ((m : ℝ) + 1)) *
              Real.assocLegendreFirst (m : ℝ) 0 (Real.coth η) +
            (-1 : ℝ) ^ m / (m ! : ℝ) *
              (2 * ∑ k ∈ Finset.range m,
                (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((m : ℝ) - k) * ((m : ℝ) + k + 1)) *
                  Real.assocLegendreFirst (k : ℝ) 0 (Real.coth η))) =
        2 * ((Real.sinh η) ^ m * (Real.digamma (2 * (m : ℝ) + 1) - Real.digamma ((m : ℝ) + 1)) *
            Real.assocLegendreFirst (m : ℝ) 0 (Real.coth η) +
          (-1 : ℝ) ^ m * (Real.sinh η) ^ m *
            ∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((m : ℝ) - k) * ((m : ℝ) + k + 1)) *
                Real.assocLegendreFirst (k : ℝ) 0 (Real.coth η)) := by
      field_simp [hm_ne]
      ring
    linarith

/-- Summation identity for the logarithmic polynomials $R_p^k(\cosh\eta)$ at intermediate
azimuthal modes $1 \le n \le p - 1$ for $2 \le p$ and $0 < \eta$. -/
theorem logPoly_sum_mode_between {p n : ℕ} (hp : 2 ≤ p) (hn1 : 1 ≤ n) (hnp : n ≤ p - 1)
    {η : ℝ} (hη : 0 < η) :
    (∑ k ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1),
        (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ))) +
      Real.exp (2 * (n : ℝ) * η) *
        (∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
          (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * η) *
            (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ))) =
      (p ! : ℝ) * Real.exp ((n : ℝ) * η) * (Real.sinh η) ^ p *
        ((-1 : ℝ) ^ n / ((p + n)! : ℝ) *
          (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
            Real.digamma (p + 1 - n)) *
          Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) +
        (-1 : ℝ) ^ p / ((p + n)! : ℝ) *
          ∑ k ∈ Finset.range (p - n),
            (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
              (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
              (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
              Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) +
        (-1 : ℝ) ^ (p + n) / ((p - n)! : ℝ) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
              Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η)) := by
  have heq := congrArg (fun t ↦ Real.exp ((n : ℝ) * η) / 2 * t)
    (frakP_cosh_eq_limitDerivResidualCoeff p n hη)
  rw [frakP_of_lt hn1 (by omega : n < p), coeffD_cosh n p hη, coeffE_cosh n p hη,
    ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ p) h),
    frakr_cosh (-(n : ℤ)) p _ _ hη, frakr_cosh (n : ℤ) p _ _ hη,
    limitDerivResidualCoeff_of_le (by omega : n ≤ p) η,
    Real.neumannFactor_of_pos (by omega : 0 < n)] at heq
  have hexp_cancel : Real.exp ((n : ℝ) * η) * Real.exp (-(n : ℝ) * η) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hexp_double : Real.exp ((n : ℝ) * η) * Real.exp ((n : ℝ) * η) =
      Real.exp (2 * (n : ℝ) * η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsumD : ∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
        (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / (((-(n : ℤ) : ℤ) : ℝ) - (k : ℝ)) =
      ∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
        (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [zpow_add_one₀ (by norm_num), Int.cast_neg, Int.cast_natCast,
        show -(n : ℝ) - (k : ℝ) = -((n : ℝ) + (k : ℝ)) by ring, div_neg]
      ring
  rw [Int.cast_natCast, hsumD] at heq
  have hlhs : Real.exp ((n : ℝ) * η) / 2 *
        (Real.exp ((n : ℝ) * η) *
            (2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
              (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * η) *
                (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ))) +
          Real.exp (-(n : ℝ) * η) *
            (2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1),
              (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
                (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ)))) =
      (∑ k ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1),
          (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
            (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ))) +
        Real.exp (2 * (n : ℝ) * η) *
          (∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
            (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * η) *
              (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ))) := by
    linear_combination
      (∑ k ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1),
        (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ))) * hexp_cancel +
      (∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
        (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ))) * hexp_double
  rw [hlhs] at heq
  rw [heq, pow_add (-1 : ℝ) p n]
  ring

/-- Summation identity for the logarithmic polynomials $R_p^k(\cosh\eta)$ at boundary azimuthal
mode $n = p$ for $1 \le p$ and $0 < \eta$. -/
theorem logPoly_sum_mode_self {p : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 < η) :
    ∑ k ∈ Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1),
        (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((p : ℝ) - (k : ℝ)) =
      (p ! : ℝ) * Real.exp ((p : ℝ) * η) * (Real.sinh η) ^ p *
        ((-1 : ℝ) ^ p / ((2 * p)! : ℝ) *
          (Real.digamma (2 * p + 1) - Real.digamma 1) *
          Real.assocLegendreFirst (p : ℝ) (p : ℝ) (Real.coth η) +
        ∑ k ∈ Finset.range p,
          (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) (-(p : ℝ)) (Real.coth η)) := by
  have heq := congrArg (fun t ↦ Real.exp ((p : ℝ) * η) / 2 * t)
    (frakP_cosh_eq_limitDerivResidualCoeff p p hη)
  rw [frakP_self hp, ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, ← neg_mul,
    frakr_cosh (p : ℤ) p _ _ hη, Int.cast_natCast,
    limitDerivResidualCoeff_of_le (le_refl p) η,
    Real.neumannFactor_of_pos (by omega : 0 < p)] at heq
  have hexp_cancel : Real.exp ((p : ℝ) * η) * Real.exp (-(p : ℝ) * η) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hdig1 : (p : ℝ) + 1 + (p : ℝ) = 2 * (p : ℝ) + 1 := by ring
  have hdig2 : (p : ℝ) + 1 - (p : ℝ) = 1 := by ring
  rw [show p + p = 2 * p by omega, Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, hdig1, hdig2] at heq
  linear_combination heq -
    (∑ k ∈ Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1),
      (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
        (logPoly p k).eval (Real.cosh η) / ((p : ℝ) - (k : ℝ))) * hexp_cancel +
    (p ! : ℝ) * Real.exp ((p : ℝ) * η) * (Real.sinh η) ^ p *
      (∑ k ∈ Finset.range p,
        (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
          Real.assocLegendreFirst (k : ℝ) (-(p : ℝ)) (Real.coth η)) * hsign

/-- Closed-form summation identity for the logarithmic polynomials $R_p^k(\cosh\eta)$ at tail
azimuthal modes $p + 1 \le n$ for all $p \in \mathbb{N}$ and $0 < \eta$:
$$\sum_{k = -p}^p \frac{(-1)^{k+1} e^{k\eta} R_p^k(\cosh\eta)}{n - k}
  = (-1)^{p+1} p!\, (n - p - 1)!\, e^{n\eta} \sinh^p\eta\, P_p^{-n}(\coth\eta).$$ -/
theorem logPoly_sum_mode_above (p : ℕ) {n : ℕ} (hnp : p + 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
          (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * ((n - p - 1)! : ℝ) * Real.exp ((n : ℝ) * η) *
        (Real.sinh η) ^ p * Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  have heq := congrArg (fun t ↦ Real.exp ((n : ℝ) * η) / 2 * t)
    (frakP_cosh_eq_limitDerivResidualCoeff p n hη)
  rw [frakP_of_gt hnp, ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, ← neg_mul,
    frakr_cosh (n : ℤ) p _ _ hη, Int.cast_natCast,
    limitDerivResidualCoeff_of_lt (by omega : p < n) η] at heq
  have hexp_cancel : Real.exp ((n : ℝ) * η) * Real.exp (-(n : ℝ) * η) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  linear_combination heq -
    (∑ k ∈ Finset.Icc (-(p : ℤ)) p,
      (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
        (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ))) * hexp_cancel

/-! ### 3. Associated Legendre Correspondence for $\Re_{n,p}(\cosh\eta)$ and Reciprocal Series -/

/-- Associated Legendre representation of the ending function $\Re_{n,p}(\cosh\eta)$ in the tail
regime $p + 1 \le n$ for $0 < \eta$. -/
theorem endingFn_cosh_eq_assocLegendreFirst_of_ge (p : ℕ) {n : ℕ} (hnp : p + 1 ≤ n)
    {η : ℝ} (hη : 0 < η) :
    endingFn n p (Real.cosh η) =
      2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * ((p + n)! : ℝ) * Real.exp ((n : ℝ) * η) *
        (Real.sinh η) ^ p * Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  rw [endingFn_eq_factorial_mul_frakr hnp, frakr_cosh (n : ℤ) p _ _ hη, Int.cast_natCast,
    logPoly_sum_mode_above p hnp hη, Nat.add_comm n p]
  have hne : ((n - p - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - p - 1).factorial_ne_zero
  field_simp [hne]

private lemma factorial_add_div_factorial (a k : ℕ) :
    ((a + k)! : ℝ) / (a ! : ℝ) = (ascPochhammer ℝ k).eval ((a + 1 : ℕ) : ℝ) := by
  have ha : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
  rw [div_eq_iff ha]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ← ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma exp_mul_coth_ratio_rpow_neg_half (n : ℕ) {η : ℝ} (hη : 0 < η) :
    Real.exp ((n : ℝ) * η) * ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) = 1 := by
  have hsh : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  have hsub : Real.cosh η - Real.sinh η ≠ 0 := by
    rw [Real.cosh_sub_sinh]; exact (Real.exp_pos (-η)).ne'
  have hrat : (Real.coth η + 1) / (Real.coth η - 1) = Real.exp (2 * η) := by
    rw [Real.coth_def]; field_simp [hsh, hsub]
    rw [Real.cosh_add_sinh, Real.cosh_sub_sinh]
    calc Real.exp η = Real.exp (-η + 2 * η) := by congr 1; ring
      _ = Real.exp (-η) * Real.exp (2 * η) := Real.exp_add _ _
  rw [hrat, ← Real.exp_mul, show 2 * η * (-(n : ℝ) / 2) = -((n : ℝ) * η) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private def endingFnPoly (p : ℕ) (η : ℝ) : ℝ[X] :=
  C 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
    C ((-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) * (logPoly p k).eval (Real.cosh η)) *
      ∏ j ∈ (Finset.Icc (-(p : ℤ)) p).erase k, (X - C (j : ℝ))

private lemma eval_endingFnPoly (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    (endingFnPoly p η).eval (n : ℝ) = endingFn n p (Real.cosh η) := by
  rw [endingFnPoly, eval_mul, eval_C, eval_sum_finset, endingFn_cosh n p hη]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, Polynomial.eval_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simp

private def legendreEndingPoly (p : ℕ) (η : ℝ) : ℝ[X] :=
  C (2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
      ((Real.coth η + 1) / 2) ^ (p : ℝ)) *
    ∑ m ∈ Finset.range (p + 1),
      C ((ascPochhammer ℝ m).eval (-(p : ℝ)) / (m ! : ℝ) *
          ((Real.coth η - 1) / (Real.coth η + 1)) ^ m) *
        (ascPochhammer ℝ m).comp (X - C (p : ℝ)) *
        (ascPochhammer ℝ (p - m)).comp (X + C ((m + 1 : ℕ) : ℝ))

private lemma eval_legendreEndingPoly (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    (legendreEndingPoly p η).eval (n : ℝ) =
      2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * ((p + n)! : ℝ) * Real.exp ((n : ℝ) * η) *
        (Real.sinh η) ^ p * Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  have hcoth : 1 < Real.coth η := Real.one_lt_coth_of_pos hη
  have hsum_fin : HasSum (fun m : ℕ ↦
      ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) *
        ((Real.coth η + 1) / 2) ^ (p : ℝ) *
        (((ascPochhammer ℝ m).eval (-(p : ℝ)) *
            (ascPochhammer ℝ m).eval (-(p : ℝ) - -(n : ℝ))) /
          ((m ! : ℝ) * Real.Gamma (1 - -(n : ℝ) + (m : ℝ))) *
          ((Real.coth η - 1) / (Real.coth η + 1)) ^ m))
      (∑ m ∈ Finset.range (p + 1),
        ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) *
          ((Real.coth η + 1) / 2) ^ (p : ℝ) *
          (((ascPochhammer ℝ m).eval (-(p : ℝ)) *
              (ascPochhammer ℝ m).eval (-(p : ℝ) - -(n : ℝ))) /
            ((m ! : ℝ) * Real.Gamma (1 - -(n : ℝ) + (m : ℝ))) *
            ((Real.coth η - 1) / (Real.coth η + 1)) ^ m)) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [mem_range, not_lt] at hm
    rw [ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_succ_le hm)]
    simp
  have hP := (Real.hasSum_assocLegendreFirst (p : ℝ) (-(n : ℝ)) hcoth).unique hsum_fin
  rw [hP, legendreEndingPoly, eval_mul, eval_C, eval_sum_finset, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_X]
  have hmp : m ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hgamma : Real.Gamma (1 - -(n : ℝ) + (m : ℝ)) = ((n + m)! : ℝ) := by
    rw [show 1 - -(n : ℝ) + (m : ℝ) = ((n + m : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hpoch : ((p + n)! : ℝ) / ((n + m)! : ℝ) =
      (ascPochhammer ℝ (p - m)).eval ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) := by
    rw [show p + n = n + m + (p - m) by omega, factorial_add_div_factorial (n + m) (p - m)]
    congr 1; push_cast; ring
  have hexp := exp_mul_coth_ratio_rpow_neg_half n hη
  have hnm_ne : ((n + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + m).factorial_ne_zero
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [hgamma, show -(p : ℝ) - -(n : ℝ) = (n : ℝ) - (p : ℝ) by ring]
  calc _ = 2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
            ((Real.coth η + 1) / 2) ^ (p : ℝ) *
            ((ascPochhammer ℝ m).eval (-(p : ℝ)) / (m ! : ℝ) *
              ((Real.coth η - 1) / (Real.coth η + 1)) ^ m) *
            (ascPochhammer ℝ m).eval ((n : ℝ) - (p : ℝ)) *
            (((p + n)! : ℝ) / ((n + m)! : ℝ)) * 1 := by rw [← hpoch]; ring
    _ = 2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
            ((Real.coth η + 1) / 2) ^ (p : ℝ) *
            ((ascPochhammer ℝ m).eval (-(p : ℝ)) / (m ! : ℝ) *
              ((Real.coth η - 1) / (Real.coth η + 1)) ^ m) *
            (ascPochhammer ℝ m).eval ((n : ℝ) - (p : ℝ)) *
            (((p + n)! : ℝ) / ((n + m)! : ℝ)) *
            (Real.exp ((n : ℝ) * η) *
              ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2)) := by rw [hexp]
    _ = _ := by field_simp [hm_ne, hnm_ne]

/-- Closed-form associated Legendre representation of the polynomial-in-$n$ ending function
$\Re_{n,p}(\cosh\eta)$ for **all** degrees $p \in \mathbb{N}$, all modes $n \in \mathbb{N}$
(including $0 \le n \le p$), and all $0 < \eta$:
$$\Re_{n,p}(\cosh\eta) = 2 (-1)^{p+1} p!\, (p + n)!\, e^{n\eta} \sinh^p\eta\,
  P_p^{-n}(\coth\eta).$$ -/
theorem endingFn_cosh_eq_assocLegendreFirst (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    endingFn n p (Real.cosh η) =
      2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * ((p + n)! : ℝ) * Real.exp ((n : ℝ) * η) *
        (Real.sinh η) ^ p * Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  have hpoly : endingFnPoly p η = legendreEndingPoly p η := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have hinj : Function.Injective (fun k : ℕ ↦ ((p + 1 + k : ℕ) : ℝ)) := fun a b hab ↦ by
      have hnat : p + 1 + a = p + 1 + b := Nat.cast_injective hab
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, eval_endingFnPoly p (p + 1 + k) hη,
      eval_legendreEndingPoly p (p + 1 + k) hη]
    exact endingFn_cosh_eq_assocLegendreFirst_of_ge p (by omega) hη
  rw [← eval_endingFnPoly p n hη, ← eval_legendreEndingPoly p n hη, hpoly]

/-- Azimuthal Fourier cosine series for the reciprocal power $(\cosh\eta - \cos\psi)^{-q}$
($1 \le q$, $0 < \eta$) expressed in terms of the ending function $\Re_{n, q-1}(\cosh\eta)$:
$$\sum_{n = 0}^\infty \frac{(-1)^q}{2 ((q - 1)!)^2 \sinh^{2q - 1}\eta}\,
  \varepsilon_n \cos(n\psi) e^{-n\eta} \Re_{n, q-1}(\cosh\eta)
  = \frac{1}{(\cosh\eta - \cos\psi)^q}.$$ -/
theorem hasSum_endingFn_inv_cosh_sub_cos_pow {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η)
    (ψ : ℝ) :
    HasSum (fun n : ℕ ↦
      (-1 : ℝ) ^ q / (2 * (((q - 1)! : ℝ) ^ 2) * (Real.sinh η) ^ (2 * q - 1)) *
        (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
          endingFn n (q - 1) (Real.cosh η)))
      (1 / (Real.cosh η - Real.cos ψ) ^ q) := by
  refine (Real.hasSum_inv_cosh_sub_cos_pow hq hη ψ).congr_fun fun n ↦ ?_
  have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hsh_ne : Real.sinh η ≠ 0 := hsh_pos.ne'
  have hfac_ne : ((q - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q - 1).factorial_ne_zero
  have hexp : Real.exp (-(n : ℝ) * η) * Real.exp ((n : ℝ) * η) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hsign : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsh_q_ne : (Real.sinh η) ^ q ≠ 0 := pow_ne_zero _ hsh_ne
  have hsh_qm1_ne : (Real.sinh η) ^ (q - 1) ≠ 0 := pow_ne_zero _ hsh_ne
  rw [endingFn_cosh_eq_assocLegendreFirst (q - 1) n hη,
    show q - 1 + 1 = q by omega, show q - 1 + n = n + q - 1 by omega,
    Real.rpow_neg hsh_pos.le, Real.rpow_natCast]
  calc (-1 : ℝ) ^ q / (2 * (((q - 1)! : ℝ) ^ 2) * (Real.sinh η) ^ (2 * q - 1)) *
          (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
            (2 * (-1 : ℝ) ^ q * ((q - 1)! : ℝ) * ((n + q - 1)! : ℝ) * Real.exp ((n : ℝ) * η) *
              (Real.sinh η) ^ (q - 1) *
              Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (Real.coth η)))
      = ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * (Real.exp (-(n : ℝ) * η) * Real.exp ((n : ℝ) * η)) *
          ((2 * ((q - 1)! : ℝ) * (Real.sinh η) ^ (q - 1)) /
            (2 * (((q - 1)! : ℝ) ^ 2) * ((Real.sinh η) ^ q * (Real.sinh η) ^ (q - 1)))) *
          (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * ((n + q - 1)! : ℝ) *
            Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (Real.coth η)) := by
          rw [show 2 * q - 1 = q + (q - 1) by omega, pow_add]; ring
    _ = ((Real.sinh η) ^ q)⁻¹ / ((q - 1)! : ℝ) *
          (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * ((n + q - 1)! : ℝ) *
            Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (Real.coth η)) := by
          rw [hsign, hexp]; field_simp [hfac_ne, hsh_q_ne, hsh_qm1_ne]

/-! ### 4. Counterexample to Mismatched Order Index in Degree-Derivative Formula -/

/-- Concrete counterexample at $p = 0$, $m = 1$, $n = 2$, and $z = \coth 1 > 1$ ($p + 1 \le m$,
$p + 1 \le n$, $m \ne n$) showing that
$\left.\frac{\partial}{\partial\nu} P_\nu^m(z)\right|_{\nu=p}$ does **not** equal
$(-1)^{p+n+1}(p+n)!(n-p-1)! P_p^{-n}(z)$ when the right-hand order index $n$ differs from $m$:
here the left-hand side is strictly positive while the right-hand side is strictly negative. -/
theorem deriv_assocLegendreFirst_index_mismatch_counterexample :
    1 < Real.coth 1 ∧
      deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν ((1 : ℕ) : ℝ) (Real.coth 1)) ((0 : ℕ) : ℝ) ≠
        (-1 : ℝ) ^ (0 + 2 + 1) * (((0 + 2)! : ℝ)) * (((2 - 0 - 1)! : ℝ)) *
          Real.assocLegendreFirst ((0 : ℕ) : ℝ) (-((2 : ℕ) : ℝ)) (Real.coth 1) := by
  have hcoth : 1 < Real.coth 1 := Real.one_lt_coth_of_pos zero_lt_one
  refine ⟨hcoth, ?_⟩
  have hlhs_eq := deriv_assocLegendreFirst_degree_of_lt (p := 0) (m := 1) (by omega) hcoth
  have hp1 : 0 < Real.assocLegendreFirst ((0 : ℕ) : ℝ) (-((1 : ℕ) : ℝ)) (Real.coth 1) :=
    assocLegendreFirst_natCast_neg_natCast_coth_pos 0 1 zero_lt_one
  have hp2 : 0 < Real.assocLegendreFirst ((0 : ℕ) : ℝ) (-((2 : ℕ) : ℝ)) (Real.coth 1) :=
    assocLegendreFirst_natCast_neg_natCast_coth_pos 0 2 zero_lt_one
  have hlhs_pos :
      0 < deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν ((1 : ℕ) : ℝ) (Real.coth 1))
        ((0 : ℕ) : ℝ) := by
    rw [hlhs_eq]
    norm_num at hp1 ⊢
    linarith
  have hrhs_neg :
      (-1 : ℝ) ^ (0 + 2 + 1) * (((0 + 2)! : ℝ)) * (((2 - 0 - 1)! : ℝ)) *
          Real.assocLegendreFirst ((0 : ℕ) : ℝ) (-((2 : ℕ) : ℝ)) (Real.coth 1) < 0 := by
    norm_num at hp2 ⊢
    linarith
  linarith

/-- Existential form of `deriv_assocLegendreFirst_index_mismatch_counterexample`: there exist
integers $p, m, n \in \mathbb{N}$ and $z > 1$ with $p + 1 \le m$, $p + 1 \le n$, and $m \ne n$
for which $\left.\frac{\partial}{\partial\nu} P_\nu^m(z)\right|_{\nu=p} \ne
(-1)^{p+n+1}(p+n)!(n-p-1)! P_p^{-n}(z)$. -/
theorem exists_deriv_assocLegendreFirst_index_mismatch :
    ∃ (p m n : ℕ) (z : ℝ), 1 < z ∧ p + 1 ≤ m ∧ p + 1 ≤ n ∧ m ≠ n ∧
      deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (m : ℝ) z) (p : ℝ) ≠
        (-1 : ℝ) ^ (p + n + 1) * ((p + n)! : ℝ) * ((n - p - 1)! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) z :=
  ⟨0, 1, 2, Real.coth 1, deriv_assocLegendreFirst_index_mismatch_counterexample.1,
    by omega, by omega, by omega, deriv_assocLegendreFirst_index_mismatch_counterexample.2⟩

end Papers.arxiv_1202_1811

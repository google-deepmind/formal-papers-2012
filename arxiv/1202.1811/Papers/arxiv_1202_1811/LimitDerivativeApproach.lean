module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.AzimuthalFourier
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.DegreeDerivative
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Szmytkowski
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Limit-Derivative Approach to Logarithmic Fourier Series (`arXiv:1202.1811v1`)

This module formalizes Section 4 (*"Limit derivative approach to the logarithmic Fourier series"*)
and Appendix A (*"Derivatives with respect to the degree of certain integer-order associated
Legendre functions of the first kind"*) of Howard S. Cohl, *Fourier expansions for a logarithmic
fundamental solution of the polyharmonic equation* (`arXiv:1202.1811v1`), working strictly under
standard Lean axioms and inside `namespace Papers.arxiv_1202_1811`.

## Main declarations

* Appendix A degree-derivative bridges (Eqs. (A1)–(A3)):
  `deriv_legendre_degree_zero_zero_hypergeom`, `deriv_assocLegendreFirst_degree_of_le`,
  `deriv_assocLegendreFirst_degree_of_lt` (repairing the source's `m` vs `n` typo on the
  right-hand side of Eq. (A3)), `deriv_assocLegendreFirst_degree_order_zero`,
  `deriv_assocLegendreFirst_degree_self`, and `deriv_assocLegendreFirst_degree_zero_zero`.
* Section 4 component derivatives and limit-derivative identities:
  `hasDerivAt_cosh_sub_cos_rpow_add_nat`, `tendsto_deriv_cosh_sub_cos_rpow_add_nat`,
  `hasDerivAt_sinh_rpow_add_nat`, `tendsto_deriv_sinh_rpow_add_nat`,
  `hasDerivAt_inv_ascPochhammer_add_nat`, `tendsto_deriv_inv_ascPochhammer_add_nat`,
  `hasDerivAt_assocLegendreFirst_degree_shift`, `tendsto_deriv_assocLegendreFirst_degree_shift`.
* Section 4 full Fourier series and coefficient API:
  `limitDerivResidualCoeff`, `limitDerivCoeff`, `limitDerivSeriesTerm`,
  `hasSum_limitDeriv_cosh_sub_cos_pow_log`, `hasSum_limitDerivResidual`,
  `limit_derivative_log_fourier`, `summable_abs_limitDerivResidualCoeff`, and
  `summable_abs_limitDerivCoeff`.
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Filter Finset Polynomial
open scoped Nat Real Topology

/-! ### 1. Appendix A: Degree Derivatives of Associated Legendre Functions -/

/-- Degree derivative of $P_\nu(x)$ at $\nu = 0$ on $(1, 3)$ in Gauss hypergeometric form
(`Magnus–Oberhettinger–Soni`, \S 4.4.3). -/
theorem deriv_legendre_degree_zero_zero_hypergeom {x : ℝ} (hx1 : 1 < x) (hx3 : x < 3) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν 0 x) 0 =
      (x - 1) / 2 *
        (ordinaryHypergeometric (1 : ℂ) (1 : ℂ) (2 : ℂ) (((1 - x) / 2 : ℝ) : ℂ)).re :=
  Real.deriv_assocLegendreFirst_degree_zero_zero_eq_ordinaryHypergeometric hx1 hx3

/-- Szmytkowski's degree-derivative formula for integer order `0 ≤ m ≤ p` on `(1, ∞)`. -/
theorem deriv_assocLegendreFirst_degree_of_le {p m : ℕ} (hmp : m ≤ p) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
      Real.assocLegendreFirst (p : ℝ) (m : ℝ) x * Real.log ((x + 1) / 2) +
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) -
          Real.digamma ((p : ℝ) - m + 1)) *
          Real.assocLegendreFirst (p : ℝ) (m : ℝ) x +
        (-1 : ℝ) ^ (p + m) *
          ∑ k ∈ range (p - m), (-1 : ℝ) ^ k *
            ((2 * (k : ℝ) + 2 * (m : ℝ) + 1) *
              (1 + (k ! : ℝ) * ((p + m)! : ℝ) / (((k + 2 * m)! : ℝ) * ((p - m)! : ℝ))) /
              (((p : ℝ) - m - k) * ((p : ℝ) + m + k + 1))) *
            Real.assocLegendreFirst ((k + m : ℕ) : ℝ) (m : ℝ) x +
        (-1 : ℝ) ^ p * (((p + m)! : ℝ) / ((p - m)! : ℝ)) *
          ∑ k ∈ range m, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) (-(m : ℝ)) x :=
  Real.deriv_assocLegendreFirst_degree_natCast_of_le hmp hx

/-- Szmytkowski's degree-derivative formula for integer order `p < m` (`m ≥ p + 1`) on `(1, ∞)`.
In the source formula, the left-hand side writes order `m` while the right-hand side erroneously
writes `n` for `m`; here both sides consistently use `m`. -/
theorem deriv_assocLegendreFirst_degree_of_lt {p m : ℕ} (hpm : p < m) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (m : ℝ) x) (p : ℝ) =
      (-1 : ℝ) ^ (p + m + 1) * ((p + m)! : ℝ) * ((m - p - 1)! : ℝ) *
        Real.assocLegendreFirst (p : ℝ) (-(m : ℝ)) x :=
  Real.deriv_assocLegendreFirst_degree_natCast_of_lt hpm hx

/-- Specialization of `deriv_assocLegendreFirst_degree_of_le` at order `m = 0` on `(1, ∞)`. -/
theorem deriv_assocLegendreFirst_degree_order_zero (p : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν 0 x) (p : ℝ) =
      Real.assocLegendreFirst (p : ℝ) 0 x * Real.log ((x + 1) / 2) +
        2 * (Real.digamma (2 * p + 1) - Real.digamma (p + 1)) *
          Real.assocLegendreFirst (p : ℝ) 0 x +
        2 * (-1 : ℝ) ^ p *
          ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) * Real.assocLegendreFirst (k : ℝ) 0 x :=
  Real.deriv_assocLegendreFirst_degree_natCast_zero p hx

/-- Specialization of `deriv_assocLegendreFirst_degree_of_le` at `m = p` on `(1, ∞)`. -/
theorem deriv_assocLegendreFirst_degree_self (p : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (p : ℝ) x) (p : ℝ) =
      Real.assocLegendreFirst (p : ℝ) (p : ℝ) x * Real.log ((x + 1) / 2) +
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) + Real.eulerMascheroniConstant) *
          Real.assocLegendreFirst (p : ℝ) (p : ℝ) x +
        (-1 : ℝ) ^ p * ((2 * p)! : ℝ) *
          ∑ k ∈ range p, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) (-(p : ℝ)) x :=
  Real.deriv_assocLegendreFirst_degree_natCast_self p hx

/-- Degree derivative at `p = m = 0` on `(1, ∞)`. -/
theorem deriv_assocLegendreFirst_degree_zero_zero {x : ℝ} (hx : 1 < x) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν 0 x) 0 = Real.log ((x + 1) / 2) :=
  Real.deriv_assocLegendreFirst_degree_zero_zero hx

/-! ### 2. Limit-Derivative Components for Section 4 -/

private lemma hasDerivAt_const_rpow_add_nat {a : ℝ} (ha : 0 < a) (p : ℕ) (ν : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ (t + p)) (a ^ (ν + p) * Real.log a) ν := by
  simpa [mul_comm, mul_one] using ((hasDerivAt_id ν).add_const (p : ℝ)).const_rpow ha

private lemma tendsto_deriv_const_rpow_add_nat {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Tendsto (deriv (fun t : ℝ ↦ a ^ (t + p))) (𝓝 0) (𝓝 (a ^ p * Real.log a)) := by
  have hfn : deriv (fun t : ℝ ↦ a ^ (t + p)) = fun t : ℝ ↦ a ^ (t + p) * Real.log a :=
    funext fun t ↦ (hasDerivAt_const_rpow_add_nat ha p t).deriv
  rw [hfn]
  have hcont : ContinuousAt (fun t : ℝ ↦ a ^ (t + p) * Real.log a) 0 :=
    ((continuousAt_const.rpow (continuousAt_id.add continuousAt_const) (Or.inl ha.ne')).mul
      continuousAt_const)
  simpa [zero_add, Real.rpow_natCast] using hcont.tendsto

/-- Derivative of `ν ↦ (cosh η - cos ψ) ^ (ν + p)` at `ν = 0`. -/
theorem hasDerivAt_cosh_sub_cos_rpow_add_nat (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasDerivAt (fun ν : ℝ ↦ (Real.cosh η - Real.cos ψ) ^ (ν + p))
      ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ)) 0 := by
  simpa [zero_add, Real.rpow_natCast] using
    hasDerivAt_const_rpow_add_nat (Real.cosh_sub_cos_pos hη ψ) p 0

/-- Limit as `ν → 0` of the derivative of `ν ↦ (cosh η - cos ψ) ^ (ν + p)`. -/
theorem tendsto_deriv_cosh_sub_cos_rpow_add_nat (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    Tendsto (deriv (fun ν : ℝ ↦ (Real.cosh η - Real.cos ψ) ^ (ν + p))) (𝓝 0)
      (𝓝 ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ))) :=
  tendsto_deriv_const_rpow_add_nat (Real.cosh_sub_cos_pos hη ψ) p

/-- Derivative of `ν ↦ (sinh η) ^ (ν + p)` at `ν = 0`. -/
theorem hasDerivAt_sinh_rpow_add_nat (p : ℕ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun ν : ℝ ↦ (Real.sinh η) ^ (ν + p)) ((Real.sinh η) ^ p * Real.log (Real.sinh η))
      0 := by
  simpa [zero_add, Real.rpow_natCast] using
    hasDerivAt_const_rpow_add_nat (Real.sinh_pos_iff.mpr hη) p 0

/-- Limit as `ν → 0` of the derivative of `ν ↦ (sinh η) ^ (ν + p)`. -/
theorem tendsto_deriv_sinh_rpow_add_nat (p : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (deriv (fun ν : ℝ ↦ (Real.sinh η) ^ (ν + p))) (𝓝 0)
      (𝓝 ((Real.sinh η) ^ p * Real.log (Real.sinh η))) :=
  tendsto_deriv_const_rpow_add_nat (Real.sinh_pos_iff.mpr hη) p

private lemma ascPochhammer_eval_eq_prod (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_pos_of_pos (n : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  rw [ascPochhammer_eval_eq_prod]; exact prod_pos fun j _ ↦ by positivity

private lemma ascPochhammer_natCast_succ_mul_factorial (p n : ℕ) :
    (ascPochhammer ℝ n).eval ((p : ℝ) + 1) * (p ! : ℝ) = ((p + n)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm ((p : ℝ) + 1 + n), ← mul_assoc, ih,
      show p + (n + 1) = (p + n) + 1 by ring, Nat.factorial_succ]
    push_cast; ring

private lemma inv_ascPochhammer_natCast_succ (p n : ℕ) :
    ((ascPochhammer ℝ n).eval ((p : ℝ) + 1))⁻¹ = (p ! : ℝ) / ((p + n)! : ℝ) := by
  have hpn_ne : ((p + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + n).factorial_ne_zero
  rw [eq_div_iff hpn_ne,
    inv_mul_eq_iff_eq_mul₀ (ascPochhammer_eval_pos_of_pos n (by positivity)).ne']
  exact (ascPochhammer_natCast_succ_mul_factorial p n).symm

private lemma ascPochhammer_neg_natCast_mul_add (p n : ℕ) (hnp : n ≤ p) :
    (ascPochhammer ℝ n).eval (-(p : ℝ)) * (((p - n)! : ℕ) : ℝ) = (-1 : ℝ) ^ n * (p ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnp' : n ≤ p := Nat.le_of_succ_le hnp
    have hfac : ((p - n)! : ℝ) = ((p - n : ℕ) : ℝ) * (((p - (n + 1))! : ℕ) : ℝ) := by
      have hsub : p - n = (p - (n + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_succ_eval, mul_assoc,
      show (-(p : ℝ) + (n : ℝ)) * (((p - (n + 1))! : ℕ) : ℝ) = -(((p - n)! : ℕ) : ℝ) by
        rw [hfac, Nat.cast_sub hnp']; ring]
    calc (ascPochhammer ℝ n).eval (-(p : ℝ)) * -(((p - n)! : ℕ) : ℝ)
        = -((ascPochhammer ℝ n).eval (-(p : ℝ)) * (((p - n)! : ℕ) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (n + 1) * (p ! : ℝ) := by rw [ih hnp', pow_succ]; ring

private lemma hasDerivAt_inv_ascPochhammer_at (n : ℕ) {a ν : ℝ} (hνa : 0 < ν + a) :
    HasDerivAt (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + a))⁻¹)
      (((ascPochhammer ℝ n).eval (ν + a))⁻¹ * (-∑ j ∈ range n, (ν + a + j)⁻¹)) ν := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ n ih =>
    have hfun : (fun t : ℝ ↦ ((ascPochhammer ℝ (n + 1)).eval (t + a))⁻¹) =
        fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + a))⁻¹ * (t + a + n)⁻¹ := by
      ext t; rw [ascPochhammer_succ_eval, mul_inv]
    rw [hfun]
    have hne : ν + a + (n : ℝ) ≠ 0 := by positivity
    have hinv : HasDerivAt (fun t : ℝ ↦ (t + a + (n : ℝ))⁻¹)
        (-(1 : ℝ) / (ν + a + (n : ℝ)) ^ 2) ν := by
      simpa using (((hasDerivAt_id ν).add_const a).add_const (n : ℝ)).fun_inv hne
    refine (ih.mul hinv).congr_deriv ?_
    have hP_ne : (ascPochhammer ℝ n).eval (ν + a) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos n hνa).ne'
    rw [ascPochhammer_succ_eval, mul_inv, sum_range_succ]
    field_simp [hP_ne, hne]; ring

private lemma hasDerivAt_inv_ascPochhammer_add_one (p n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + 1))⁻¹)
      ((p ! : ℝ) / ((p + n)! : ℝ) * (Real.digamma (p + 1) - Real.digamma (p + 1 + n)))
      (p : ℝ) := by
  refine (hasDerivAt_inv_ascPochhammer_at n (a := 1) (ν := (p : ℝ))
    (by positivity)).congr_deriv ?_
  have hreg : ∀ m : ℕ, ((p : ℝ) + 1) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  have hdig := Real.digamma_apply_add_nat hreg n
  rw [inv_ascPochhammer_natCast_succ]
  congr 1; linarith [hdig]

/-- Derivative of `ν ↦ ((ascPochhammer ℝ n).eval (ν + p + 1))⁻¹` at `ν = 0`. -/
theorem hasDerivAt_inv_ascPochhammer_add_nat (p n : ℕ) :
    HasDerivAt (fun ν : ℝ ↦ ((ascPochhammer ℝ n).eval (ν + p + 1))⁻¹)
      ((p ! : ℝ) / ((p + n)! : ℝ) * (Real.digamma (p + 1) - Real.digamma (p + 1 + n))) 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + 1))⁻¹)
      ((p ! : ℝ) / ((p + n)! : ℝ) * (Real.digamma (p + 1) - Real.digamma (p + 1 + n)))
      (0 + (p : ℝ)) := by
    simpa only [zero_add] using hasDerivAt_inv_ascPochhammer_add_one p n
  have hcomp := hd.comp 0 ((hasDerivAt_id (0 : ℝ)).add_const (p : ℝ))
  simpa [Function.comp_def, add_assoc] using hcomp

/-- Limit as `ν → 0` of the derivative of `ν ↦ ((ascPochhammer ℝ n).eval (ν + p + 1))⁻¹`. -/
theorem tendsto_deriv_inv_ascPochhammer_add_nat (p n : ℕ) :
    Tendsto (deriv (fun ν : ℝ ↦ ((ascPochhammer ℝ n).eval (ν + p + 1))⁻¹)) (𝓝 0)
      (𝓝 ((p ! : ℝ) / ((p + n)! : ℝ) * (Real.digamma (p + 1) - Real.digamma (p + 1 + n)))) := by
  have hfn : deriv (fun ν : ℝ ↦ ((ascPochhammer ℝ n).eval (ν + p + 1))⁻¹) =ᶠ[𝓝 0]
      fun ν : ℝ ↦ (∏ j ∈ range n, (ν + ((p : ℝ) + 1) + j))⁻¹ *
        (-∑ j ∈ range n, (ν + ((p : ℝ) + 1) + j)⁻¹) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with ν hν
    have hν' : (-1 : ℝ) < ν := Set.mem_Ioi.mp hν
    have hpos : 0 < ν + ((p : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hd := hasDerivAt_inv_ascPochhammer_at n hpos
    rw [show (fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + p + 1))⁻¹) =
        fun t : ℝ ↦ ((ascPochhammer ℝ n).eval (t + ((p : ℝ) + 1)))⁻¹ from
      funext fun t ↦ by congr 2; ring, hd.deriv, ascPochhammer_eval_eq_prod]
  have hprod : ∀ m : ℕ, Tendsto (fun ν : ℝ ↦ ∏ j ∈ range m, (ν + ((p : ℝ) + 1) + j)) (𝓝 0)
      (𝓝 (∏ j ∈ range m, ((0 : ℝ) + ((p : ℝ) + 1) + j))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [prod_range_succ]
      exact ih.mul ((continuousAt_id.add continuousAt_const).add continuousAt_const).tendsto
  have hsum : ∀ m : ℕ, Tendsto (fun ν : ℝ ↦ ∑ j ∈ range m, (ν + ((p : ℝ) + 1) + j)⁻¹) (𝓝 0)
      (𝓝 (∑ j ∈ range m, ((0 : ℝ) + ((p : ℝ) + 1) + j)⁻¹)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [sum_range_succ]
      exact ih.add
        (((continuousAt_id.add continuousAt_const).add continuousAt_const).inv₀
          (by
            change (0 : ℝ) + ((p : ℝ) + 1) + (m : ℝ) ≠ 0
            simp only [zero_add]
            positivity)).tendsto
  have htend :=
    ((hprod n).inv₀ (prod_ne_zero_iff.mpr fun j _ ↦ by simp only [zero_add]; positivity)).mul
      (hsum n).neg
  have h0_eq :
      (∏ j ∈ range n, ((0 : ℝ) + ((p : ℝ) + 1) + j))⁻¹ *
          (-∑ j ∈ range n, ((0 : ℝ) + ((p : ℝ) + 1) + j)⁻¹) =
        (p ! : ℝ) / ((p + n)! : ℝ) * (Real.digamma (p + 1) - Real.digamma (p + 1 + n)) := by
    rw [← hfn.eq_of_nhds, (hasDerivAt_inv_ascPochhammer_add_nat p n).deriv]
  rw [← h0_eq]
  exact htend.congr' hfn.symm

/-- Shift identity relating the derivative at `0` of `ν ↦ P_{ν + p}^n(coth η)` to the degree
derivative at `ν = p`. -/
theorem hasDerivAt_assocLegendreFirst_degree_shift (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    deriv (fun ν : ℝ ↦ Real.assocLegendreFirst (ν + p) (n : ℝ) (Real.coth η)) 0 =
      deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (n : ℝ) (Real.coth η)) (p : ℝ) := by
  have hd : HasDerivAt (fun ν : ℝ ↦ Real.assocLegendreFirst ν (n : ℝ) (Real.coth η))
      (deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (n : ℝ) (Real.coth η)) (p : ℝ))
      (0 + (p : ℝ)) := by
    simpa only [zero_add] using
      ((Real.contDiff_assocLegendreFirst_degree (n : ℝ)
        (Real.one_lt_coth_of_pos hη)).differentiable (by simp) (p : ℝ)).hasDerivAt
  have hcomp := (hd.comp 0 ((hasDerivAt_id (0 : ℝ)).add_const (p : ℝ))).deriv
  simpa [Function.comp_def] using hcomp

/-- Limit as `ν → 0` of the derivative of `ν ↦ P_{ν + p}^n(coth η)`. -/
theorem tendsto_deriv_assocLegendreFirst_degree_shift (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (deriv (fun ν : ℝ ↦ Real.assocLegendreFirst (ν + p) (n : ℝ) (Real.coth η))) (𝓝 0)
      (𝓝 (deriv (fun ν : ℝ ↦ Real.assocLegendreFirst ν (n : ℝ) (Real.coth η)) (p : ℝ))) := by
  have hsmooth : ContDiff ℝ ⊤ (fun ν : ℝ ↦ Real.assocLegendreFirst ν (n : ℝ) (Real.coth η)) :=
    Real.contDiff_assocLegendreFirst_degree (n : ℝ) (Real.one_lt_coth_of_pos hη)
  have hfn : deriv (fun ν : ℝ ↦ Real.assocLegendreFirst (ν + p) (n : ℝ) (Real.coth η)) =
      fun ν : ℝ ↦ deriv (fun t : ℝ ↦ Real.assocLegendreFirst t (n : ℝ) (Real.coth η))
        (ν + p) := by
    ext ν
    have hd := (hsmooth.differentiable (by simp) (ν + p)).hasDerivAt
    have hcomp := (hd.comp ν ((hasDerivAt_id ν).add_const (p : ℝ))).deriv
    simpa [Function.comp_def] using hcomp
  rw [hfn]
  have hcont : ContinuousAt
      (fun ν : ℝ ↦ deriv (fun t : ℝ ↦ Real.assocLegendreFirst t (n : ℝ) (Real.coth η)) (ν + p))
      0 :=
    (hsmooth.continuous_deriv (by simp)).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
  simpa only [zero_add] using hcont.tendsto

/-! ### 3. Section 4 Full Limit-Derivative Fourier Series -/

/-- Residual azimuthal Fourier cosine coefficient (after subtracting the
`(η - log 2) * (cosh η - cos ψ) ^ p` term) obtained via the limit-derivative approach. -/
def limitDerivResidualCoeff (p n : ℕ) (η : ℝ) : ℝ :=
  if n ≤ p then
    (p ! : ℝ) * (Real.sinh η) ^ p *
      ((-1 : ℝ) ^ n * Real.neumannFactor n / ((p + n)! : ℝ) *
        (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) - Real.digamma (p + 1 - n)) *
        Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) +
      (-1 : ℝ) ^ p * Real.neumannFactor n / ((p + n)! : ℝ) *
        ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
          (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
          (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
          Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) +
      2 * (-1 : ℝ) ^ p * (-1 : ℝ) ^ n / ((p - n)! : ℝ) *
        ∑ k ∈ range n, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
          (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
          Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η))
  else
    2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p * ((n - p - 1)! : ℝ) *
      Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η)

/-- Full azimuthal Fourier cosine coefficient of `(cosh η - cos ψ) ^ p * log (cosh η - cos ψ)`
obtained via the limit-derivative approach. -/
def limitDerivCoeff (p n : ℕ) (η : ℝ) : ℝ :=
  limitDerivResidualCoeff p n η +
    if n ≤ p then
      (η - Real.log 2) * (Real.sinh η) ^ p *
        ((-1 : ℝ) ^ n * Real.neumannFactor n * (p ! : ℝ) / ((p + n)! : ℝ)) *
        Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η)
    else 0

/-- The `n`-th term of the full limit-derivative Fourier cosine series for
`(cosh η - cos ψ) ^ p * log (cosh η - cos ψ)`. -/
def limitDerivSeriesTerm (p n : ℕ) (η ψ : ℝ) : ℝ :=
  limitDerivCoeff p n η * Real.cos ((n : ℝ) * ψ)

/-- Definitional unfolding of `limitDerivResidualCoeff`. -/
theorem limitDerivResidualCoeff_def (p n : ℕ) (η : ℝ) :
    limitDerivResidualCoeff p n η =
      if n ≤ p then
        (p ! : ℝ) * (Real.sinh η) ^ p *
          ((-1 : ℝ) ^ n * Real.neumannFactor n / ((p + n)! : ℝ) *
            (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
              Real.digamma (p + 1 - n)) *
            Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) +
          (-1 : ℝ) ^ p * Real.neumannFactor n / ((p + n)! : ℝ) *
            ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
              (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
              (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
              Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) +
          2 * (-1 : ℝ) ^ p * (-1 : ℝ) ^ n / ((p - n)! : ℝ) *
            ∑ k ∈ range n, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
              (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
              Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η))
      else
        2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p * ((n - p - 1)! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) :=
  (rfl)

/-- Evaluation of `limitDerivResidualCoeff` in the finite regime `n ≤ p`. -/
@[simp, grind =]
theorem limitDerivResidualCoeff_of_le {p n : ℕ} (hnp : n ≤ p) (η : ℝ) :
    limitDerivResidualCoeff p n η =
      (p ! : ℝ) * (Real.sinh η) ^ p *
        ((-1 : ℝ) ^ n * Real.neumannFactor n / ((p + n)! : ℝ) *
          (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
            Real.digamma (p + 1 - n)) *
          Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) +
        (-1 : ℝ) ^ p * Real.neumannFactor n / ((p + n)! : ℝ) *
          ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
            (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
            (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
            Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) +
        2 * (-1 : ℝ) ^ p * (-1 : ℝ) ^ n / ((p - n)! : ℝ) *
          ∑ k ∈ range n, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
            (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
            Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η)) := by
  simp [limitDerivResidualCoeff_def, hnp]

/-- Evaluation of `limitDerivResidualCoeff` in the tail regime `p < n`. -/
@[simp, grind =]
theorem limitDerivResidualCoeff_of_lt {p n : ℕ} (hpn : p < n) (η : ℝ) :
    limitDerivResidualCoeff p n η =
      2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p * ((n - p - 1)! : ℝ) *
        Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  simp [limitDerivResidualCoeff_def, Nat.not_le.mpr hpn]

/-- Definitional unfolding of `limitDerivCoeff`. -/
theorem limitDerivCoeff_def (p n : ℕ) (η : ℝ) :
    limitDerivCoeff p n η =
      limitDerivResidualCoeff p n η +
        if n ≤ p then
          (η - Real.log 2) * (Real.sinh η) ^ p *
            ((-1 : ℝ) ^ n * Real.neumannFactor n * (p ! : ℝ) / ((p + n)! : ℝ)) *
            Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η)
        else 0 :=
  (rfl)

/-- Evaluation of `limitDerivCoeff` in the finite regime `n ≤ p`. -/
@[simp, grind =]
theorem limitDerivCoeff_of_le {p n : ℕ} (hnp : n ≤ p) (η : ℝ) :
    limitDerivCoeff p n η =
      limitDerivResidualCoeff p n η +
        (η - Real.log 2) * (Real.sinh η) ^ p *
          ((-1 : ℝ) ^ n * Real.neumannFactor n * (p ! : ℝ) / ((p + n)! : ℝ)) *
          Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) := by
  simp [limitDerivCoeff_def, hnp]

/-- Evaluation of `limitDerivCoeff` in the tail regime `p < n`. -/
@[simp, grind =]
theorem limitDerivCoeff_of_lt {p n : ℕ} (hpn : p < n) (η : ℝ) :
    limitDerivCoeff p n η = limitDerivResidualCoeff p n η := by
  simp [limitDerivCoeff_def, Nat.not_le.mpr hpn]

/-- Definitional unfolding of `limitDerivSeriesTerm`. -/
theorem limitDerivSeriesTerm_def (p n : ℕ) (η ψ : ℝ) :
    limitDerivSeriesTerm p n η ψ = limitDerivCoeff p n η * Real.cos ((n : ℝ) * ψ) :=
  (rfl)

/-- Applied rewrite for `limitDerivSeriesTerm`. -/
@[simp, grind =]
theorem limitDerivSeriesTerm_apply (p n : ℕ) (η ψ : ℝ) :
    limitDerivSeriesTerm p n η ψ = limitDerivCoeff p n η * Real.cos ((n : ℝ) * ψ) :=
  (rfl)

private lemma log_sinh_add_log_coth_add_one_div_two {η : ℝ} (hη : 0 < η) :
    Real.log (Real.sinh η) + Real.log ((Real.coth η + 1) / 2) = η - Real.log 2 := by
  have hsh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hc : 1 < Real.coth η := Real.one_lt_coth_of_pos hη
  have hprod : Real.sinh η * ((Real.coth η + 1) / 2) = Real.exp η / 2 := by
    rw [Real.coth_def]; field_simp [hsh.ne']; rw [Real.cosh_add_sinh]
  rw [← Real.log_mul hsh.ne' (by positivity), hprod,
    Real.log_div (Real.exp_pos η).ne' two_ne_zero, Real.log_exp]

private lemma deriv_cohlDominici_coeff_eq_limitDerivCoeff (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    deriv (fun t : ℝ ↦ (Real.sinh η) ^ t *
        ((-1 : ℝ) ^ n * Real.neumannFactor n / (ascPochhammer ℝ n).eval (t + 1) *
          Real.assocLegendreFirst t (n : ℝ) (Real.coth η))) (p : ℝ) =
      limitDerivCoeff p n η := by
  have hsh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hcoth : 1 < Real.coth η := Real.one_lt_coth_of_pos hη
  have hg1 : HasDerivAt (fun t : ℝ ↦ (Real.sinh η) ^ t)
      ((Real.sinh η) ^ p * Real.log (Real.sinh η)) (p : ℝ) := by
    simpa [Real.rpow_natCast, mul_comm] using (hasDerivAt_id (p : ℝ)).const_rpow hsh
  have hg2 : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ n * Real.neumannFactor n /
        (ascPochhammer ℝ n).eval (t + 1))
      ((-1 : ℝ) ^ n * Real.neumannFactor n * ((p ! : ℝ) / ((p + n)! : ℝ) *
        (Real.digamma (p + 1) - Real.digamma (p + 1 + n)))) (p : ℝ) := by
    simpa only [div_eq_mul_inv] using
      (hasDerivAt_inv_ascPochhammer_add_one p n).const_mul ((-1 : ℝ) ^ n * Real.neumannFactor n)
  have hg3 : HasDerivAt (fun t : ℝ ↦ Real.assocLegendreFirst t (n : ℝ) (Real.coth η))
      (deriv (fun t : ℝ ↦ Real.assocLegendreFirst t (n : ℝ) (Real.coth η)) (p : ℝ)) (p : ℝ) :=
    ((Real.contDiff_assocLegendreFirst_degree (n : ℝ) hcoth).differentiable
      (by simp) (p : ℝ)).hasDerivAt
  rw [(hg1.fun_mul (hg2.fun_mul hg3)).deriv]
  simp only [Real.rpow_natCast, div_eq_mul_inv, inv_ascPochhammer_natCast_succ]
  have hpn_ne : ((p + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + n).factorial_ne_zero
  by_cases hnp : n ≤ p
  · rw [limitDerivCoeff_of_le hnp, limitDerivResidualCoeff_of_le hnp,
      Real.deriv_assocLegendreFirst_degree_natCast_of_le hnp hcoth]
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (p + n) = (-1 : ℝ) ^ p := by
      rw [← pow_add, show n + (p + n) = 2 * n + p by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, one_mul]
    have hsum1 :
        ∑ k ∈ range (p - n), (-1 : ℝ) ^ k *
            ((2 * (k : ℝ) + 2 * (n : ℝ) + 1) *
              (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((k + 2 * n)! : ℝ) * ((p - n)! : ℝ))) /
              (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1))) *
            Real.assocLegendreFirst ((k + n : ℕ) : ℝ) (n : ℝ) (Real.coth η) =
          ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
            (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
            (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
            Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [show k + 2 * n = 2 * n + k by omega, show k + n = n + k by omega]; ring
    rw [hsum1, show Real.digamma ((p : ℝ) - n + 1) = Real.digamma (p + 1 - n) by congr 1; ring]
    set S1 := ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
      (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
      (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
      Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η)
    set S2 := ∑ k ∈ range n, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) /
      (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
      Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η)
    set P := Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η)
    simp only [div_eq_mul_inv]
    calc (Real.sinh η) ^ p * Real.log (Real.sinh η) *
            ((-1 : ℝ) ^ n * Real.neumannFactor n * ((p ! : ℝ) * ((p + n)! : ℝ)⁻¹) * P) +
          (Real.sinh η) ^ p *
            ((-1 : ℝ) ^ n * Real.neumannFactor n * ((p ! : ℝ) * ((p + n)! : ℝ)⁻¹ *
                (Real.digamma (p + 1) - Real.digamma (p + 1 + n))) * P +
              (-1 : ℝ) ^ n * Real.neumannFactor n * ((p ! : ℝ) * ((p + n)! : ℝ)⁻¹) *
                (P * Real.log ((Real.coth η + 1) / 2) +
                  (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1) -
                    Real.digamma (p + 1 - n)) * P +
                  (-1 : ℝ) ^ (p + n) * S1 +
                  (-1 : ℝ) ^ p * (((p + n)! : ℝ) * ((p - n)! : ℝ)⁻¹) * S2))
        = (Real.log (Real.sinh η) + Real.log ((Real.coth η + 1) / 2)) * (Real.sinh η) ^ p *
              ((-1 : ℝ) ^ n * Real.neumannFactor n * (p ! : ℝ) * ((p + n)! : ℝ)⁻¹) * P +
            (p ! : ℝ) * (Real.sinh η) ^ p *
              ((-1 : ℝ) ^ n * Real.neumannFactor n * ((p + n)! : ℝ)⁻¹ *
                (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
                  Real.digamma (p + 1 - n)) * P +
              ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (p + n)) * Real.neumannFactor n * ((p + n)! : ℝ)⁻¹ * S1 +
              Real.neumannFactor n * (-1 : ℝ) ^ p * (-1 : ℝ) ^ n *
                (((p + n)! : ℝ) * ((p + n)! : ℝ)⁻¹) * ((p - n)! : ℝ)⁻¹ * S2) := by ring
      _ = _ := by
          rw [log_sinh_add_log_coth_add_one_div_two hη, hpow, mul_inv_cancel₀ hpn_ne, mul_one]
          rcases eq_or_ne n 0 with rfl | hn0
          · simp only [S2, range_zero, sum_empty, mul_zero, add_zero]; ring
          · rw [Real.neumannFactor_of_pos (Nat.pos_of_ne_zero hn0)]; ring
  · have hpn : p < n := Nat.lt_of_not_le hnp
    rw [limitDerivCoeff_of_lt hpn, limitDerivResidualCoeff_of_lt hpn,
      Real.assocLegendreFirst_natCast_eq_zero_of_lt hpn hcoth,
      Real.deriv_assocLegendreFirst_degree_natCast_of_lt hpn hcoth,
      Real.neumannFactor_of_pos (by omega : 0 < n)]
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (p + n + 1) = (-1 : ℝ) ^ (p + 1) := by
      rw [← pow_add, show n + (p + n + 1) = 2 * n + (p + 1) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
    simp only [mul_zero, zero_add]
    calc (Real.sinh η) ^ p * ((-1 : ℝ) ^ n * 2 * ((p ! : ℝ) * ((p + n)! : ℝ)⁻¹) *
          ((-1 : ℝ) ^ (p + n + 1) * ((p + n)! : ℝ) * ((n - p - 1)! : ℝ) *
            Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η)))
        = 2 * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (p + n + 1)) * (p ! : ℝ) * (Real.sinh η) ^ p *
            (((p + n)! : ℝ) * ((p + n)! : ℝ)⁻¹) * ((n - p - 1)! : ℝ) *
            Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by ring
      _ = _ := by rw [hpow, mul_inv_cancel₀ hpn_ne, mul_one]

private lemma ascPochhammer_ofReal_eq (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_deriv_cohlDominici_term (p n : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    ((deriv (fun t : ℝ ↦ (Real.sinh η) ^ t *
        ((-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) /
          (ascPochhammer ℝ n).eval (t + 1) *
          Real.assocLegendreFirst t (n : ℝ) (Real.coth η))) (p : ℝ) : ℝ) : ℂ) =
      deriv (fun t : ℂ ↦ (Real.sinh η : ℂ) ^ t *
        ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
          (ascPochhammer ℂ n).eval (t + 1) *
          Complex.assocLegendreFirst t (n : ℂ) (Real.coth η : ℂ))) (p : ℂ) := by
  have hsh : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hcoth : 1 < Real.coth η := Real.one_lt_coth_of_pos hη
  have hdiffR : DifferentiableAt ℝ (fun t : ℝ ↦ (Real.sinh η) ^ t *
      ((-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval (t + 1) *
        Real.assocLegendreFirst t (n : ℝ) (Real.coth η))) (p : ℝ) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.sinh η) ^ t)
        ((Real.sinh η) ^ (p : ℝ) * Real.log (Real.sinh η)) (p : ℝ) := by
      simpa [mul_comm] using (hasDerivAt_id (p : ℝ)).const_rpow hsh
    have hd2 := (hasDerivAt_inv_ascPochhammer_add_one p n).const_mul
      ((-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ))
    have hd3 := ((Real.contDiff_assocLegendreFirst_degree (n : ℝ) hcoth).differentiable
      (by simp) (p : ℝ)).hasDerivAt
    simpa only [div_eq_mul_inv] using (hd1.fun_mul (hd2.fun_mul hd3)).differentiableAt
  have hdiffC : DifferentiableAt ℂ (fun t : ℂ ↦ (Real.sinh η : ℂ) ^ t *
      ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
        (ascPochhammer ℂ n).eval (t + 1) *
        Complex.assocLegendreFirst t (n : ℂ) (Real.coth η : ℂ))) (p : ℂ) := by
    have hd1 := ((hasDerivAt_id (p : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hsh.ne'))).differentiableAt
    have hpoch_ne : (ascPochhammer ℂ n).eval ((p : ℂ) + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hkc⟩
      have hre := congrArg Complex.re hkc
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) k]
    have hd2 : DifferentiableAt ℂ (fun t : ℂ ↦
        (-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
          (ascPochhammer ℂ n).eval (t + 1)) (p : ℂ) :=
      (differentiableAt_const _).div
        ((ascPochhammer ℂ n).differentiable.comp (differentiable_id.add_const 1) (p : ℂ))
        hpoch_ne
    have hcoth_pos : 0 < (Real.coth η : ℂ).re := by
      simpa only [Complex.ofReal_re] using Real.coth_pos_of_pos hη
    have hd3 := (Complex.analyticOnNhd_assocLegendreFirst_degree (n : ℂ) hcoth_pos (p : ℂ)
      (Set.mem_univ _)).differentiableAt
    exact hd1.fun_mul (hd2.fun_mul hd3)
  have hrC := hdiffR.hasDerivAt.ofReal_comp
  have hcR := hdiffC.hasDerivAt.comp_ofReal
  have heq : (fun t : ℝ ↦ (((Real.sinh η) ^ t *
      ((-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) /
        (ascPochhammer ℝ n).eval (t + 1) *
        Real.assocLegendreFirst t (n : ℝ) (Real.coth η)) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (Real.sinh η : ℂ) ^ (t : ℂ) *
        ((-1 : ℂ) ^ n * (Real.neumannFactor n : ℂ) * (Real.cos ((n : ℝ) * ψ) : ℂ) /
          (ascPochhammer ℂ n).eval ((t : ℂ) + 1) *
          Complex.assocLegendreFirst (t : ℂ) (n : ℂ) (Real.coth η : ℂ)) := by
    ext t
    have h1 := Complex.ofReal_cpow hsh.le t
    have h2 : (((ascPochhammer ℝ n).eval (t + 1) : ℝ) : ℂ) =
        (ascPochhammer ℂ n).eval ((t : ℂ) + 1) := by
      rw [ascPochhammer_ofReal_eq, Complex.ofReal_add, Complex.ofReal_one]
    have h3 : (Real.assocLegendreFirst t (n : ℝ) (Real.coth η) : ℂ) =
        Complex.assocLegendreFirst (t : ℂ) (n : ℂ) (Real.coth η : ℂ) := by
      simpa only [Complex.ofReal_natCast] using Real.ofReal_assocLegendreFirst t (n : ℝ) hcoth
    rw [Complex.ofReal_mul, h1, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, h2, h3]
  rw [heq] at hrC
  exact hrC.unique hcR

/-- Full limit-derivative Fourier cosine expansion of
`(cosh η - cos ψ) ^ p * log (cosh η - cos ψ)` for `p : ℕ`, `0 < η`, and `ψ : ℝ`. -/
theorem hasSum_limitDeriv_cosh_sub_cos_pow_log (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ limitDerivCoeff p n η * Real.cos ((n : ℝ) * ψ))
      ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ)) := by
  have hν : ∀ k : ℕ, (p : ℂ) ≠ -((k + 1 : ℕ) : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.natCast_re, Complex.neg_re] at hre
    push_cast at hre
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) k]
  have hC := Complex.hasSum_re (Complex.hasSum_deriv_cosh_sub_cos_cpow_degree hν hη ψ)
  have hpos : 0 < Real.cosh η - Real.cos ψ := Real.cosh_sub_cos_pos hη ψ
  have hrhs : (((Real.cosh η - Real.cos ψ : ℝ) : ℂ) ^ (p : ℂ) *
      (Real.log (Real.cosh η - Real.cos ψ) : ℂ)).re =
      (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) := by
    rw [← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hpos.le, Real.rpow_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hrhs] at hC
  refine hC.congr_fun fun n ↦ ?_
  rw [← ofReal_deriv_cohlDominici_term p n hη ψ, Complex.ofReal_re]
  have hpull :
      (fun t : ℝ ↦ (Real.sinh η) ^ t *
          ((-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) /
            (ascPochhammer ℝ n).eval (t + 1) *
            Real.assocLegendreFirst t (n : ℝ) (Real.coth η))) =
        fun t : ℝ ↦ Real.cos ((n : ℝ) * ψ) *
          ((Real.sinh η) ^ t * ((-1 : ℝ) ^ n * Real.neumannFactor n /
            (ascPochhammer ℝ n).eval (t + 1) *
            Real.assocLegendreFirst t (n : ℝ) (Real.coth η))) := by
    ext t; ring
  rw [hpull, deriv_const_mul_field']
  dsimp only
  rw [deriv_cohlDominici_coeff_eq_limitDerivCoeff p n hη, mul_comm]

/-- Residual limit-derivative Fourier cosine expansion (after separating the
`(η - log 2) * (cosh η - cos ψ) ^ p` term). -/
theorem hasSum_limitDerivResidual (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ limitDerivResidualCoeff p n η * Real.cos ((n : ℝ) * ψ))
      ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) -
        (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p) := by
  let a : ℕ → ℝ := fun n ↦
    if n ≤ p then
      (η - Real.log 2) * (Real.sinh η) ^ p *
        ((-1 : ℝ) ^ n * Real.neumannFactor n * (p ! : ℝ) / ((p + n)! : ℝ)) *
        Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) * Real.cos ((n : ℝ) * ψ)
    else 0
  have ha_sum : HasSum a ((η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p) := by
    have hfin : (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p = ∑ n ∈ range (p + 1), a n := by
      rw [Real.cosh_sub_cos_pow p hη ψ, mul_sum, mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_
      have hnp : n ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hn)
      simp only [a, hnp, ↓reduceIte]
      calc (η - Real.log 2) * ((Real.sinh η) ^ p *
            (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) *
              ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
              Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η)))
          = (η - Real.log 2) * (Real.sinh η) ^ p *
              (Real.neumannFactor n *
                (((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ)) / ((p + n)! : ℝ))) *
              Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) * Real.cos ((n : ℝ) * ψ) := by
            ring
        _ = _ := by rw [ascPochhammer_neg_natCast_mul_add p n hnp]; ring
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp [a, Nat.not_le.mpr (not_lt.mp (mt mem_range.mpr hn))]
  refine ((hasSum_limitDeriv_cosh_sub_cos_pow_log p hη ψ).sub ha_sum).congr_fun fun n ↦ ?_
  by_cases hnp : n ≤ p
  · simp [a, hnp]; ring
  · simp [a, limitDerivCoeff_of_lt (Nat.lt_of_not_le hnp), hnp]

/-- **Section 4 Limit-Derivative Fourier Expansion (Eq. (29))**:
explicit decomposition of `(cosh η - cos ψ) ^ p * log (cosh η - cos ψ)` into the
`(η - log 2) * (cosh η - cos ψ) ^ p` term, three finite `0 ≤ n ≤ p` sums involving digamma and
associated Legendre functions, and the infinite `n ≥ p + 1` series (`m = n - p - 1`). -/
theorem limit_derivative_log_fourier (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) =
      (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p +
        (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ Finset.range (p + 1),
          (-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) / ((p + n)! : ℝ) *
            (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
              Real.digamma (p + 1 - n)) *
            Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) +
        (-1 : ℝ) ^ p * (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ Finset.range p,
          Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) / ((p + n)! : ℝ) *
            ∑ k ∈ Finset.range (p - n),
              (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
                (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
                (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
                Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η) +
        2 * (-1 : ℝ) ^ p * (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * ψ) / ((p - n)! : ℝ) *
            ∑ k ∈ Finset.range n,
              (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
                Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η) +
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
          Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) * (m ! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-((m + p + 1 : ℕ) : ℝ)) (Real.coth η) := by
  have hs := hasSum_limitDerivResidual p hη ψ
  have htsum := hs.tsum_eq.symm
  rw [← hs.summable.sum_add_tsum_nat_add (p + 1)] at htsum
  set T1 : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) /
    ((p + n)! : ℝ) *
    (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) - Real.digamma (p + 1 - n)) *
    Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η)
  set T2 : ℕ → ℝ := fun n ↦ Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) / ((p + n)! : ℝ) *
    ∑ k ∈ range (p - n), (-1 : ℝ) ^ k * (2 * (n : ℝ) + 2 * k + 1) *
      (1 + (k ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + k)! : ℝ) * ((p - n)! : ℝ))) /
      (((p : ℝ) - n - k) * ((p : ℝ) + n + k + 1)) *
      Real.assocLegendreFirst ((n + k : ℕ) : ℝ) (n : ℝ) (Real.coth η)
  set T3 : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * ψ) / ((p - n)! : ℝ) *
    ∑ k ∈ range n, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / (((p : ℝ) - k) * ((p : ℝ) + k + 1)) *
      Real.assocLegendreFirst (k : ℝ) (-(n : ℝ)) (Real.coth η)
  have hsplit : ∑ n ∈ range (p + 1), limitDerivResidualCoeff p n η * Real.cos ((n : ℝ) * ψ) =
      (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ range (p + 1), T1 n +
      (-1 : ℝ) ^ p * (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ range (p + 1), T2 n +
      2 * (-1 : ℝ) ^ p * (p ! : ℝ) * (Real.sinh η) ^ p * ∑ n ∈ range (p + 1), T3 n := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [limitDerivResidualCoeff_of_le (Nat.lt_succ_iff.mp (mem_range.mp hn))]
    dsimp only [T1, T2, T3]; ring
  have hT2 : ∑ n ∈ range (p + 1), T2 n = ∑ n ∈ range p, T2 n := by
    rw [sum_range_succ]; simp [T2]
  have hT3 : ∑ n ∈ range (p + 1), T3 n = ∑ n ∈ Icc 1 p, T3 n := by
    rw [sum_range_succ']
    simp only [T3, range_zero, sum_empty, mul_zero, add_zero]
    refine sum_bij (fun n _ ↦ n + 1) (fun n hn ↦ mem_Icc.mpr ⟨by omega, by
      have := mem_range.mp hn; omega⟩) (fun _ _ _ _ h ↦ by omega) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
  have htail :
      ∑' m : ℕ, limitDerivResidualCoeff p (m + (p + 1)) η *
          Real.cos (((m + (p + 1) : ℕ) : ℝ) * ψ) =
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
          Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) * (m ! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-((m + p + 1 : ℕ) : ℝ)) (Real.coth η) := by
    refine tsum_congr fun m ↦ ?_
    rw [limitDerivResidualCoeff_of_lt (by omega : p < m + (p + 1)),
      show m + (p + 1) - p - 1 = m by omega, show m + (p + 1) = m + p + 1 by omega]; ring
  rw [hsplit, hT2, hT3, htail] at htsum
  linarith

private lemma coth_add_one_div_sub_one {η : ℝ} (hη : 0 < η) :
    (Real.coth η + 1) / (Real.coth η - 1) = Real.exp η ^ 2 := by
  have hsh : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  have hsub : Real.cosh η - Real.sinh η ≠ 0 := by
    rw [Real.cosh_sub_sinh]; exact (Real.exp_pos (-η)).ne'
  rw [Real.coth_def]; field_simp [hsh, hsub]
  rw [Real.cosh_add_sinh, Real.cosh_sub_sinh, sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- Strict positivity of `Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η)` for all
`p, n : ℕ` and `0 < η`, proved via Euler's hypergeometric transformation. -/
theorem assocLegendreFirst_natCast_neg_natCast_coth_pos (p n : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) := by
  have hcoth : 1 < Real.coth η := Real.one_lt_coth_of_pos hη
  let r : ℝ := Real.exp (-η)
  have hr_pos : 0 < r := Real.exp_pos (-η)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hx_lt : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr_pos.le hr_lt (by norm_num)
  have heuler := Real.ordinaryHypergeometric_euler_transform
    (-(p : ℝ)) (-(p : ℝ) + n) (c := (n : ℝ) + 1) (fun k ↦ by positivity) hx_lt
  have heuler_simp :
      ordinaryHypergeometric (-(p : ℝ)) (-(p : ℝ) + n) ((n : ℝ) + 1) (r ^ 2) =
        (1 - r ^ 2) ^ (2 * (p : ℝ) + 1) *
          ordinaryHypergeometric ((n : ℝ) + p + 1) ((p : ℝ) + 1) ((n : ℝ) + 1) (r ^ 2) := by
    convert heuler using 2 <;> ring
  have hcoth1 : ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) = r ^ n := by
    rw [coth_add_one_div_sub_one hη, ← Real.rpow_natCast (Real.exp η) 2,
      ← Real.rpow_mul (Real.exp_pos η).le]
    push_cast
    rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg (Real.exp_pos η).le,
      Real.rpow_natCast, ← inv_pow, ← Real.exp_neg]
  have hcoth3 : (Real.coth η - 1) / (Real.coth η + 1) = r ^ 2 := by
    dsimp only [r]
    rw [Real.exp_neg, inv_pow, ← coth_add_one_div_sub_one hη, inv_div]
  have hP_hg : Real.assocLegendreFirst (p : ℝ) (-(n : ℝ)) (Real.coth η) =
      r ^ n * ((Real.coth η + 1) / 2) ^ (p : ℝ) * (n ! : ℝ)⁻¹ *
        ordinaryHypergeometric (-(p : ℝ)) (-(p : ℝ) + n) ((n : ℝ) + 1) (r ^ 2) := by
    have hhg := (hasSum_ordinaryHypergeometric (-(p : ℝ)) (-(p : ℝ) + n) ((n : ℝ) + 1)
      (z := r ^ 2) (by simpa [Real.norm_eq_abs] using hx_lt)).mul_left
      (r ^ n * ((Real.coth η + 1) / 2) ^ (p : ℝ) * (n ! : ℝ)⁻¹)
    refine (Real.hasSum_assocLegendreFirst (p : ℝ) (-(n : ℝ)) hcoth).unique
      (hhg.congr_fun fun m ↦ ?_)
    rw [hcoth1, hcoth3,
      show 1 - -(n : ℝ) + (m : ℝ) = ((n + m : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, ← ascPochhammer_natCast_succ_mul_factorial n m, sub_neg_eq_add]
    dsimp [ordinaryHypergeometricCoefficient]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hp_ne : (ascPochhammer ℝ m).eval ((n : ℝ) + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos m (by positivity)).ne'
    field_simp [hn_ne, hm_ne, hp_ne]
  have hhg_pos :
      0 < ordinaryHypergeometric ((n : ℝ) + p + 1) ((p : ℝ) + 1) ((n : ℝ) + 1) (r ^ 2) := by
    have hs := hasSum_ordinaryHypergeometric ((n : ℝ) + p + 1) ((p : ℝ) + 1) ((n : ℝ) + 1)
      (z := r ^ 2) (by simpa [Real.norm_eq_abs] using hx_lt)
    have h0 : 0 < ordinaryHypergeometricCoefficient ((n : ℝ) + p + 1) ((p : ℝ) + 1)
        ((n : ℝ) + 1) 0 * (r ^ 2) ^ 0 := by simp [ordinaryHypergeometricCoefficient]
    refine lt_of_lt_of_le h0 ((hs.summable.le_tsum 0 fun m _ ↦ ?_).trans_eq hs.tsum_eq)
    dsimp [ordinaryHypergeometricCoefficient]
    have hp1 := ascPochhammer_eval_pos_of_pos m (a := (n : ℝ) + p + 1) (by positivity)
    have hp2 := ascPochhammer_eval_pos_of_pos m (a := (p : ℝ) + 1) (by positivity)
    have hp3 := ascPochhammer_eval_pos_of_pos m (a := (n : ℝ) + 1) (by positivity)
    positivity
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by norm_num); linarith
  have hcoth2_pos : 0 < (Real.coth η + 1) / 2 := by linarith
  rw [hP_hg, heuler_simp]
  positivity

/-- Absolute summability of the residual limit-derivative cosine coefficient sequence. -/
theorem summable_abs_limitDerivResidualCoeff (p : ℕ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ |limitDerivResidualCoeff p n η|) := by
  have hs0 : Summable (fun n : ℕ ↦ limitDerivResidualCoeff p n η) := by
    simpa only [mul_zero, Real.cos_zero, mul_one] using
      (hasSum_limitDerivResidual p hη 0).summable
  have hs_abs_tail : Summable (fun m : ℕ ↦ |limitDerivResidualCoeff p (m + (p + 1)) η|) := by
    refine (((summable_nat_add_iff (p + 1)).mpr hs0).mul_left ((-1 : ℝ) ^ (p + 1))).congr
      fun m ↦ ?_
    rw [limitDerivResidualCoeff_of_lt (by omega : p < m + (p + 1))]
    have hP_pos := assocLegendreFirst_natCast_neg_natCast_coth_pos p (m + (p + 1)) hη
    have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
    have hsq : (-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (p + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    set C := 2 * (p ! : ℝ) * (Real.sinh η) ^ p * ((m + (p + 1) - p - 1)! : ℝ) *
      Real.assocLegendreFirst (p : ℝ) (-((m + (p + 1) : ℕ) : ℝ)) (Real.coth η)
    have hC : 0 ≤ C := by positivity
    calc (-1 : ℝ) ^ (p + 1) * (2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (Real.sinh η) ^ p *
          ((m + (p + 1) - p - 1)! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-((m + (p + 1) : ℕ) : ℝ)) (Real.coth η))
        = ((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (p + 1)) * C := by dsimp [C]; ring
      _ = |(-1 : ℝ) ^ (p + 1) * C| := by
          rw [hsq, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg hC]
      _ = _ := by congr 1; dsimp [C]; ring
  exact (summable_nat_add_iff (p + 1)).mp hs_abs_tail

/-- Absolute summability of the full limit-derivative cosine coefficient sequence. -/
theorem summable_abs_limitDerivCoeff (p : ℕ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ |limitDerivCoeff p n η|) := by
  have htail := (summable_nat_add_iff (p + 1)).mpr (summable_abs_limitDerivResidualCoeff p hη)
  refine (summable_nat_add_iff (p + 1)).mp (htail.congr fun m ↦ ?_)
  rw [limitDerivCoeff_of_lt (by omega)]

end Papers.arxiv_1202_1811

end

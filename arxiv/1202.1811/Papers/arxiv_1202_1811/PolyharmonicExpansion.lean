module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1202_1811.Prelude
public import Papers.arxiv_1202_1811.AlgebraicApproach
public import Papers.arxiv_1202_1811.LimitDerivativeApproach
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Recurrence
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Azimuthal Fourier Expansions for a Logarithmic Polyharmonic Fundamental Solution

This module formalizes the final section (*"Fourier expansion for a logarithmic fundamental
solution of the polyharmonic equation"*) of Howard S. Cohl's paper (`arXiv:1202.1811v1`), working
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_1202_1811`.

## Main declarations

* Hyperbolic-toroidal coordinate bridge for $\eta = \mathrm{arcosh}\,\chi$ ($\chi > 1$):
  `arcosh_pos_of_one_lt`, `sinh_arcosh_eq_sqrt`, `sinh_arcosh_pow`, `coth_arcosh`, `exp_arcosh`,
  `exp_neg_arcosh`, `exp_int_mul_arcosh`, `exp_neg_nat_mul_arcosh`.
* Full azimuthal Fourier cosine expansion of $\mathfrak{l}_k^d(x, x')$ and $\mathcal{G}_k^d(x, x')$
  via the limit-derivative approach: `logFundSolPowModeCoeff`, `logFundSolLimitDerivCoeff`,
  `summable_abs_logFundSolLimitDerivCoeff`, `hasSum_logFundSol_fourier_limitDeriv`,
  `logFundSol_fourier_limitDeriv`, and `polyharmonicFundamental_fourier_limitDeriv` (with
  $-2\beta_{p,d}$ and $(-1)^p$ on the finite $0 \le n \le p - 1$ double sum).
* Full azimuthal Fourier cosine expansion of $\mathfrak{l}_k^d(x, x')$ and $\mathcal{G}_k^d(x, x')$
  via the algebraic approach: `logFundSolAlgebraicCoeff`, `summable_abs_logFundSolAlgebraicCoeff`,
  `hasSum_logFundSol_fourier_algebraic`, `logFundSolAlgebraicCoeff_eq_limitDerivCoeff`,
  `logFundSol_fourier_algebraic`, and `polyharmonicFundamental_fourier_algebraic`.
* Intrinsic axisymmetric ($n = 0$ azimuthal mean) component over $[0, 2\pi]$:
  `integral_cos_nat_mul_two_pi`, `azimuthalMean_eq_zero_mode`, `axisymmetricLogFundSol`,
  `axisymmetricLogFundSol_ref_angle_invariant`, `axisymmetricLogFundSol_limitDeriv`,
  `axisymmetricLogFundSol_algebraic`, `axisymmetricPolyharmonicFundamental`,
  `axisymmetricPolyharmonicFundamental_limitDeriv`, and
  `axisymmetricPolyharmonicFundamental_algebraic`.
* Concrete evaluations, errata counterexamples, and higher-dimensional joint non-vacuity:
  `axisymmetricLogFundSol_two_two_example`,
  `axisymmetricLogFundSol_missing_two_beta_counterexample`,
  `axisymmetricLogFundSol_missing_sign_counterexample`, and
  `polyharmonicExpansion_dim_four_nonvacuity`.
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Finset MeasureTheory Polynomial

local notation:10000 n "!" => Nat.factorial n

/-! ### 1. Coordinate Bridge Lemmas for $\eta = \mathrm{arcosh}\,\chi$ ($\chi > 1$) -/

/-- For $\chi > 1$, the toroidal-hyperbolic parameter $\eta = \mathrm{arcosh}\,\chi$ is strictly
positive. -/
theorem arcosh_pos_of_one_lt {χ : ℝ} (hχ : 1 < χ) : 0 < Real.arcosh χ :=
  Real.arcosh_pos hχ

/-- Hyperbolic sine of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$\sinh(\mathrm{arcosh}\,\chi) = \sqrt{\chi^2 - 1}$. -/
theorem sinh_arcosh_eq_sqrt {χ : ℝ} (hχ : 1 < χ) :
    Real.sinh (Real.arcosh χ) = Real.sqrt (χ ^ 2 - 1) :=
  Real.sinh_arcosh hχ.le

/-- Integer power of $\sinh(\mathrm{arcosh}\,\chi)$ in fractional-power form for $\chi > 1$:
$(\sinh(\mathrm{arcosh}\,\chi))^p = (\chi^2 - 1)^{p / 2}$. -/
theorem sinh_arcosh_pow (p : ℕ) {χ : ℝ} (hχ : 1 < χ) :
    (Real.sinh (Real.arcosh χ)) ^ p = (χ ^ 2 - 1) ^ ((p : ℝ) / 2) := by
  have hpos : 0 ≤ χ ^ 2 - 1 := by nlinarith
  rw [sinh_arcosh_eq_sqrt hχ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; ring

/-- Hyperbolic cotangent of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$\coth(\mathrm{arcosh}\,\chi) = \chi / \sqrt{\chi^2 - 1}$. -/
theorem coth_arcosh {χ : ℝ} (hχ : 1 < χ) :
    Real.coth (Real.arcosh χ) = χ / Real.sqrt (χ ^ 2 - 1) := by
  rw [Real.coth_def, Real.cosh_arcosh hχ.le, sinh_arcosh_eq_sqrt hχ]

/-- Exponential of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$e^{\mathrm{arcosh}\,\chi} = \chi + \sqrt{\chi^2 - 1}$. -/
theorem exp_arcosh {χ : ℝ} (hχ : 1 < χ) :
    Real.exp (Real.arcosh χ) = χ + Real.sqrt (χ ^ 2 - 1) :=
  Real.exp_arcosh hχ.le

/-- Negative exponential of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$e^{-\mathrm{arcosh}\,\chi} = \chi - \sqrt{\chi^2 - 1}$. -/
theorem exp_neg_arcosh {χ : ℝ} (hχ : 1 < χ) :
    Real.exp (-Real.arcosh χ) = χ - Real.sqrt (χ ^ 2 - 1) := by
  rw [exp_neg_eq_cosh_sub_sqrt (arcosh_pos_of_one_lt hχ), Real.cosh_arcosh hχ.le]

/-- Integer-multiple exponential of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$e^{j\,\mathrm{arcosh}\,\chi} = (\chi + \sqrt{\chi^2 - 1})^j$. -/
theorem exp_int_mul_arcosh (j : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    Real.exp ((j : ℝ) * Real.arcosh χ) = (χ + Real.sqrt (χ ^ 2 - 1)) ^ j := by
  rw [mul_comm, Real.exp_mul, exp_arcosh hχ, Real.rpow_intCast]

/-- Negative natural-multiple exponential of $\mathrm{arcosh}\,\chi$ for $\chi > 1$:
$e^{-n\,\mathrm{arcosh}\,\chi} = (\chi - \sqrt{\chi^2 - 1})^n$. -/
theorem exp_neg_nat_mul_arcosh (n : ℕ) {χ : ℝ} (hχ : 1 < χ) :
    Real.exp (-(n : ℝ) * Real.arcosh χ) = (χ - Real.sqrt (χ ^ 2 - 1)) ^ n := by
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul, exp_neg_arcosh hχ]

private lemma radial_log_beta_combine (p d : ℕ) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (η : ℝ) :
    ((1 / 2 : ℝ) * Real.log (2 * R * R') - Real.polyharmonicBeta p d) +
        (1 / 2 : ℝ) * (η - Real.log 2) =
      (1 / 2 : ℝ) * (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) := by
  have hlog : Real.log (2 * R * R') = Real.log 2 + Real.log (R * R') := by
    rw [mul_assoc, Real.log_mul two_ne_zero (mul_pos hR hR').ne']
  rw [hlog]; ring

/-! ### 2. Full Azimuthal Fourier Expansion via the Limit-Derivative Approach -/

/-- Low-mode ($0 \le n \le k - d / 2$) azimuthal Fourier cosine coefficient contributed by the
polynomial power term in $\mathfrak{l}_k^d(x, x')$, common to both the limit-derivative and
algebraic expansions. -/
def logFundSolPowModeCoeff (d k n : ℕ) (R R' χ : ℝ) : ℝ :=
  let p := k - d / 2
  if n ≤ p then
    (1 / 2 : ℝ) * (2 * R * R') ^ p *
      (Real.log (R * R') + Real.arcosh χ - 2 * Real.polyharmonicBeta p d) *
      (χ ^ 2 - 1) ^ ((p : ℝ) / 2) * Real.neumannFactor n *
      ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
      Real.assocLegendreFirst (p : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1))
  else 0

/-- Definitional formula for `logFundSolPowModeCoeff`. -/
theorem logFundSolPowModeCoeff_def (d k n : ℕ) (R R' χ : ℝ) :
    logFundSolPowModeCoeff d k n R R' χ =
      let p := k - d / 2
      if n ≤ p then
        (1 / 2 : ℝ) * (2 * R * R') ^ p *
          (Real.log (R * R') + Real.arcosh χ - 2 * Real.polyharmonicBeta p d) *
          (χ ^ 2 - 1) ^ ((p : ℝ) / 2) * Real.neumannFactor n *
          ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
          Real.assocLegendreFirst (p : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1))
      else 0 := by
  rw [logFundSolPowModeCoeff]

/-- Low-mode branch `n ≤ k - d / 2` of `logFundSolPowModeCoeff`. -/
@[simp, grind =]
theorem logFundSolPowModeCoeff_of_le {d k n : ℕ} (hnp : n ≤ k - d / 2) (R R' χ : ℝ) :
    logFundSolPowModeCoeff d k n R R' χ =
      (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
        (Real.log (R * R') + Real.arcosh χ - 2 * Real.polyharmonicBeta (k - d / 2) d) *
        (χ ^ 2 - 1) ^ (((k - d / 2 : ℕ) : ℝ) / 2) * Real.neumannFactor n *
        ((ascPochhammer ℝ n).eval (-((k - d / 2 : ℕ) : ℝ)) *
          ((k - d / 2 - n)! : ℝ) / ((k - d / 2 + n)! : ℝ)) *
        Real.assocLegendreFirst ((k - d / 2 : ℕ) : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1)) := by
  simp [logFundSolPowModeCoeff_def, hnp]

/-- Tail-mode branch `k - d / 2 < n` of `logFundSolPowModeCoeff`. -/
@[simp, grind =]
theorem logFundSolPowModeCoeff_of_lt {d k n : ℕ} (hpn : k - d / 2 < n) (R R' χ : ℝ) :
    logFundSolPowModeCoeff d k n R R' χ = 0 := by
  simp [logFundSolPowModeCoeff_def, Nat.not_le.mpr hpn]

/-- Zero-mode evaluation of `logFundSolPowModeCoeff`. -/
theorem logFundSolPowModeCoeff_zero (d k : ℕ) (R R' χ : ℝ) :
    logFundSolPowModeCoeff d k 0 R R' χ =
      let p := k - d / 2
      (1 / 2 : ℝ) * (2 * R * R') ^ p *
        (Real.log (R * R') + Real.arcosh χ - 2 * Real.polyharmonicBeta p d) *
        (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
        Real.assocLegendreFirst (p : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) := by
  rw [logFundSolPowModeCoeff_of_le (Nat.zero_le _)]
  have hp_ne : ((k - d / 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - d / 2).factorial_ne_zero
  simp only [Real.neumannFactor_zero, Nat.sub_zero, Nat.add_zero, Nat.cast_zero,
    ascPochhammer_zero, Polynomial.eval_one, one_mul, div_self hp_ne, mul_one]

/-- Azimuthal Fourier cosine coefficient of $\mathfrak{l}_k^d(x, x')$ at mode $n \in \mathbb{N}$
obtained via the limit-derivative approach, for $p = k - d / 2$ and $\chi > 1$. -/
def logFundSolLimitDerivCoeff (d k n : ℕ) (R R' χ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
      limitDerivResidualCoeff (k - d / 2) n (Real.arcosh χ) +
    logFundSolPowModeCoeff d k n R R' χ

/-- Definitional formula for `logFundSolLimitDerivCoeff`. -/
theorem logFundSolLimitDerivCoeff_def (d k n : ℕ) (R R' χ : ℝ) :
    logFundSolLimitDerivCoeff d k n R R' χ =
      (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
          limitDerivResidualCoeff (k - d / 2) n (Real.arcosh χ) +
        logFundSolPowModeCoeff d k n R R' χ := by
  rw [logFundSolLimitDerivCoeff]

/-- Tail-mode branch `k - d / 2 < n` of `logFundSolLimitDerivCoeff`. -/
@[simp, grind =]
theorem logFundSolLimitDerivCoeff_of_lt {d k n : ℕ} (hpn : k - d / 2 < n) (R R' χ : ℝ) :
    logFundSolLimitDerivCoeff d k n R R' χ =
      (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
        limitDerivResidualCoeff (k - d / 2) n (Real.arcosh χ) := by
  simp [logFundSolLimitDerivCoeff_def, hpn]

/-- Absolute summability of the azimuthal Fourier coefficients `logFundSolLimitDerivCoeff` for
$\chi > 1$. -/
theorem summable_abs_logFundSolLimitDerivCoeff (d k : ℕ) (R R' : ℝ) {χ : ℝ} (hχ : 1 < χ) :
    Summable (fun n : ℕ ↦ |logFundSolLimitDerivCoeff d k n R R' χ|) := by
  let p := k - d / 2
  have hη : 0 < Real.arcosh χ := arcosh_pos_of_one_lt hχ
  have htail : Summable (fun m : ℕ ↦
      |(1 / 2 : ℝ) * (2 * R * R') ^ p| *
        |limitDerivResidualCoeff p (m + (p + 1)) (Real.arcosh χ)|) :=
    ((summable_nat_add_iff (p + 1)).mpr (summable_abs_limitDerivResidualCoeff p hη)).mul_left _
  refine (summable_nat_add_iff (p + 1)).mp (htail.congr fun m ↦ ?_)
  rw [logFundSolLimitDerivCoeff_of_lt (by omega)]; simp only [abs_mul, p]

private lemma hasSum_logFundSol_of_residual {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ)
    {z z' : Fin (d - 2) → ℝ} (hχ : 1 < toroidalChiRot (d := d) R R' z z') (res : ℕ → ℝ)
    (hres : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
        res n * Real.cos ((n : ℝ) * (φ - φ')))
      ((1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
        ((toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (k - d / 2) *
            Real.log (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) -
          (Real.arcosh (toroidalChiRot (d := d) R R' z z') - Real.log 2) *
            (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (k - d / 2)))) :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    HasSum (fun n : ℕ ↦
      ((1 / 2 : ℝ) * (2 * R * R') ^ p * res n + logFundSolPowModeCoeff d k n R R' χ) *
        Real.cos ((n : ℝ) * (φ - φ')))
      (logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  intro p χ
  set η := Real.arcosh χ
  set ψ := φ - φ'
  let corr : ℕ → ℝ := fun n ↦ logFundSolPowModeCoeff d k n R R' χ * Real.cos ((n : ℝ) * ψ)
  have hcorr : HasSum corr ((1 / 2 : ℝ) * (2 * R * R') ^ p *
      (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) * (χ - Real.cos ψ) ^ p) := by
    have hfin : (1 / 2 : ℝ) * (2 * R * R') ^ p *
        (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) * (χ - Real.cos ψ) ^ p =
        ∑ n ∈ Finset.range (p + 1), corr n := by
      rw [Real.sub_cos_pow p hχ ψ, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [corr, logFundSolPowModeCoeff_of_le (Nat.lt_succ_iff.mp (mem_range.mp hn)), p, χ, η]
      ring
    rw [hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hlt : k - d / 2 < n := by rw [mem_range] at hn; omega
      simp [corr, hlt]
  have hsum := hres.add hcorr
  have hval : (1 / 2 : ℝ) * (2 * R * R') ^ p *
        ((χ - Real.cos ψ) ^ p * Real.log (χ - Real.cos ψ) -
          (η - Real.log 2) * (χ - Real.cos ψ) ^ p) +
      (1 / 2 : ℝ) * (2 * R * R') ^ p *
        (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) * (χ - Real.cos ψ) ^ p =
      logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') := by
    rw [logFundSol_rotInv hd heven hdk hR hR' φ φ' hχ]
    linear_combination -(2 * R * R') ^ p * (χ - Real.cos ψ) ^ p *
      radial_log_beta_combine p d hR hR' η
  rw [hval] at hsum
  exact hsum.congr_fun fun n ↦ by dsimp only [corr]; ring

/-- Convergent single-series azimuthal Fourier cosine expansion of $\mathfrak{l}_k^d(x, x')$ over
all modes $n \in \mathbb{N}$ via the limit-derivative approach. -/
theorem hasSum_logFundSol_fourier_limitDeriv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ)
    {z z' : Fin (d - 2) → ℝ} (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    HasSum (fun n : ℕ ↦ logFundSolLimitDerivCoeff d k n R R' χ * Real.cos ((n : ℝ) * (φ - φ')))
      (logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  intro χ
  have hres := (hasSum_limitDerivResidual (k - d / 2) (arcosh_pos_of_one_lt hχ) (φ - φ')).mul_left
    ((1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2))
  rw [Real.cosh_arcosh hχ.le] at hres
  exact (hasSum_logFundSol_of_residual hd heven hdk hR hR' φ φ' hχ
    (fun n ↦ limitDerivResidualCoeff (k - d / 2) n (Real.arcosh χ))
    (hres.congr_fun fun _ ↦ by ring)).congr_fun fun n ↦ by
      rw [logFundSolLimitDerivCoeff_def]

/-- **Full Azimuthal Fourier Expansion of $\mathfrak{l}_k^d(x, x')$ via the Limit-Derivative
Approach**: decomposes the unnormalized logarithmic polyharmonic fundamental solution in
rotationally-invariant coordinates into four finite sums over $0 \le n \le p$ ($p = k - d / 2$)
and the convergent tail series over $n \ge p + 1$, with the factor $-2\beta_{p,d}$ in the first
term and $(-1)^p$ on the third term. -/
theorem logFundSol_fourier_limitDeriv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hdk : d / 2 ≤ k)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (1 / 2 : ℝ) * (2 * R * R') ^ p *
          (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
          (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ n ∈ Finset.range (p + 1),
            Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) *
              ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
              Real.assocLegendreFirst (p : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1)) +
        (1 / 2 : ℝ) * (2 * R * R') ^ p * (p ! : ℝ) * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ n ∈ Finset.range (p + 1),
            (-1 : ℝ) ^ n * Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) / ((p + n)! : ℝ) *
              (2 * Real.digamma (2 * p + 1) - Real.digamma (p + 1 + n) -
                Real.digamma (p + 1 - n)) *
              Real.assocLegendreFirst (p : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1)) +
        (1 / 2 : ℝ) * (2 * R * R') ^ p * (-1 : ℝ) ^ p * (p ! : ℝ) *
          (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ n ∈ Finset.range p,
            Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) / ((p + n)! : ℝ) *
              ∑ j ∈ Finset.range (p - n),
                (-1 : ℝ) ^ j * (2 * (n : ℝ) + 2 * j + 1) *
                  (1 + (j ! : ℝ) * ((p + n)! : ℝ) / (((2 * n + j)! : ℝ) * ((p - n)! : ℝ))) /
                  (((p : ℝ) - n - j) * ((p : ℝ) + n + j + 1)) *
                  Real.assocLegendreFirst ((n + j : ℕ) : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * R * R') ^ p * (-1 : ℝ) ^ p * (p ! : ℝ) * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ n ∈ Finset.Icc 1 p,
            (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * (φ - φ')) / ((p - n)! : ℝ) *
              ∑ j ∈ Finset.range n,
                (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) / (((p : ℝ) - j) * ((p : ℝ) + j + 1)) *
                  Real.assocLegendreFirst (j : ℝ) (-(n : ℝ)) (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * R * R') ^ p * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑' m : ℕ,
            Real.cos (((p + 1 + m : ℕ) : ℝ) * (φ - φ')) * (m ! : ℝ) *
              Real.assocLegendreFirst (p : ℝ) (-((p + 1 + m : ℕ) : ℝ))
                (χ / Real.sqrt (χ ^ 2 - 1)) := by
  intro p χ η
  set ψ := φ - φ'
  have hη : 0 < η := arcosh_pos_of_one_lt hχ
  have hcosh : Real.cosh η = χ := Real.cosh_arcosh hχ.le
  have hsh : (Real.sinh η) ^ p = (χ ^ 2 - 1) ^ ((p : ℝ) / 2) := sinh_arcosh_pow p hχ
  have hcoth : Real.coth η = χ / Real.sqrt (χ ^ 2 - 1) := coth_arcosh hχ
  have hld := limit_derivative_log_fourier p hη ψ
  rw [hcosh, hsh, hcoth] at hld
  have htail :
      (∑' m : ℕ, 2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) * (m ! : ℝ) *
          Real.assocLegendreFirst (p : ℝ) (-((m + p + 1 : ℕ) : ℝ)) (χ / Real.sqrt (χ ^ 2 - 1))) =
        2 * (-1 : ℝ) ^ (p + 1) * (p ! : ℝ) * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑' m : ℕ, Real.cos (((p + 1 + m : ℕ) : ℝ) * ψ) * (m ! : ℝ) *
            Real.assocLegendreFirst (p : ℝ) (-((p + 1 + m : ℕ) : ℝ))
              (χ / Real.sqrt (χ ^ 2 - 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show m + p + 1 = p + 1 + m by omega]; ring
  rw [htail] at hld
  have hpow := Real.sub_cos_pow p hχ ψ
  have hcomb := radial_log_beta_combine p d hR hR' η
  rw [logFundSol_rotInv hd heven hdk hR hR' φ φ' hχ]
  linear_combination
    (2 * R * R') ^ p * (χ - Real.cos ψ) ^ p * hcomb +
      (1 / 2 : ℝ) * (2 * R * R') ^ p * hld +
      (1 / 2 : ℝ) * (2 * R * R') ^ p * (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
        hpow

/-- Azimuthal Fourier cosine expansion of the normalized polyharmonic fundamental solution
$\mathcal{G}_k^d(x, x')$ in rotationally-invariant coordinates via the limit-derivative
approach. -/
theorem polyharmonicFundamental_fourier_limitDeriv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ)
    {z z' : Fin (d - 2) → ℝ} (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (k + d / 2 + 1) /
          (((k - 1)! : ℝ) * ((k - d / 2)! : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
            Real.pi ^ ((d : ℝ) / 2)) *
          logFundSolLimitDerivCoeff d k n R R' χ * Real.cos ((n : ℝ) * (φ - φ')))
      (InnerProductSpace.polyharmonicFundamental d k
        (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  intro χ
  rw [polyharmonicFundamental_eq_const_mul_logFundSol heven hdk]
  exact ((hasSum_logFundSol_fourier_limitDeriv hd heven hdk hR hR' φ φ' hχ).mul_left _).congr_fun
    fun _ ↦ by ring

/-! ### 3. Full Azimuthal Fourier Expansion via the Algebraic Approach -/

/-- Azimuthal Fourier cosine coefficient of $\mathfrak{l}_k^d(x, x')$ at mode $n \in \mathbb{N}$
obtained via the algebraic approach (`frakP`), for $p = k - d / 2$ and $\chi > 1$. -/
def logFundSolAlgebraicCoeff (d k n : ℕ) (R R' χ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) * frakP n (k - d / 2) χ +
    logFundSolPowModeCoeff d k n R R' χ

/-- Definitional formula for `logFundSolAlgebraicCoeff`. -/
theorem logFundSolAlgebraicCoeff_def (d k n : ℕ) (R R' χ : ℝ) :
    logFundSolAlgebraicCoeff d k n R R' χ =
      (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) * frakP n (k - d / 2) χ +
        logFundSolPowModeCoeff d k n R R' χ := by
  rw [logFundSolAlgebraicCoeff]

/-- Tail-mode branch `k - d / 2 < n` of `logFundSolAlgebraicCoeff`. -/
@[simp, grind =]
theorem logFundSolAlgebraicCoeff_of_lt {d k n : ℕ} (hpn : k - d / 2 < n) (R R' χ : ℝ) :
    logFundSolAlgebraicCoeff d k n R R' χ =
      (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) * frakP n (k - d / 2) χ := by
  simp [logFundSolAlgebraicCoeff_def, hpn]

/-- Absolute summability of the algebraic azimuthal Fourier coefficients
`logFundSolAlgebraicCoeff` for $\chi > 1$. -/
theorem summable_abs_logFundSolAlgebraicCoeff (d k : ℕ) (R R' : ℝ) {χ : ℝ} (hχ : 1 < χ) :
    Summable (fun n : ℕ ↦ |logFundSolAlgebraicCoeff d k n R R' χ|) := by
  let p := k - d / 2
  have hη : 0 < Real.arcosh χ := arcosh_pos_of_one_lt hχ
  have hP : Summable (fun n : ℕ ↦ |frakP n p χ|) := by
    simpa only [Real.cosh_arcosh hχ.le] using summable_abs_frakP p hη
  have htail : Summable (fun m : ℕ ↦
      |(1 / 2 : ℝ) * (2 * R * R') ^ p| * |frakP (m + (p + 1)) p χ|) :=
    ((summable_nat_add_iff (p + 1)).mpr hP).mul_left _
  refine (summable_nat_add_iff (p + 1)).mp (htail.congr fun m ↦ ?_)
  rw [logFundSolAlgebraicCoeff_of_lt (by omega)]; simp only [abs_mul, p]

/-- Convergent single-series azimuthal Fourier cosine expansion of $\mathfrak{l}_k^d(x, x')$ over
all modes $n \in \mathbb{N}$ via the algebraic approach. -/
theorem hasSum_logFundSol_fourier_algebraic {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ)
    {z z' : Fin (d - 2) → ℝ} (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    HasSum (fun n : ℕ ↦ logFundSolAlgebraicCoeff d k n R R' χ * Real.cos ((n : ℝ) * (φ - φ')))
      (logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  intro χ
  have hres := (hasSum_frakP_cosh_sub_cos_pow_log (k - d / 2) (arcosh_pos_of_one_lt hχ)
    (φ - φ')).mul_left ((1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2))
  rw [Real.cosh_arcosh hχ.le] at hres
  exact (hasSum_logFundSol_of_residual hd heven hdk hR hR' φ φ' hχ
    (fun n ↦ frakP n (k - d / 2) χ)
    (hres.congr_fun fun _ ↦ by ring)).congr_fun fun n ↦ by
      rw [logFundSolAlgebraicCoeff_def]

/-- Mode-by-mode agreement of the algebraic and limit-derivative azimuthal Fourier coefficients of
$\mathfrak{l}_k^d(x, x')$ across all modes $n \in \mathbb{N}$. -/
theorem logFundSolAlgebraicCoeff_eq_limitDerivCoeff {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') (n : ℕ) :
    let χ := toroidalChiRot (d := d) R R' z z'
    logFundSolAlgebraicCoeff d k n R R' χ = logFundSolLimitDerivCoeff d k n R R' χ := by
  intro χ
  refine Real.eq_of_hasSum_cos_mul
    (summable_abs_logFundSolAlgebraicCoeff d k R R' hχ)
    (summable_abs_logFundSolLimitDerivCoeff d k R R' hχ) (fun ψ ↦ ?_) n
  have ha := (hasSum_logFundSol_fourier_algebraic hd heven hdk hR hR' ψ 0 hχ).tsum_eq
  have hb := (hasSum_logFundSol_fourier_limitDeriv hd heven hdk hR hR' ψ 0 hχ).tsum_eq
  simp only [sub_zero] at ha hb
  exact ha.trans hb.symm

/-- **Full Azimuthal Fourier Expansion of $\mathfrak{l}_k^d(x, x')$ via the Algebraic Approach**:
decomposes the unnormalized logarithmic polyharmonic fundamental solution in rotationally-invariant
coordinates in terms of elementary radicals $\chi \pm \sqrt{\chi^2 - 1}$ and the logarithmic
polynomials $R_p^j(\chi)$, with the factor $-2\beta_{p,d}$ in the first term. -/
theorem logFundSol_fourier_algebraic {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hdk : d / 2 ≤ k)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (1 / 2 : ℝ) * (2 * R * R') ^ p *
          (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
          (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ n ∈ Finset.range (p + 1),
            Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) *
              ((ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ)) *
              Real.assocLegendreFirst (p : ℝ) (n : ℝ) (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * R * R') ^ p *
          ∑ n ∈ Finset.range (p + 1),
            Real.cos ((n : ℝ) * (φ - φ')) * (χ - Real.sqrt (χ ^ 2 - 1)) ^ n *
              ∑ j ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1),
                (-1 : ℝ) ^ (j + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ j *
                  (logPoly p j).eval χ / ((n : ℝ) - (j : ℝ)) -
        (2 * R * R') ^ p *
          ∑ n ∈ Finset.Icc 1 (p - 1),
            Real.cos ((n : ℝ) * (φ - φ')) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ n *
              ∑ j ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1),
                (-1 : ℝ) ^ (j + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ j *
                  (logPoly p j).eval χ / ((n : ℝ) + (j : ℝ)) +
        (2 * R * R') ^ p *
          ∑' m : ℕ,
            Real.cos (((p + 1 + m : ℕ) : ℝ) * (φ - φ')) *
              (χ - Real.sqrt (χ ^ 2 - 1)) ^ (p + 1 + m) *
              ∑ j ∈ Finset.Icc (-(p : ℤ)) p,
                (-1 : ℝ) ^ (j + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ j *
                  (logPoly p j).eval χ / (((p + 1 + m : ℕ) : ℝ) - (j : ℝ)) := by
  intro p χ η
  set ψ := φ - φ'
  have halg := algebraic_log_fourier_logPoly p (arcosh_pos_of_one_lt hχ) ψ
  rw [Real.cosh_arcosh hχ.le] at halg
  simp_rw [exp_neg_nat_mul_arcosh _ hχ, exp_int_mul_arcosh _ hχ, Real.exp_nat_mul,
    exp_arcosh hχ] at halg
  have htail :
      (∑' m : ℕ, 2 * Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) *
          (χ - Real.sqrt (χ ^ 2 - 1)) ^ (m + p + 1) *
          ∑ j ∈ Finset.Icc (-(p : ℤ)) p,
            (-1 : ℝ) ^ (j + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ j * (logPoly p j).eval χ /
              (((m + p + 1 : ℕ) : ℝ) - (j : ℝ))) =
        2 * ∑' m : ℕ, Real.cos (((p + 1 + m : ℕ) : ℝ) * ψ) *
          (χ - Real.sqrt (χ ^ 2 - 1)) ^ (p + 1 + m) *
          ∑ j ∈ Finset.Icc (-(p : ℤ)) p,
            (-1 : ℝ) ^ (j + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ j * (logPoly p j).eval χ /
              (((p + 1 + m : ℕ) : ℝ) - (j : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show m + p + 1 = p + 1 + m by omega]; ring
  rw [htail] at halg
  have hpow := Real.sub_cos_pow p hχ ψ
  have hcomb := radial_log_beta_combine p d hR hR' η
  rw [logFundSol_rotInv hd heven hdk hR hR' φ φ' hχ]
  linear_combination
    (2 * R * R') ^ p * (χ - Real.cos ψ) ^ p * hcomb +
      (1 / 2 : ℝ) * (2 * R * R') ^ p * halg +
      (1 / 2 : ℝ) * (2 * R * R') ^ p * (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
        hpow

/-- Azimuthal Fourier cosine expansion of the normalized polyharmonic fundamental solution
$\mathcal{G}_k^d(x, x')$ in rotationally-invariant coordinates via the algebraic approach. -/
theorem polyharmonicFundamental_fourier_algebraic {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ)
    {z z' : Fin (d - 2) → ℝ} (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (k + d / 2 + 1) /
          (((k - 1)! : ℝ) * ((k - d / 2)! : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
            Real.pi ^ ((d : ℝ) / 2)) *
          logFundSolAlgebraicCoeff d k n R R' χ * Real.cos ((n : ℝ) * (φ - φ')))
      (InnerProductSpace.polyharmonicFundamental d k
        (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  intro χ
  rw [polyharmonicFundamental_eq_const_mul_logFundSol heven hdk]
  exact ((hasSum_logFundSol_fourier_algebraic hd heven hdk hR hR' φ φ' hχ).mul_left _).congr_fun
    fun _ ↦ by ring

/-! ### 4. Intrinsic Axisymmetric Component ($n = 0$ Azimuthal Mean) -/

/-- Orthogonality of the cosine modes $\cos(n\psi)$ over a full period $[0, 2\pi]$:
$\int_0^{2\pi} \cos(n\psi)\,d\psi = 2\pi \delta_{n, 0}$. -/
theorem integral_cos_nat_mul_two_pi (n : ℕ) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * ψ)) =
      if n = 0 then 2 * Real.pi else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let F : ℝ → ℝ := fun ψ ↦ Real.sin ((n : ℝ) * ψ) / (n : ℝ)
    have hd : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos ((n : ℝ) * ψ)) ψ :=
      fun ψ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) ψ := by
          simpa using (hasDerivAt_id ψ).const_mul (n : ℝ)
        simpa [F, mul_div_cancel_right₀ _ hnR] using h1.sin.div_const (n : ℝ)
    have hint : IntervalIntegrable (fun ψ : ℝ ↦ Real.cos ((n : ℝ) * ψ)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    simp [F, hsin]

/-- Extracting the zero-mode coefficient of an absolutely convergent Fourier cosine series by
averaging over $[0, 2\pi]$. -/
theorem azimuthalMean_eq_zero_mode {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hc : Summable (fun n : ℕ ↦ |c n|))
    (hf : ∀ ψ : ℝ, HasSum (fun n : ℕ ↦ c n * Real.cos ((n : ℝ) * ψ)) (f ψ)) :
    (2 * Real.pi)⁻¹ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), f ψ) = c 0 := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hf_eq : f = fun ψ : ℝ ↦ ∑' n : ℕ, c n * Real.cos ((n : ℝ) * ψ) :=
    funext fun ψ ↦ (hf ψ).tsum_eq.symm
  have hint : ∀ n : ℕ, Integrable (fun ψ : ℝ ↦ c n * Real.cos ((n : ℝ) * ψ)) μ := fun n ↦
    ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi)).1
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ ψ, ‖c n * Real.cos ((n : ℝ) * ψ)‖ ∂μ) := by
    refine (hc.mul_left (2 * Real.pi)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hc_int : Integrable (fun _ : ℝ ↦ |c n|) μ :=
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)).1
    have hle_int : (∫ ψ, ‖c n * Real.cos ((n : ℝ) * ψ)‖ ∂μ) ≤ ∫ _ : ℝ, |c n| ∂μ :=
      integral_mono (hint n).norm hc_int fun ψ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hconst : (∫ _ : ℝ, |c n| ∂μ) = 2 * Real.pi * |c n| := by
      rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    exact hle_int.trans_eq hconst
  rw [hf_eq, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_norm]
  have hterm : ∀ n : ℕ, (∫ ψ, c n * Real.cos ((n : ℝ) * ψ) ∂μ) =
      if n = 0 then c 0 * (2 * Real.pi) else 0 := fun n ↦ by
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_two_pi]
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm, tsum_ite_eq]
  field_simp [Real.two_pi_pos.ne']

/-- Intrinsic axisymmetric ($n = 0$ azimuthal mean) component of the unnormalized logarithmic
polyharmonic fundamental solution $\mathfrak{l}_k^d$:
$$\left.\mathfrak{l}_k^d(x, x')\right|_{n = 0} :=
  \frac{1}{2\pi} \int_0^{2\pi} \mathfrak{l}_k^d\bigl(x(R, \psi, z),\, x'(R', 0, z')\bigr)\,d\psi.$$
-/
def axisymmetricLogFundSol {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' : ℝ)
    (z z' : Fin (d - 2) → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    logFundSol k (rotInvPoint hd R ψ z) (rotInvPoint hd R' 0 z')

/-- Definitional formula for `axisymmetricLogFundSol`. -/
theorem axisymmetricLogFundSol_def {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' : ℝ)
    (z z' : Fin (d - 2) → ℝ) :
    axisymmetricLogFundSol hd k R R' z z' =
      (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        logFundSol k (rotInvPoint hd R ψ z) (rotInvPoint hd R' 0 z') := by
  rw [axisymmetricLogFundSol]

private lemma rotInvPoint_periodic {d : ℕ} (hd : 2 ≤ d) (R : ℝ) (z : Fin (d - 2) → ℝ) :
    Function.Periodic (fun ψ ↦ rotInvPoint hd R ψ z) (2 * Real.pi) := fun ψ ↦ by
  ext i
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0; simp [Real.cos_add_two_pi]
  · by_cases h1 : i = ⟨1, by omega⟩
    · subst h1; simp [Real.sin_add_two_pi]
    · have hi : 2 ≤ i.1 := by
        have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hi1 : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
        omega
      simp [hi]

private lemma logFundSol_rotInvPoint_sub_angle {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' φ φ' : ℝ)
    (z z' : Fin (d - 2) → ℝ) :
    logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      logFundSol k (rotInvPoint hd R (φ - φ') z) (rotInvPoint hd R' 0 z') := by
  have hnorm : ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ =
      ‖rotInvPoint hd R (φ - φ') z - rotInvPoint hd R' 0 z'‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sub_sq_rotInvPoint_unexpanded, norm_sub_sq_rotInvPoint_unexpanded, sub_zero])
  have heq : (rotInvPoint hd R φ z = rotInvPoint hd R' φ' z') ↔
      (rotInvPoint hd R (φ - φ') z = rotInvPoint hd R' 0 z') := by
    rw [← sub_eq_zero, ← norm_eq_zero, hnorm, norm_eq_zero, sub_eq_zero]
  by_cases h : rotInvPoint hd R φ z = rotInvPoint hd R' φ' z'
  · rw [h, heq.mp h, logFundSol_self, logFundSol_self]
  · rw [logFundSol_of_ne k h, logFundSol_of_ne k (mt heq.mpr h), hnorm]

/-- Rotational invariance of the azimuthal mean of $\mathfrak{l}_k^d(x, x')$ with respect to an
arbitrary reference angle $\phi' \in \mathbb{R}$. -/
theorem axisymmetricLogFundSol_ref_angle_invariant {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' φ' : ℝ)
    (z z' : Fin (d - 2) → ℝ) :
    (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) =
      axisymmetricLogFundSol hd k R R' z z' := by
  rw [axisymmetricLogFundSol_def]
  congr 1
  let g : ℝ → ℝ := fun ψ ↦ logFundSol k (rotInvPoint hd R ψ z) (rotInvPoint hd R' 0 z')
  have hg : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
    have hper := rotInvPoint_periodic hd R z ψ
    dsimp only at hper
    dsimp only [g]
    rw [hper]
  have hcongr : (fun φ : ℝ ↦ logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) =
      fun φ : ℝ ↦ g (φ - φ') :=
    funext fun φ ↦ logFundSol_rotInvPoint_sub_angle hd k R R' φ φ' z z'
  rw [hcongr, intervalIntegral.integral_comp_sub_right g φ', zero_sub,
    show 2 * Real.pi - φ' = -φ' + 2 * Real.pi by ring, hg.intervalIntegral_add_eq (-φ') 0,
    zero_add]

/-- **Axisymmetric Component of $\mathfrak{l}_k^d(x, x')$ via the Limit-Derivative Approach**:
incorporates $-2\beta_{p,d}$ and $(-1)^p$ on the finite Legendre polynomial sum. -/
theorem axisymmetricLogFundSol_limitDeriv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    axisymmetricLogFundSol hd k R R' z z' =
      (1 / 2 : ℝ) * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d +
            2 * Real.digamma (2 * p + 1) - 2 * Real.digamma (p + 1)) *
          Real.assocLegendreFirst (p : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
        (-1 : ℝ) ^ p * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          ∑ j ∈ Finset.range p,
            (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) / (((p : ℝ) - j) * ((p : ℝ) + j + 1)) *
              Real.assocLegendreFirst (j : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) := by
  intro p χ η
  have hmean : axisymmetricLogFundSol hd k R R' z z' = logFundSolLimitDerivCoeff d k 0 R R' χ := by
    rw [axisymmetricLogFundSol_def]
    exact azimuthalMean_eq_zero_mode (summable_abs_logFundSolLimitDerivCoeff d k R R' hχ)
      fun ψ ↦ by
        simpa only [sub_zero] using hasSum_logFundSol_fourier_limitDeriv hd heven hdk hR hR' ψ 0 hχ
  rw [hmean, logFundSolLimitDerivCoeff_def, logFundSolPowModeCoeff_zero,
    limitDerivResidualCoeff_of_le (Nat.zero_le p), sinh_arcosh_pow p hχ, coth_arcosh hχ]
  dsimp only [p, χ, η]
  have hp_ne : ((k - d / 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - d / 2).factorial_ne_zero
  simp only [pow_zero, Real.neumannFactor_zero, Nat.sub_zero, Nat.cast_zero,
    one_mul, range_zero, sum_empty, mul_zero, add_zero, zero_add, sub_zero]
  set z0 := toroidalChiRot (d := d) R R' z z' /
    Real.sqrt (toroidalChiRot (d := d) R R' z z' ^ 2 - 1)
  have hsum :
      (∑ j ∈ Finset.range (k - d / 2),
          (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) *
            (1 + (j ! : ℝ) * ((k - d / 2)! : ℝ) / ((j ! : ℝ) * ((k - d / 2)! : ℝ))) /
            ((((k - d / 2 : ℕ) : ℝ) - (j : ℝ)) * (((k - d / 2 : ℕ) : ℝ) + (j : ℝ) + 1)) *
            Real.assocLegendreFirst (j : ℝ) 0 z0) =
        2 * ∑ j ∈ Finset.range (k - d / 2),
          (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) /
            ((((k - d / 2 : ℕ) : ℝ) - j) * (((k - d / 2 : ℕ) : ℝ) + j + 1)) *
            Real.assocLegendreFirst (j : ℝ) 0 z0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_self (mul_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero) hp_ne)]; ring
  rw [hsum]; field_simp [hp_ne]; ring

/-- **Axisymmetric Component of $\mathfrak{l}_k^d(x, x')$ via the Algebraic Approach**:
incorporates $-2\beta_{p,d}$ and expresses the residual finite sum directly in terms of
$(\chi - \sqrt{\chi^2 - 1})^j R_p^j(\chi) / j$. -/
theorem axisymmetricLogFundSol_algebraic {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    axisymmetricLogFundSol hd k R R' z z' =
      (1 / 2 : ℝ) * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
          (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
          Real.assocLegendreFirst (p : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * R * R') ^ p *
          ∑ j ∈ Finset.Icc 1 p,
            (-1 : ℝ) ^ (j + 1) * (χ - Real.sqrt (χ ^ 2 - 1)) ^ j *
              (logPoly p (j : ℤ)).eval χ / (j : ℝ) := by
  intro p χ η
  have hmean : axisymmetricLogFundSol hd k R R' z z' = logFundSolAlgebraicCoeff d k 0 R R' χ := by
    rw [axisymmetricLogFundSol_def]
    exact azimuthalMean_eq_zero_mode (summable_abs_logFundSolAlgebraicCoeff d k R R' hχ)
      fun ψ ↦ by
        simpa only [sub_zero] using hasSum_logFundSol_fourier_algebraic hd heven hdk hR hR' ψ 0 hχ
  rw [hmean, logFundSolAlgebraicCoeff_def, logFundSolPowModeCoeff_zero, frakP_zero_left, frakr_def]
  simp only [Int.cast_zero, zero_sub]
  have hbij :
      (∑ k_1 ∈ Finset.Icc (-(p : ℤ)) (-1),
          (-1 : ℝ) ^ (k_1 + 1) * (χ + Real.sqrt (χ ^ 2 - 1)) ^ k_1 *
            (logPoly p k_1).eval χ / -(k_1 : ℝ)) =
        ∑ j ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ (j + 1) * (χ - Real.sqrt (χ ^ 2 - 1)) ^ j *
            (logPoly p (j : ℤ)).eval χ / (j : ℝ) := by
    refine Finset.sum_bij (fun k_1 _ ↦ (-k_1).toNat)
      (fun k_1 hk ↦ by rw [mem_Icc] at hk ⊢; omega)
      (fun k_1 hk₁ k_2 hk₂ h ↦ by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨-(j : ℤ), by rw [mem_Icc] at hj ⊢; omega, by omega⟩)
      (fun k_1 hk ↦ ?_)
    rw [mem_Icc] at hk
    set j : ℕ := (-k_1).toNat
    have hk_eq : k_1 = -(j : ℤ) := by omega
    rw [hk_eq, logPoly_eval_neg]
    have hpow : (χ + Real.sqrt (χ ^ 2 - 1)) ^ (-(j : ℤ)) = (χ - Real.sqrt (χ ^ 2 - 1)) ^ j := by
      rw [← exp_int_mul_arcosh (-(j : ℤ)) hχ, Int.cast_neg, Int.cast_natCast,
        exp_neg_nat_mul_arcosh j hχ]
    have hsign : (-1 : ℝ) ^ (-(j : ℤ) + 1) = (-1 : ℝ) ^ (j + 1) := by
      have h1 : (-1 : ℝ) ^ (-(j : ℤ) + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [← zpow_natCast (-1 : ℝ) (j + 1), ← zpow_add₀ (by norm_num)]
        have hexp : -(j : ℤ) + 1 + ((j + 1 : ℕ) : ℤ) = 2 := by omega
        rw [hexp]; norm_num
      have h2 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨_, two_mul _⟩
      exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (h1.trans h2.symm)
    rw [hpow, hsign, Int.cast_neg, Int.cast_natCast, neg_neg]
  rw [hbij]; ring

/-- Intrinsic axisymmetric ($n = 0$ azimuthal mean) component of the normalized polyharmonic
fundamental solution $\mathcal{G}_k^d$ over $[0, 2\pi]$. -/
def axisymmetricPolyharmonicFundamental {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' : ℝ)
    (z z' : Fin (d - 2) → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
    InnerProductSpace.polyharmonicFundamental d k (rotInvPoint hd R ψ z) (rotInvPoint hd R' 0 z')

/-- Definitional formula for `axisymmetricPolyharmonicFundamental`. -/
theorem axisymmetricPolyharmonicFundamental_def {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (R R' : ℝ)
    (z z' : Fin (d - 2) → ℝ) :
    axisymmetricPolyharmonicFundamental hd k R R' z z' =
      (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        InnerProductSpace.polyharmonicFundamental d k
          (rotInvPoint hd R ψ z) (rotInvPoint hd R' 0 z') := by
  rw [axisymmetricPolyharmonicFundamental]

/-- Proportionality between the axisymmetric components of $\mathcal{G}_k^d$ and
$\mathfrak{l}_k^d$ for even $d \ge 2$ and $k \ge d / 2$. -/
theorem axisymmetricPolyharmonicFundamental_eq_const_mul_axisymmetricLogFundSol {d k : ℕ}
    (hd : 2 ≤ d) (heven : Even d) (hdk : d / 2 ≤ k) (R R' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    axisymmetricPolyharmonicFundamental hd k R R' z z' =
      (-1 : ℝ) ^ (k + d / 2 + 1) /
        (((k - 1)! : ℝ) * ((k - d / 2)! : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
          Real.pi ^ ((d : ℝ) / 2)) *
        axisymmetricLogFundSol hd k R R' z z' := by
  rw [axisymmetricPolyharmonicFundamental_def, axisymmetricLogFundSol_def]
  simp_rw [polyharmonicFundamental_eq_const_mul_logFundSol heven hdk]
  rw [intervalIntegral.integral_const_mul]; ring

/-- Closed-form limit-derivative evaluation of the axisymmetric component of the normalized
polyharmonic fundamental solution $\mathcal{G}_k^d$. -/
theorem axisymmetricPolyharmonicFundamental_limitDeriv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    axisymmetricPolyharmonicFundamental hd k R R' z z' =
      (-1 : ℝ) ^ (k + d / 2 + 1) /
        (((k - 1)! : ℝ) * (p ! : ℝ) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
        ((1 / 2 : ℝ) * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
            (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d +
              2 * Real.digamma (2 * p + 1) - 2 * Real.digamma (p + 1)) *
            Real.assocLegendreFirst (p : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
          (-1 : ℝ) ^ p * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
            ∑ j ∈ Finset.range p,
              (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) / (((p : ℝ) - j) * ((p : ℝ) + j + 1)) *
                Real.assocLegendreFirst (j : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1))) := by
  intro p χ η
  rw [axisymmetricPolyharmonicFundamental_eq_const_mul_axisymmetricLogFundSol hd heven hdk,
    axisymmetricLogFundSol_limitDeriv hd heven hdk hR hR' hχ]

/-- Closed-form algebraic evaluation of the axisymmetric component of the normalized polyharmonic
fundamental solution $\mathcal{G}_k^d$. -/
theorem axisymmetricPolyharmonicFundamental_algebraic {d k : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let p := k - d / 2
    let χ := toroidalChiRot (d := d) R R' z z'
    let η := Real.arcosh χ
    axisymmetricPolyharmonicFundamental hd k R R' z z' =
      (-1 : ℝ) ^ (k + d / 2 + 1) /
        (((k - 1)! : ℝ) * (p ! : ℝ) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
        ((1 / 2 : ℝ) * (2 * R * R') ^ p * (χ ^ 2 - 1) ^ ((p : ℝ) / 2) *
            (Real.log (R * R') + η - 2 * Real.polyharmonicBeta p d) *
            Real.assocLegendreFirst (p : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
          (2 * R * R') ^ p *
            ∑ j ∈ Finset.Icc 1 p,
              (-1 : ℝ) ^ (j + 1) * (χ - Real.sqrt (χ ^ 2 - 1)) ^ j *
                (logPoly p (j : ℤ)).eval χ / (j : ℝ)) := by
  intro p χ η
  rw [axisymmetricPolyharmonicFundamental_eq_const_mul_axisymmetricLogFundSol hd heven hdk,
    axisymmetricLogFundSol_algebraic hd heven hdk hR hR' hχ]

/-! ### 5. Concrete Evaluations, Errata Counterexamples & Higher-Dimensional Non-Vacuity -/

private lemma chi_two_one_eq : toroidalChiRot (d := 2) 2 1 Fin.elim0 Fin.elim0 = 5 / 4 := by
  rw [toroidalChiRot_def]; norm_num

private lemma sqrt_five_fourths_sq_sub_one : Real.sqrt ((5 / 4 : ℝ) ^ 2 - 1) = 3 / 4 := by
  rw [show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma rpow_five_fourths_sq_sub_one : ((5 / 4 : ℝ) ^ 2 - 1) ^ ((1 : ℝ) / 2) = 3 / 4 := by
  rw [← Real.sqrt_eq_rpow, sqrt_five_fourths_sq_sub_one]

private lemma five_fourths_div_sqrt : (5 / 4 : ℝ) / Real.sqrt ((5 / 4 : ℝ) ^ 2 - 1) = 5 / 3 := by
  rw [sqrt_five_fourths_sq_sub_one]; norm_num

private lemma arcosh_five_fourths : Real.arcosh (5 / 4 : ℝ) = Real.log 2 := by
  apply Real.exp_injective
  rw [exp_arcosh (by norm_num), Real.exp_log two_pos, sqrt_five_fourths_sq_sub_one]; norm_num

private lemma assocLegendreFirst_zero_five_thirds : Real.assocLegendreFirst 0 0 (5 / 3 : ℝ) = 1 :=
  by simpa [Polynomial.legendre_zero] using
    Real.assocLegendreFirst_natCast_zero_order 0 (by norm_num : (1 : ℝ) < 5 / 3)

private lemma assocLegendreFirst_one_five_thirds :
    Real.assocLegendreFirst 1 0 (5 / 3 : ℝ) = 5 / 3 := by
  simpa [Polynomial.legendre_one] using
    Real.assocLegendreFirst_natCast_zero_order 1 (by norm_num : (1 : ℝ) < 5 / 3)

/-- Concrete evaluation of the planar biharmonic ($d = 2, k = 2, p = 1$) axisymmetric logarithmic
fundamental solution at radii $R = 2, R' = 1$:
$\left.\mathfrak{l}_2^2(x, x')\right|_{n = 0} = 5\log 2 - 4$. -/
theorem axisymmetricLogFundSol_two_two_example :
    axisymmetricLogFundSol (le_rfl : 2 ≤ 2) 2 2 1 Fin.elim0 Fin.elim0 = 5 * Real.log 2 - 4 := by
  have hχ : 1 < toroidalChiRot (d := 2) 2 1 Fin.elim0 Fin.elim0 := by
    rw [chi_two_one_eq]; norm_num
  rw [axisymmetricLogFundSol_algebraic le_rfl ⟨1, rfl⟩ (by decide) two_pos one_pos hχ,
    chi_two_one_eq, arcosh_five_fourths, show (2 - 2 / 2 : ℕ) = 1 by decide, Nat.cast_one,
    rpow_five_fourths_sq_sub_one, five_fourths_div_sqrt, sqrt_five_fourths_sq_sub_one,
    Real.polyharmonicBeta_one_two, assocLegendreFirst_one_five_thirds]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, logPoly_one_one,
    Polynomial.eval_C]
  norm_num; ring

/-- Counterexample witnessing the missing factor of $2$ on $\beta_{p,d}$ in the printed algebraic
expansions (both axisymmetric and pointwise at $\phi = \phi' = 0$): at $d = 2, k = 2$ ($p = 1$),
$R = 2, R' = 1$, writing $-\beta_{1, 2}$ in place of $-2\beta_{1, 2}$ yields $5\log 2 - 3 / 2 \ne
5\log 2 - 4$ for the azimuthal mean and $-1 / 2 \ne -1 = \mathfrak{l}_2^2(x, x')$ at
$\phi = \phi' = 0$. -/
theorem axisymmetricLogFundSol_missing_two_beta_counterexample :
    let hd : 2 ≤ 2 := le_rfl
    let χ := toroidalChiRot (d := 2) 2 1 Fin.elim0 Fin.elim0
    let η := Real.arcosh χ
    let printedAxisym :=
      (1 / 2 : ℝ) * (2 * (2 : ℝ) * 1) ^ 1 * (χ ^ 2 - 1) ^ ((1 : ℝ) / 2) *
          (Real.log ((2 : ℝ) * 1) + η - Real.polyharmonicBeta 1 2) *
          Real.assocLegendreFirst 1 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * (2 : ℝ) * 1) ^ 1 *
          ∑ j ∈ Finset.Icc 1 1,
            (-1 : ℝ) ^ (j + 1) * (χ - Real.sqrt (χ ^ 2 - 1)) ^ j *
              (logPoly 1 (j : ℤ)).eval χ / (j : ℝ)
    let x := rotInvPoint hd 2 0 Fin.elim0
    let x' := rotInvPoint hd 1 0 Fin.elim0
    1 < χ ∧
      printedAxisym = 5 * Real.log 2 - 3 / 2 ∧
      printedAxisym ≠ axisymmetricLogFundSol hd 2 2 1 Fin.elim0 Fin.elim0 ∧
      logFundSol 2 x x' = -1 ∧
      logFundSol 2 x x' + (1 / 2 : ℝ) * (2 * (2 : ℝ) * 1) ^ 1 * Real.polyharmonicBeta 1 2 *
          (χ - Real.cos 0) ^ 1 = -1 / 2 ∧
      logFundSol 2 x x' + (1 / 2 : ℝ) * (2 * (2 : ℝ) * 1) ^ 1 * Real.polyharmonicBeta 1 2 *
          (χ - Real.cos 0) ^ 1 ≠ logFundSol 2 x x' := by
  dsimp only
  have hlogpt : logFundSol 2 (rotInvPoint le_rfl 2 0 Fin.elim0)
      (rotInvPoint le_rfl 1 0 Fin.elim0) = -1 := by
    have hχ : 1 < toroidalChiRot (d := 2) 2 1 Fin.elim0 Fin.elim0 := by
      rw [chi_two_one_eq]; norm_num
    rw [logFundSol_rotInv le_rfl ⟨1, rfl⟩ (by decide) two_pos one_pos 0 0 hχ, chi_two_one_eq,
      show (2 - 2 / 2 : ℕ) = 1 by decide, Real.polyharmonicBeta_one_two, sub_self, Real.cos_zero]
    have hlog4 : Real.log ((5 / 4 : ℝ) - 1) = -2 * Real.log 2 := by
      rw [show ((5 / 4 : ℝ) - 1) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; norm_num
    rw [hlog4, show (2 * (2 : ℝ) * 1) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [axisymmetricLogFundSol_two_two_example, hlogpt, chi_two_one_eq, arcosh_five_fourths,
    rpow_five_fourths_sq_sub_one, five_fourths_div_sqrt, sqrt_five_fourths_sq_sub_one,
    Real.polyharmonicBeta_one_two, assocLegendreFirst_one_five_thirds, Real.cos_zero]
  simp only [Finset.Icc_self, Finset.sum_singleton, logPoly_one_one, Polynomial.eval_C]
  refine ⟨by norm_num, by norm_num; ring, ?_, trivial, by norm_num, by norm_num⟩
  intro h; linarith

/-- Counterexample witnessing the omitted $(-1)^p$ sign factor on the finite $0 \le j \le p - 1$
Legendre sum in the limit-derivative axisymmetric expansion: at $d = 2, k = 2$ ($p = 1$),
$R = 2, R' = 1$, omitting $(-1)^p$ yields $5\log 2 - 1 \ne 5\log 2 - 4$ even after repairing
$-2\beta_{1, 2}$, and $5\log 2 + 3 / 2 \ne 5\log 2 - 4$ as printed. -/
theorem axisymmetricLogFundSol_missing_sign_counterexample :
    let hd : 2 ≤ 2 := le_rfl
    let χ := toroidalChiRot (d := 2) 2 1 Fin.elim0 Fin.elim0
    let η := Real.arcosh χ
    let noSignRepairedBeta :=
      (1 / 2 : ℝ) * (2 * (2 : ℝ) * 1) ^ 1 * (χ ^ 2 - 1) ^ ((1 : ℝ) / 2) *
          (Real.log ((2 : ℝ) * 1) + η - 2 * Real.polyharmonicBeta 1 2 +
            2 * Real.digamma (2 * 1 + 1) - 2 * Real.digamma (1 + 1)) *
          Real.assocLegendreFirst 1 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * (2 : ℝ) * 1) ^ 1 * (χ ^ 2 - 1) ^ ((1 : ℝ) / 2) *
          ∑ j ∈ Finset.range 1,
            (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) / (((1 : ℝ) - j) * ((1 : ℝ) + j + 1)) *
              Real.assocLegendreFirst (j : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1))
    let asPrinted :=
      (1 / 2 : ℝ) * (2 * (2 : ℝ) * 1) ^ 1 * (χ ^ 2 - 1) ^ ((1 : ℝ) / 2) *
          (Real.log ((2 : ℝ) * 1) + η - Real.polyharmonicBeta 1 2 +
            2 * Real.digamma (2 * 1 + 1) - 2 * Real.digamma (1 + 1)) *
          Real.assocLegendreFirst 1 0 (χ / Real.sqrt (χ ^ 2 - 1)) +
        (2 * (2 : ℝ) * 1) ^ 1 * (χ ^ 2 - 1) ^ ((1 : ℝ) / 2) *
          ∑ j ∈ Finset.range 1,
            (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) / (((1 : ℝ) - j) * ((1 : ℝ) + j + 1)) *
              Real.assocLegendreFirst (j : ℝ) 0 (χ / Real.sqrt (χ ^ 2 - 1))
    noSignRepairedBeta = 5 * Real.log 2 - 1 ∧
      noSignRepairedBeta ≠ axisymmetricLogFundSol hd 2 2 1 Fin.elim0 Fin.elim0 ∧
      asPrinted = 5 * Real.log 2 + 3 / 2 ∧
      asPrinted ≠ axisymmetricLogFundSol hd 2 2 1 Fin.elim0 Fin.elim0 := by
  dsimp only
  have hdig : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num]
    exact Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [axisymmetricLogFundSol_two_two_example, chi_two_one_eq, arcosh_five_fourths,
    rpow_five_fourths_sq_sub_one, five_fourths_div_sqrt, Real.polyharmonicBeta_one_two,
    assocLegendreFirst_one_five_thirds]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero,
    assocLegendreFirst_zero_five_thirds]
  norm_num; rw [hdig]
  refine ⟨by ring, ?_, by ring, ?_⟩ <;> (intro h; linarith)

/-- Joint non-vacuity witness in dimension $d = 4$ with order $k = 3$ ($p = 1$) and non-empty
nonzero axial separation $z = (1, 0) \ne (0, 0) = z'$ at equal radii $R = R' = 1$: all standing
hypotheses of `logFundSol_fourier_limitDeriv` and `logFundSol_fourier_algebraic` hold jointly with
$\chi = 3 / 2 > 1$ and $\mathfrak{l}_3^4(x, x') = -3 / 4 \ne 0$. -/
theorem polyharmonicExpansion_dim_four_nonvacuity :
    let hd : 2 ≤ 4 := by decide
    let z : Fin 2 → ℝ := ![1, 0]
    let z' : Fin 2 → ℝ := ![0, 0]
    let χ := toroidalChiRot (d := 4) 1 1 z z'
    Even 4 ∧ 4 / 2 ≤ 3 ∧ z ≠ z' ∧ χ = 3 / 2 ∧ 1 < χ ∧
      logFundSol 3 (rotInvPoint hd 1 0 z) (rotInvPoint hd 1 0 z') = -3 / 4 := by
  dsimp only
  have hzz : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 0] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hχ : toroidalChiRot (d := 4) 1 1 ![1, 0] ![0, 0] = 3 / 2 := by
    rw [toroidalChiRot_def, Fin.sum_univ_two]; norm_num
  have hlog : logFundSol 3 (rotInvPoint (by decide : 2 ≤ 4) 1 0 ![1, 0])
      (rotInvPoint (by decide : 2 ≤ 4) 1 0 ![0, 0]) = -3 / 4 := by
    rw [logFundSol_rotInv (by decide) ⟨2, rfl⟩ (by decide) one_pos one_pos 0 0 (by linarith),
      hχ, show (3 - 4 / 2 : ℕ) = 1 by decide, Real.polyharmonicBeta_one_four, sub_self,
      Real.cos_zero, show ((3 / 2 : ℝ) - 1) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      mul_one, mul_one]; ring
  exact ⟨⟨2, rfl⟩, by decide, hzz, hχ, by linarith, hlog⟩

end Papers.arxiv_1202_1811

end

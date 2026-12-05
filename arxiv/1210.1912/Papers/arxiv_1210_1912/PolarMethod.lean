module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Gravitational Force Calculation in Polar Coordinates

Logarithmic-polar discretization, exact 1D radial antiderivatives, radial and azimuthal kernels,
origin-cell splitting, and single-panel trapezoidal approximations for planar disks
(`manuscriptR2T2.tex`, Section `\label{secPolar}`).

## Main declarations

* Grid (`PolarGrid`, `PolarGrid.exampleD2`): `dTheta`, `beta`, `rEdge`, `rCenter`, `thetaEdge`,
  `thetaCenter`, `rEdge_succ_div_rCenter`, `rEdge_div_rCenter`, `rCenter_div_rCenter`,
  `thetaEdge_sub_thetaCenter`.
* Radial antiderivatives & sign repairs: `polarDist`, `polarH1`, `polarH2`, `radialIntegrand0`,
  `radialIntegrand1`, `polarH1Printed`, `polarH2Printed`, `radialIntegrand0Printed`,
  `radialIntegrand1Printed`, `hasDerivAt_polarH1`, `integral_radialIntegrand0`,
  `hasDerivAt_polarH2`, `integral_radialIntegrand1`.
* Radial kernels & forces (`\label{eqn:Kr0}`, `\label{eqn:Krr}`, `\label{eqn:Krt}`,
  `\label{Fr0ji2}`, `\label{Frr0ji2}`, `\label{Frt0ji2}`): `polarKernelR0`, `polarKernelRR`,
  `polarKernelRTheta`, `polarKernelR0Inner`, `polarKernelRRInner`, `polarKernelRThetaInner`,
  `polarKernelR0_eq_integral_polarH1`, `rCenter_mul_polarKernelRR_eq`,
  `polarKernelR0_eq_of_sub_eq`, `polarKernelRR_eq_of_sub_eq`, `polarKernelRTheta_eq_of_sub_eq`,
  `polarForceR0`, `polarForceRR`, `polarForceRTheta`, `polarKernelR0Trap`, `polarKernelRRTrap`,
  `polarKernelRThetaTrapPrinted`, `polarKernelRThetaTrapRepaired`,
  `polarKernelRThetaTrap_shift_eq`, `polarKernelRThetaTrapPrinted_ne_repaired`.
* Azimuthal kernels & repairs: `azimuthalIntegrand0`, `antiTheta0Dimless`,
  `hasDerivAt_deriv_rb_antiTheta0Dimless`, `polarKernelTheta0Dimless`,
  `polarKernelTheta0Dimless_eq_of_sub_eq`, `polarKernelTheta0Scaled_not_shift_invariant`,
  `antiTheta0Printed`, `antiTheta0Printed_mixed_deriv_ne`, `antiThetaRRepaired`,
  `hasDerivAt_rb_antiThetaRRepaired`, `hasDerivAt_deriv_rb_antiThetaRRepaired`,
  `antiThetaRPrinted`, `antiThetaRPrinted_mixed_deriv_ne`, `antiThetaThetaRadialRepaired`,
  `hasDerivAt_antiThetaThetaRadialRepaired`, `antiThetaThetaRadialPrinted`,
  `antiThetaThetaRadialPrinted_deriv_ne`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`, Section 4
  `\label{secPolar}`, lines 427–705):
  - Grid & ratios (lines 461–482, 602–606): `PolarGrid`, `dTheta`, `beta`, `rEdge`, `rCenter`,
    `thetaEdge`, `thetaCenter`, `rEdge_succ_div_rCenter`, `rEdge_div_rCenter`,
    `rCenter_div_rCenter`.
  - Section 4.1 (`\label{eqn:Kr0}`–`\label{Frt0ji2}`, lines 502–653): `polarDist`, `polarH1`,
    `polarH2`, `hasDerivAt_polarH1`, `hasDerivAt_polarH2`, `polarKernelR0`, `polarKernelRR`,
    `polarKernelRTheta`, `polarForceR0`, `polarForceRR`, `polarForceRTheta`, `polarKernelR0Trap`,
    `polarKernelRRTrap`, `polarKernelRThetaTrapRepaired`.
  - Section 4.2 (lines 655–704): `azimuthalIntegrand0`, `antiTheta0Dimless`,
    `polarKernelTheta0Dimless`, `antiThetaRRepaired`, `antiThetaThetaRadialRepaired`.

## Formalization notes

* Section 4 (`\label{rforce}`, `\label{thetaforce}`, lines 447–458) & Section 4.1
  (`\label{eqn:Kr0}`–`\label{eqn:Krt}`, lines 508–653): lines 447–458 drop the minus sign from
  $\Phi = -\iiint\mathcal{K}\rho$ (just like `\label{xforce}`/`\label{yforce}`), while the
  integrand $\partial_r\mathcal{K}(\bar r, r_i, \bar\theta, \theta_j, 0)$ in line 533 gives the
  attractive radial force $-\partial_r\Phi$ via `-(r_i - \bar r\cos(\bar\theta-\theta_j))/dist^3`.
  Lines 508–525, 546–562, and 583–621 drop that minus sign (`radialIntegrand0Printed`,
  `polarH1Printed`, `polarH2Printed`); negating them yields attractive `radialIntegrand0`,
  `polarH1`, and `polarH2`. Line 571 also prints $i - i$ for $i - i'$, and line 650 prints unshifted
  $(\bar\theta - \theta_j)$ instead of $(\bar\theta - \theta_{j'})$
  (`polarKernelRThetaTrapPrinted_ne_repaired`, `polarKernelRThetaTrap_shift_eq`).
* Section 4.2 (lines 665–704): the $r_i$ prefactors on $\mathcal{K}^{\theta,0}$,
  $\mathcal{K}^{\theta,r}$, and $\mathcal{K}^{\theta,\theta}$ break $(i - i')$ shift invariance
  (`polarKernelTheta0Scaled_not_shift_invariant`); line 673 prints $\bar r/r_i$ for $\cos$
  (`antiTheta0Printed_mixed_deriv_ne`); line 681 prints $-r_i$ for $-r_i^2$
  (`antiThetaRPrinted_mixed_deriv_ne`) and lines 679–690 omit the
  $(1 - r_{i'}/r_i)\mathcal{K}^{\theta,0}$ splitting term; and lines 695–703 omit division by
  $F(\bar r/r_i, \bar\theta-\theta_j)$ in the algebraic numerator (lines 697–699), write
  $(\cos^2 - \sin)$ for $(-1 + \cos^2)\sin$ with a missing `)` in `\ln(...` (lines 701–702),
  and use unshifted $(\bar\theta - \theta_j)$ (`antiThetaThetaRadialPrinted_deriv_ne`).
-/

@[expose] public section

open Real (cos sin sqrt log pi)
open intervalIntegral (trapezoidalRule trapezoidalRule_def)
open scoped BigOperators Interval

namespace Papers.arxiv_1210_1912

/-! ### 1. Logarithmic Polar Grid -/

/-- Logarithmic-radial, uniform-azimuthal polar grid on $[0, M] \times [0, 2\pi]$. -/
@[ext] structure PolarGrid where
  /-- Outer disk radius $M > 0$. -/
  outerRadius : ℝ
  /-- Number of radial and azimuthal zones $N$. -/
  numZones : ℕ
  /-- Mesh-refinement parameter $\beta_0 \in (0, 1)$. -/
  beta0 : ℝ
  /-- Strict positivity of the outer radius $M$. -/
  outerRadius_pos : 0 < outerRadius
  /-- Azimuthal resolution condition $2\pi < N$ ensuring $\Delta\theta = 2\pi / N < 1$. -/
  two_pi_lt_numZones : 2 * pi < (numZones : ℝ)
  /-- Strict positivity of $\beta_0$. -/
  beta0_pos : 0 < beta0
  /-- Upper bound $\beta_0 < 1$. -/
  beta0_lt_one : beta0 < 1

namespace PolarGrid
variable (g : PolarGrid)

/-- Uniform azimuthal grid spacing $\Delta\theta = 2\pi / N$. -/
noncomputable def dTheta : ℝ := 2 * pi / (g.numZones : ℝ)
theorem dTheta_def : g.dTheta = 2 * pi / (g.numZones : ℝ) := rfl
@[simp, grind =] theorem dTheta_apply : g.dTheta = 2 * pi / (g.numZones : ℝ) := rfl
theorem numZones_pos_real : (0 : ℝ) < (g.numZones : ℝ) :=
  lt_trans (mul_pos two_pos Real.pi_pos) g.two_pi_lt_numZones
theorem numZones_pos : 0 < g.numZones := by exact_mod_cast g.numZones_pos_real
theorem dTheta_pos : 0 < g.dTheta := div_pos (mul_pos two_pos Real.pi_pos) g.numZones_pos_real
theorem dTheta_lt_one : g.dTheta < 1 := (div_lt_one g.numZones_pos_real).mpr g.two_pi_lt_numZones
/-- Geometric radial ratio $\beta = \beta_0 (1 - \Delta\theta)$. -/
noncomputable def beta : ℝ := g.beta0 * (1 - g.dTheta)
theorem beta_def : g.beta = g.beta0 * (1 - g.dTheta) := rfl
@[simp, grind =] theorem beta_apply : g.beta = g.beta0 * (1 - g.dTheta) := rfl
theorem beta_pos : 0 < g.beta := mul_pos g.beta0_pos (sub_pos.mpr g.dTheta_lt_one)
theorem beta_lt_one : g.beta < 1 := by
  rw [beta_def]
  nlinarith [sub_lt_self 1 g.dTheta_pos, sub_pos.mpr g.dTheta_lt_one, g.beta0_pos, g.beta0_lt_one]
/-- Radial cell interface $r_{i+1/2} = \beta^{N - i} M$. -/
noncomputable def rEdge (i : ℕ) : ℝ := g.beta ^ (g.numZones - i) * g.outerRadius
theorem rEdge_def (i : ℕ) : g.rEdge i = g.beta ^ (g.numZones - i) * g.outerRadius := rfl
@[simp, grind =] theorem rEdge_apply (i : ℕ) :
    g.rEdge i = g.beta ^ (g.numZones - i) * g.outerRadius := rfl
theorem rEdge_pos (i : ℕ) : 0 < g.rEdge i := mul_pos (pow_pos g.beta_pos _) g.outerRadius_pos
theorem rEdge_strictMono {i j : ℕ} (hij : i < j) (hj : j ≤ g.numZones) : g.rEdge i < g.rEdge j := by
  rw [rEdge_def, rEdge_def]
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_right_of_lt_one₀ g.beta_pos g.beta_lt_one (by omega)) g.outerRadius_pos
/-- Radial cell center $r_i = \frac{1}{2}(r_{i-1/2} + r_{i+1/2})$. -/
noncomputable def rCenter (i : Fin g.numZones) : ℝ := (g.rEdge i.val + g.rEdge (i.val + 1)) / 2
theorem rCenter_def (i : Fin g.numZones) :
    g.rCenter i = (g.rEdge i.val + g.rEdge (i.val + 1)) / 2 := rfl
@[simp, grind =] theorem rCenter_apply (i : Fin g.numZones) :
    g.rCenter i = (g.rEdge i.val + g.rEdge (i.val + 1)) / 2 := rfl
theorem rCenter_pos (i : Fin g.numZones) : 0 < g.rCenter i :=
  div_pos (add_pos (g.rEdge_pos i.val) (g.rEdge_pos (i.val + 1))) two_pos
/-- Azimuthal cell interface $\theta_{j+1/2} = j \Delta\theta$. -/
noncomputable def thetaEdge (j : ℕ) : ℝ := (j : ℝ) * g.dTheta
theorem thetaEdge_def (j : ℕ) : g.thetaEdge j = (j : ℝ) * g.dTheta := rfl
@[simp, grind =] theorem thetaEdge_apply (j : ℕ) : g.thetaEdge j = (j : ℝ) * g.dTheta := rfl
/-- Azimuthal cell center $\theta_j = \frac{1}{2}(\theta_{j-1/2} + \theta_{j+1/2})$. -/
noncomputable def thetaCenter (j : Fin g.numZones) : ℝ :=
  (g.thetaEdge j.val + g.thetaEdge (j.val + 1)) / 2
theorem thetaCenter_def (j : Fin g.numZones) :
    g.thetaCenter j = (g.thetaEdge j.val + g.thetaEdge (j.val + 1)) / 2 := rfl
@[simp, grind =] theorem thetaCenter_apply (j : Fin g.numZones) :
    g.thetaCenter j = (g.thetaEdge j.val + g.thetaEdge (j.val + 1)) / 2 := rfl

private lemma rCenter_eq_mul_rEdge_succ (i : Fin g.numZones) :
    g.rCenter i = (1 + g.beta) / 2 * g.rEdge (i.val + 1) := by
  rw [rCenter_def, rEdge_def, rEdge_def,
    show g.numZones - i.val = g.numZones - (i.val + 1) + 1 by omega, pow_succ]; ring
/-- Exact ratio $r_{i'+1/2} / r_i = 2 \beta^{i - i'} / (1 + \beta)$. -/
theorem rEdge_succ_div_rCenter (i i' : Fin g.numZones) : g.rEdge (i'.val + 1) / g.rCenter i =
    2 * g.beta ^ ((i.val : ℤ) - (i'.val : ℤ)) / (1 + g.beta) := by
  rw [g.rCenter_eq_mul_rEdge_succ i, rEdge_def, rEdge_def]
  have h1β : 1 + g.beta ≠ 0 := by linarith [g.beta_pos]
  have hz : (g.beta ^ (g.numZones - (i'.val + 1)) : ℝ) / (g.beta ^ (g.numZones - (i.val + 1)) : ℝ) =
      g.beta ^ ((i.val : ℤ) - (i'.val : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ g.beta_pos.ne']; congr 1; omega
  rw [← hz]; field_simp [g.outerRadius_pos.ne', g.beta_pos.ne', h1β]
/-- Exact ratio $r_{i'-1/2} / r_i = 2 \beta^{i - i' + 1} / (1 + \beta)$. -/
theorem rEdge_div_rCenter (i i' : Fin g.numZones) : g.rEdge i'.val / g.rCenter i =
    2 * g.beta ^ ((i.val : ℤ) - (i'.val : ℤ) + 1) / (1 + g.beta) := by
  rw [show g.rEdge i'.val = g.beta * g.rEdge (i'.val + 1) by
      rw [rEdge_def, rEdge_def,
        show g.numZones - i'.val = g.numZones - (i'.val + 1) + 1 by omega, pow_succ]; ring,
    mul_div_assoc, g.rEdge_succ_div_rCenter i i', zpow_add_one₀ g.beta_pos.ne']; ring
/-- Exact ratio $r_{i'} / r_i = \beta^{i - i'}$. -/
theorem rCenter_div_rCenter (i i' : Fin g.numZones) :
    g.rCenter i' / g.rCenter i = g.beta ^ ((i.val : ℤ) - (i'.val : ℤ)) := by
  rw [g.rCenter_eq_mul_rEdge_succ i', mul_div_assoc, g.rEdge_succ_div_rCenter i i']
  have h1β : 1 + g.beta ≠ 0 := by linarith [g.beta_pos]
  field_simp [h1β]
/-- Azimuthal edge-to-center difference depends only on `(j' : ℤ) - (j : ℤ)`. -/
theorem thetaEdge_sub_thetaCenter (j : Fin g.numZones) (j' : ℕ) : g.thetaEdge j' - g.thetaCenter j =
    (((j' : ℤ) - (j.val : ℤ) : ℤ) - (1 : ℝ) / 2) * g.dTheta := by
  rw [thetaEdge_def, thetaCenter_def, thetaEdge_def, thetaEdge_def]; push_cast; ring
/-- Azimuthal center-to-center difference depends only on `(j : ℤ) - (j' : ℤ)`. -/
theorem thetaCenter_sub_thetaCenter (j j' : Fin g.numZones) :
    g.thetaCenter j - g.thetaCenter j' = ((j.val : ℤ) - (j'.val : ℤ)) * g.dTheta := by
  rw [thetaCenter_def, thetaCenter_def, thetaEdge_def, thetaEdge_def, thetaEdge_def, thetaEdge_def]
  push_cast; ring
/-- Concrete polar grid for the $D_2$ unit-disk test case: $M = 1$, $N = 32$, $\beta_0 = 0.99$. -/
noncomputable def exampleD2 : PolarGrid where
  outerRadius := 1; numZones := 32; beta0 := 99 / 100
  outerRadius_pos := one_pos; two_pi_lt_numZones := by have := Real.pi_lt_four; norm_num; linarith
  beta0_pos := by norm_num
  beta0_lt_one := by norm_num
theorem exampleD2_def :
    exampleD2.outerRadius = 1 ∧ exampleD2.numZones = 32 ∧ exampleD2.beta0 = 99 / 100 :=
  ⟨rfl, rfl, rfl⟩
end PolarGrid

/-! ### 2. Dimensionless Radial Distance and Exact 1D Radial Antiderivatives -/

/-- Dimensionless polar distance $F(s, \theta) = \sqrt{1 + s^2 - 2 s \cos\theta}$. -/
noncomputable def polarDist (s θ : ℝ) : ℝ := sqrt (1 + s ^ 2 - 2 * s * cos θ)
theorem polarDist_def (s θ : ℝ) : polarDist s θ = sqrt (1 + s ^ 2 - 2 * s * cos θ) := rfl
@[simp, grind =] theorem polarDist_apply (s θ : ℝ) :
    polarDist s θ = sqrt (1 + s ^ 2 - 2 * s * cos θ) := rfl
private lemma polarDist_radicand_nonneg (s θ : ℝ) : 0 ≤ 1 + s ^ 2 - 2 * s * cos θ := by
  nlinarith [Real.cos_sq_le_one θ, sq_nonneg (s - cos θ)]
/-- Square of `polarDist`: $F(s, \theta)^2 = 1 + s^2 - 2 s \cos\theta$. -/
theorem polarDist_sq (s θ : ℝ) : polarDist s θ ^ 2 = 1 + s ^ 2 - 2 * s * cos θ :=
  Real.sq_sqrt (polarDist_radicand_nonneg s θ)
private lemma polarDist_radicand_pos_of_cos_lt_one {s θ : ℝ} (hs : 0 ≤ s) (hcos : cos θ < 1) :
    0 < 1 + s ^ 2 - 2 * s * cos θ := by
  rcases hs.eq_or_lt with rfl | hs'
  · norm_num
  · linarith [sq_nonneg (1 - s), mul_pos (mul_pos two_pos hs') (sub_pos.mpr hcos),
      show 1 + s ^ 2 - 2 * s * cos θ = (1 - s) ^ 2 + 2 * s * (1 - cos θ) by ring]
private lemma polarDist_radicand_pos_of_sin_ne_zero {s θ : ℝ} (hsin : sin θ ≠ 0) :
    0 < 1 + s ^ 2 - 2 * s * cos θ := by
  nlinarith [sq_pos_of_ne_zero hsin, Real.sin_sq_add_cos_sq θ, sq_nonneg (s - cos θ)]
/-- Positivity of `polarDist s θ` when $0 \le s$ and $\cos\theta < 1$. -/
theorem polarDist_pos_of_cos_lt_one {s θ : ℝ} (hs : 0 ≤ s) (hcos : cos θ < 1) :
    0 < polarDist s θ := Real.sqrt_pos.mpr (polarDist_radicand_pos_of_cos_lt_one hs hcos)
/-- Positivity of `polarDist s θ` when $\sin\theta \ne 0$. -/
theorem polarDist_pos_of_sin_ne_zero {s θ : ℝ} (hsin : sin θ ≠ 0) :
    0 < polarDist s θ := Real.sqrt_pos.mpr (polarDist_radicand_pos_of_sin_ne_zero hsin)
/-- Positivity of $-\cos\theta + s + F(s, \theta)$ when $0 \le s$ and $\cos\theta < 1$. -/
theorem pos_neg_cos_add_add_polarDist {s θ : ℝ} (hs : 0 ≤ s) (hcos : cos θ < 1) :
    0 < -cos θ + s + polarDist s θ := by
  have hFpos := polarDist_pos_of_cos_lt_one hs hcos
  have hFsq := polarDist_sq s θ
  have habs : |s - cos θ| ≤ polarDist s θ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hFpos.le]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.cos_sq_le_one θ])
  by_contra hle; push Not at hle
  have hsq : (cos θ - s) ^ 2 = 1 + s ^ 2 - 2 * s * cos θ := by
    rw [← show polarDist s θ = cos θ - s by linarith [neg_le_of_abs_le habs], hFsq]
  rcases mul_eq_zero.mp (show (cos θ - 1) * (cos θ + 1) = 0 by nlinarith) with h1 | h2 <;>
    linarith
/-- Positivity of $-\cos\theta + s + F(s, \theta)$ when $\sin\theta \ne 0$. -/
theorem pos_neg_cos_add_add_polarDist_of_sin_ne_zero {s θ : ℝ} (hsin : sin θ ≠ 0) :
    0 < -cos θ + s + polarDist s θ := by
  have habs : |s - cos θ| < polarDist s θ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (polarDist_pos_of_sin_ne_zero (s := s) hsin).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by nlinarith [polarDist_sq s θ, sq_pos_of_ne_zero hsin, Real.sin_sq_add_cos_sq θ])
  linarith [(abs_lt.mp habs).1]

/-- Attractive first dimensionless radial antiderivative $H_1(s, \theta)$. -/
noncomputable def polarH1 (s θ : ℝ) : ℝ :=
  cos θ * log (-cos θ + s + polarDist s θ) - (2 * cos θ * s - 1) / polarDist s θ
theorem polarH1_def (s θ : ℝ) : polarH1 s θ =
    cos θ * log (-cos θ + s + polarDist s θ) - (2 * cos θ * s - 1) / polarDist s θ := rfl
@[simp, grind =] theorem polarH1_apply (s θ : ℝ) : polarH1 s θ =
    cos θ * log (-cos θ + s + polarDist s θ) - (2 * cos θ * s - 1) / polarDist s θ := rfl
/-- Printed Section 4.1 first dimensionless radial antiderivative (repulsive sign). -/
noncomputable def polarH1Printed (s θ : ℝ) : ℝ :=
  -cos θ * log (-cos θ + s + polarDist s θ) + (2 * cos θ * s - 1) / polarDist s θ
theorem polarH1Printed_def (s θ : ℝ) : polarH1Printed s θ =
    -cos θ * log (-cos θ + s + polarDist s θ) + (2 * cos θ * s - 1) / polarDist s θ := rfl
theorem polarH1_eq_neg_printed (s θ : ℝ) : polarH1 s θ = -polarH1Printed s θ := by
  rw [polarH1_def, polarH1Printed_def]; ring

/-- Attractive second dimensionless radial antiderivative $H_2(s, \theta)$. -/
noncomputable def polarH2 (s θ : ℝ) : ℝ :=
  (3 * cos θ ^ 2 - 1) * log (-cos θ + s + polarDist s θ) +
    (-6 * s * cos θ ^ 2 + 3 * cos θ + s ^ 2 * cos θ + s) / polarDist s θ
theorem polarH2_def (s θ : ℝ) : polarH2 s θ =
    (3 * cos θ ^ 2 - 1) * log (-cos θ + s + polarDist s θ) +
      (-6 * s * cos θ ^ 2 + 3 * cos θ + s ^ 2 * cos θ + s) / polarDist s θ := rfl
@[simp, grind =] theorem polarH2_apply (s θ : ℝ) : polarH2 s θ =
    (3 * cos θ ^ 2 - 1) * log (-cos θ + s + polarDist s θ) +
      (-6 * s * cos θ ^ 2 + 3 * cos θ + s ^ 2 * cos θ + s) / polarDist s θ := rfl
/-- Printed Section 4.1 second dimensionless radial antiderivative (repulsive sign). -/
noncomputable def polarH2Printed (s θ : ℝ) : ℝ :=
  -((3 * cos θ ^ 2 - 1) * log (-cos θ + s + polarDist s θ) +
    (-6 * s * cos θ ^ 2 + 3 * cos θ + s ^ 2 * cos θ + s) / polarDist s θ)
theorem polarH2Printed_def (s θ : ℝ) : polarH2Printed s θ =
    -((3 * cos θ ^ 2 - 1) * log (-cos θ + s + polarDist s θ) +
      (-6 * s * cos θ ^ 2 + 3 * cos θ + s ^ 2 * cos θ + s) / polarDist s θ) := rfl
theorem polarH2_eq_neg_printed (s θ : ℝ) : polarH2 s θ = -polarH2Printed s θ := by
  rw [polarH2_def, polarH2Printed_def]; ring

/-- Attractive zeroth-moment radial kernel integrand
$\bar{r} \partial_r \mathcal{K} = -\bar{r}(r - \bar{r}\cos\theta)/\mathrm{dist}^3$. -/
noncomputable def radialIntegrand0 (r rb θ : ℝ) : ℝ :=
  -(rb * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)
theorem radialIntegrand0_def (r rb θ : ℝ) : radialIntegrand0 r rb θ =
    -(rb * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
@[simp, grind =] theorem radialIntegrand0_apply (r rb θ : ℝ) : radialIntegrand0 r rb θ =
    -(rb * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
/-- Printed Section 4.1 zeroth-moment radial kernel integrand (repulsive sign). -/
noncomputable def radialIntegrand0Printed (r rb θ : ℝ) : ℝ :=
  rb * (r - rb * cos θ) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)
theorem radialIntegrand0Printed_def (r rb θ : ℝ) : radialIntegrand0Printed r rb θ =
    rb * (r - rb * cos θ) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
theorem radialIntegrand0_eq_neg_printed (r rb θ : ℝ) :
    radialIntegrand0 r rb θ = -radialIntegrand0Printed r rb θ := by
  rw [radialIntegrand0_def, radialIntegrand0Printed_def, neg_div]

/-- Attractive first-moment radial kernel integrand
$\bar{r}^2 \partial_r \mathcal{K} = -\bar{r}^2(r - \bar{r}\cos\theta)/\mathrm{dist}^3$. -/
noncomputable def radialIntegrand1 (r rb θ : ℝ) : ℝ :=
  -(rb ^ 2 * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)
theorem radialIntegrand1_def (r rb θ : ℝ) : radialIntegrand1 r rb θ =
    -(rb ^ 2 * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
@[simp, grind =] theorem radialIntegrand1_apply (r rb θ : ℝ) : radialIntegrand1 r rb θ =
    -(rb ^ 2 * (r - rb * cos θ)) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
/-- Printed Section 4.1 first-moment radial kernel integrand (repulsive sign). -/
noncomputable def radialIntegrand1Printed (r rb θ : ℝ) : ℝ :=
  rb ^ 2 * (r - rb * cos θ) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)
theorem radialIntegrand1Printed_def (r rb θ : ℝ) : radialIntegrand1Printed r rb θ =
    rb ^ 2 * (r - rb * cos θ) / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
theorem radialIntegrand1_eq_neg_printed (r rb θ : ℝ) :
    radialIntegrand1 r rb θ = -radialIntegrand1Printed r rb θ := by
  rw [radialIntegrand1_def, radialIntegrand1Printed_def, neg_div]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * sqrt x := by
  rcases hx.eq_or_lt with rfl | hx'
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx', Real.rpow_one,
      Real.sqrt_eq_rpow]
private lemma denom_rpow_eq_cube_polarDist {r rb θ : ℝ} (hr : 0 < r)
    (hQ : 0 < 1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ) :
    (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) = r ^ 3 * polarDist (rb / r) θ ^ 3 := by
  rw [show rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ = r ^ 2 * (1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ)
      by field_simp [hr.ne']; ring,
    rpow_three_halves_eq_mul_sqrt (mul_nonneg (sq_nonneg r) hQ.le), Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le, ← polarDist_def]
  linear_combination -r ^ 3 * polarDist (rb / r) θ * polarDist_sq (rb / r) θ
private lemma denom_scale_rpow {r s θ : ℝ} (hr : 0 < r) :
    ((r * s) ^ 2 + r ^ 2 - 2 * r * (r * s) * cos θ) ^ ((3 : ℝ) / 2) =
      r ^ 3 * (s ^ 2 + 1 - 2 * s * cos θ) ^ ((3 : ℝ) / 2) := by
  rw [show (r * s) ^ 2 + r ^ 2 - 2 * r * (r * s) * cos θ = r ^ 2 * (s ^ 2 + 1 - 2 * s * cos θ) by
    ring, Real.mul_rpow (sq_nonneg r) (by linarith [polarDist_radicand_nonneg s θ]),
    rpow_three_halves_eq_mul_sqrt (sq_nonneg r), Real.sqrt_sq hr.le]; ring
private lemma radialIntegrand0_scale {r s θ : ℝ} (hr : 0 < r) :
    radialIntegrand0 r (r * s) θ = (1 / r) * radialIntegrand0 1 s θ := by
  rw [radialIntegrand0_def, radialIntegrand0_def, denom_scale_rpow hr,
    show s ^ 2 + 1 ^ 2 - 2 * 1 * s * cos θ = s ^ 2 + 1 - 2 * s * cos θ by ring]
  by_cases h0 : (s ^ 2 + 1 - 2 * s * cos θ) ^ ((3 : ℝ) / 2) = 0
  · simp [h0]
  · field_simp [hr.ne', h0]
private lemma hasDerivAt_polarDist_s {s θ : ℝ} (hQ : 0 < 1 + s ^ 2 - 2 * s * cos θ) :
    HasDerivAt (fun u ↦ polarDist u θ) ((s - cos θ) / polarDist s θ) s := by
  have hrad : HasDerivAt (fun u ↦ 1 + u ^ 2 - 2 * u * cos θ) (2 * s - 2 * cos θ) s := by
    simpa using ((hasDerivAt_const s (1 : ℝ)).fun_add (by simpa using hasDerivAt_pow 2 s)).fun_sub
      (by simpa using ((hasDerivAt_id s).const_mul 2).mul_const (cos θ))
  refine ((Real.hasDerivAt_sqrt hQ.ne').comp s hrad).congr_deriv ?_
  rw [polarDist_def]; field_simp [(Real.sqrt_pos.mpr hQ).ne']
private lemma hasDerivAt_polarDist_theta {s θ : ℝ} (hQ : 0 < 1 + s ^ 2 - 2 * s * cos θ) :
    HasDerivAt (fun t ↦ polarDist s t) (s * sin θ / polarDist s θ) θ := by
  have hrad : HasDerivAt (fun t ↦ 1 + s ^ 2 - 2 * s * cos t) (2 * s * sin θ) θ := by
    simpa using (hasDerivAt_const θ (1 + s ^ 2)).fun_sub ((Real.hasDerivAt_cos θ).const_mul (2 * s))
  refine ((Real.hasDerivAt_sqrt hQ.ne').comp θ hrad).congr_deriv ?_
  rw [polarDist_def]; field_simp [(Real.sqrt_pos.mpr hQ).ne']
private lemma hasDerivAt_log_polarDist_s {s θ : ℝ} (hQ : 0 < 1 + s ^ 2 - 2 * s * cos θ)
    (hL : 0 < -cos θ + s + polarDist s θ) :
    HasDerivAt (fun u ↦ log (-cos θ + u + polarDist u θ)) (1 / polarDist s θ) s := by
  have hinner : HasDerivAt (fun u ↦ -cos θ + u + polarDist u θ)
      (1 + (s - cos θ) / polarDist s θ) s := by
    simpa using ((hasDerivAt_const s (-cos θ)).fun_add (hasDerivAt_id s)).fun_add
      (hasDerivAt_polarDist_s hQ)
  refine (hinner.log hL.ne').congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hQ).ne', hL.ne']; ring
private lemma hasDerivAt_polarDist_div {r rb θ : ℝ}
    (hQ : 0 < 1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ) : HasDerivAt (fun u ↦ polarDist (u / r) θ)
      (((rb / r - cos θ) / polarDist (rb / r) θ) * (1 / r)) rb :=
  HasDerivAt.comp (h₂ := fun s ↦ polarDist s θ) rb (hasDerivAt_polarDist_s hQ)
    (by simpa using (hasDerivAt_id rb).div_const r)
private lemma hasDerivAt_log_polarDist_div {r rb θ : ℝ}
    (hQ : 0 < 1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ)
    (hL : 0 < -cos θ + rb / r + polarDist (rb / r) θ) :
    HasDerivAt (fun u ↦ log (-cos θ + u / r + polarDist (u / r) θ))
      ((1 / polarDist (rb / r) θ) * (1 / r)) rb :=
  HasDerivAt.comp (h₂ := fun s ↦ log (-cos θ + s + polarDist s θ)) rb
    (hasDerivAt_log_polarDist_s hQ hL) (by simpa using (hasDerivAt_id rb).div_const r)
private lemma r_sq_mul_polarDist_sq {r rb θ : ℝ} (hr : r ≠ 0) :
    r ^ 2 * polarDist (rb / r) θ ^ 2 = r ^ 2 + rb ^ 2 - 2 * r * rb * cos θ := by
  rw [polarDist_sq]; field_simp [hr]

/-- Exact radial derivative of $\bar{r} \mapsto H_1(\bar{r}/r, \theta)$. -/
theorem hasDerivAt_polarH1 {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb) (hcos : cos θ < 1) :
    HasDerivAt (fun u ↦ polarH1 (u / r) θ) (radialIntegrand0 r rb θ) rb := by
  have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb hr.le) hcos
  have hL := pos_neg_cos_add_add_polarDist (div_nonneg hrb hr.le) hcos
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * cos θ * (u / r) - 1) (2 * cos θ * (1 / r)) rb := by
    simpa using (((hasDerivAt_id rb).div_const r).const_mul (2 * cos θ)).sub_const 1
  refine (((hasDerivAt_log_polarDist_div hQ hL).const_mul (cos θ)).fun_sub
    (hnum.fun_div (hasDerivAt_polarDist_div hQ) (Real.sqrt_pos.mpr hQ).ne')).congr_deriv ?_
  rw [radialIntegrand0_def, denom_rpow_eq_cube_polarDist hr hQ]
  have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
  field_simp [hr.ne', hFne]
  linear_combination -cos θ * r_sq_mul_polarDist_sq (rb := rb) (θ := θ) hr.ne'
/-- Exact radial derivative of $\bar{r} \mapsto r H_2(\bar{r}/r, \theta)$. -/
theorem hasDerivAt_polarH2 {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb) (hcos : cos θ < 1) :
    HasDerivAt (fun u ↦ r * polarH2 (u / r) θ) (radialIntegrand1 r rb θ) rb := by
  have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb hr.le) hcos
  have hL := pos_neg_cos_add_add_polarDist (div_nonneg hrb hr.le) hcos
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) rb := by
    simpa using (hasDerivAt_id rb).div_const r
  have h3 : HasDerivAt (fun u : ℝ ↦ (u / r) ^ 2 * cos θ) (2 * (rb / r) * (1 / r) * cos θ) rb := by
    simpa [Pi.pow_def, mul_assoc] using (hdiv.pow 2).mul_const (cos θ)
  have hnum := (((((hdiv.const_mul (-6)).mul_const (cos θ ^ 2)).fun_add
    (hasDerivAt_const rb (3 * cos θ))).fun_add h3).fun_add hdiv)
  refine ((((hasDerivAt_log_polarDist_div hQ hL).const_mul (3 * cos θ ^ 2 - 1)).fun_add
    (hnum.fun_div (hasDerivAt_polarDist_div hQ) (Real.sqrt_pos.mpr hQ).ne')).const_mul
    r).congr_deriv ?_
  rw [radialIntegrand1_def, denom_rpow_eq_cube_polarDist hr hQ]
  have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
  field_simp [hr.ne', hFne]
  linear_combination -(3 * r * cos θ ^ 2 - 2 * rb * cos θ) *
    r_sq_mul_polarDist_sq (rb := rb) (θ := θ) hr.ne'

private lemma continuousOn_div_radialDenom {r a b θ : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hcos : cos θ < 1) (hf : ContinuousOn f (Set.uIcc a b)) :
    ContinuousOn (fun rb ↦ f rb / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2))
      (Set.uIcc a b) := by
  have hrad_pos : ∀ x ∈ Set.uIcc a b, 0 < x ^ 2 + r ^ 2 - 2 * r * x * cos θ := fun x hx ↦ by
    have hQ := polarDist_radicand_pos_of_cos_lt_one
      (div_nonneg (le_trans (le_min ha hb) hx.1) hr.le) hcos
    rw [show x ^ 2 + r ^ 2 - 2 * r * x * cos θ = r ^ 2 * (1 + (x / r) ^ 2 - 2 * (x / r) * cos θ) by
      field_simp [hr.ne']; ring]; exact mul_pos (sq_pos_of_pos hr) hQ
  refine hf.div (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (hrad_pos x hx).ne')
    fun x hx ↦ (Real.rpow_pos_of_pos (hrad_pos x hx) _).ne'
/-- Exact interval integral evaluation of `radialIntegrand0` via `polarH1`. -/
theorem integral_radialIntegrand0 {r a b θ : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcos : cos θ < 1) :
    (∫ rb in a..b, radialIntegrand0 r rb θ) = polarH1 (b / r) θ - polarH1 (a / r) θ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_polarH1 hr (le_trans (le_min ha hb) hx.1) hcos)
    (continuousOn_div_radialDenom hr ha hb hcos (by fun_prop)).intervalIntegrable
/-- Exact interval integral evaluation of `radialIntegrand1` via `polarH2`. -/
theorem integral_radialIntegrand1 {r a b θ : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcos : cos θ < 1) :
    (∫ rb in a..b, radialIntegrand1 r rb θ) = r * (polarH2 (b / r) θ - polarH2 (a / r) θ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_polarH2 hr (le_trans (le_min ha hb) hx.1) hcos)
    (continuousOn_div_radialDenom hr ha hb hcos (by fun_prop)).intervalIntegrable]; ring

/-! ### 3. Radial Force Kernels, Convolution Invariance, Origin Splitting, and Trapezoidal Rule -/

section RadialKernels
variable (g : PolarGrid)

/-- Exact zeroth-moment radial kernel $\mathcal{K}^{r,0}_{i-i', j-j'}$. -/
noncomputable def polarKernelR0 (i i' j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelR0_def (i i' j j' : Fin g.numZones) : polarKernelR0 g i i' j j' =
    ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := rfl
/-- Exact radial-slope kernel $\mathcal{K}^{r,r}_{i-i', j-j'}$ normalized by $1 / r_i$. -/
noncomputable def polarKernelRR (i i' j j' : Fin g.numZones) : ℝ :=
  (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rCenter i')
theorem polarKernelRR_def (i i' j j' : Fin g.numZones) : polarKernelRR g i i' j j' =
    (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rCenter i') := rfl
/-- Exact azimuthal-slope radial kernel $\mathcal{K}^{r,\theta}_{i-i', j-j'}$. -/
noncomputable def polarKernelRTheta (i i' j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelRTheta_def (i i' j j' : Fin g.numZones) : polarKernelRTheta g i i' j j' =
    ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
      ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := rfl
/-- Inner origin-cell zeroth-moment radial kernel $\bar{\mathcal{K}}^{r,0}_{i, j-j'}$. -/
noncomputable def polarKernelR0Inner (i j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in (0 : ℝ)..g.rEdge 0, radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelR0Inner_def (i j j' : Fin g.numZones) : polarKernelR0Inner g i j j' =
    ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in (0 : ℝ)..g.rEdge 0, radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := rfl
/-- Inner origin-cell radial-slope kernel $\bar{\mathcal{K}}^{r,r}_{i, j-j'}$ normalized by
$1 / r_i$. -/
noncomputable def polarKernelRRInner (i j j' : Fin g.numZones) : ℝ :=
  (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in (0 : ℝ)..g.rEdge 0,
      radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rEdge 0 / 2)
theorem polarKernelRRInner_def (i j j' : Fin g.numZones) : polarKernelRRInner g i j j' =
    (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in (0 : ℝ)..g.rEdge 0,
        radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rEdge 0 / 2) := rfl
/-- Inner origin-cell azimuthal-slope kernel $\bar{\mathcal{K}}^{r,\theta}_{i, j-j'}$. -/
noncomputable def polarKernelRThetaInner (i j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
    ∫ rb in (0 : ℝ)..g.rEdge 0, radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelRThetaInner_def (i j j' : Fin g.numZones) : polarKernelRThetaInner g i j j' =
    ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
      ∫ rb in (0 : ℝ)..g.rEdge 0, radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := rfl

/-- Exact 1D radial-integral reduction for `polarKernelR0`. -/
theorem polarKernelR0_eq_integral_polarH1 (i i' j j' : Fin g.numZones)
    (hcos : ∀ tb ∈ Set.uIcc (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)),
      cos (tb - g.thetaCenter j) < 1) :
    polarKernelR0 g i i' j j' = ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
        polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)) :=
  intervalIntegral.integral_congr fun tb htb ↦ integral_radialIntegrand0 (g.rCenter_pos i)
    (g.rEdge_pos i'.val).le (g.rEdge_pos (i'.val + 1)).le (hcos tb htb)
/-- Exact splitting identity $r_i \mathcal{K}^{r,r}_{i-i', j-j'} =
\int\!\!\int \text{radialIntegrand1} - r_{i'} \mathcal{K}^{r,0}_{i-i', j-j'}$. -/
theorem rCenter_mul_polarKernelRR_eq (i i' j j' : Fin g.numZones)
    (hcos : ∀ tb ∈ Set.uIcc (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)),
      cos (tb - g.thetaCenter j) < 1)
    (hint1 : IntervalIntegrable (fun tb ↦ ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand1 (g.rCenter i) rb (tb - g.thetaCenter j))
      MeasureTheory.volume (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)))
    (hint0 : IntervalIntegrable (fun tb ↦ ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j))
      MeasureTheory.volume (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1))) :
    g.rCenter i * polarKernelRR g i i' j j' =
      (∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
        ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
          radialIntegrand1 (g.rCenter i) rb (tb - g.thetaCenter j)) -
      g.rCenter i' * polarKernelR0 g i i' j j' := by
  rw [polarKernelRR_def, polarKernelR0_def, mul_inv_cancel_left₀ (g.rCenter_pos i).ne',
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hint1 (hint0.const_mul _)]
  refine intervalIntegral.integral_congr fun tb htb ↦ ?_
  have hpt : ∀ rb, radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rCenter i') =
      radialIntegrand1 (g.rCenter i) rb (tb - g.thetaCenter j) -
        g.rCenter i' * radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := fun rb ↦ by
    rw [radialIntegrand0_def, radialIntegrand1_def]; ring
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun rb ↦ radialIntegrand1 (g.rCenter i) rb (tb - g.thetaCenter j))
      MeasureTheory.volume (g.rEdge i'.val) (g.rEdge (i'.val + 1)) :=
    (continuousOn_div_radialDenom (g.rCenter_pos i) (g.rEdge_pos i'.val).le
      (g.rEdge_pos (i'.val + 1)).le (hcos tb htb) (by fun_prop)).intervalIntegrable
  have hi0 : IntervalIntegrable (fun rb ↦ radialIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j))
      MeasureTheory.volume (g.rEdge i'.val) (g.rEdge (i'.val + 1)) :=
    (continuousOn_div_radialDenom (g.rCenter_pos i) (g.rEdge_pos i'.val).le
      (g.rEdge_pos (i'.val + 1)).le (hcos tb htb) (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 (hi0.const_mul _), intervalIntegral.integral_const_mul]

private noncomputable def sLo (d : ℤ) : ℝ := 2 * g.beta ^ (d + 1) / (1 + g.beta)
private noncomputable def sHi (d : ℤ) : ℝ := 2 * g.beta ^ d / (1 + g.beta)
private lemma radial_change_of_var_cell (i i' : Fin g.numZones) (f : ℝ → ℝ) :
    (g.rCenter i)⁻¹ * (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1), f (rb / g.rCenter i)) =
      ∫ s in sLo g ((i.val : ℤ) - (i'.val : ℤ))..sHi g ((i.val : ℤ) - (i'.val : ℤ)), f s := by
  have hr := g.rCenter_pos i
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun rb ↦ f (rb / g.rCenter i))
    (a := g.rEdge i'.val / g.rCenter i) (b := g.rEdge (i'.val + 1) / g.rCenter i) hr.ne'
  simp only [mul_div_cancel₀ _ hr.ne', smul_eq_mul, mul_div_cancel_left₀ _ hr.ne'] at hsub
  rw [← hsub, g.rEdge_div_rCenter i i', g.rEdge_succ_div_rCenter i i']; rfl
private lemma polarKernel_dimless_integrand0 (i i' : Fin g.numZones) (θ : ℝ) :
    (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1), radialIntegrand0 (g.rCenter i) rb θ) =
      ∫ s in sLo g ((i.val : ℤ) - (i'.val : ℤ))..sHi g ((i.val : ℤ) - (i'.val : ℤ)),
        radialIntegrand0 1 s θ := by
  have hr := g.rCenter_pos i
  have hfn : ∀ rb, radialIntegrand0 (g.rCenter i) rb θ =
      (g.rCenter i)⁻¹ * radialIntegrand0 1 (rb / g.rCenter i) θ := fun rb ↦ by
    have hs := radialIntegrand0_scale (r := g.rCenter i) (s := rb / g.rCenter i) (θ := θ) hr
    rw [mul_div_cancel₀ _ hr.ne'] at hs; simpa [one_div] using hs
  simp_rw [hfn, intervalIntegral.integral_const_mul]
  exact radial_change_of_var_cell g i i' (fun s ↦ radialIntegrand0 1 s θ)
private lemma theta_cell_shift_congr {j₁ j₁' j₂ j₂' : Fin g.numZones}
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) (f : ℝ → ℝ) :
    (∫ tb in g.thetaEdge j₁'.val..g.thetaEdge (j₁'.val + 1), f (tb - g.thetaCenter j₁)) =
      ∫ tb in g.thetaEdge j₂'.val..g.thetaEdge (j₂'.val + 1), f (tb - g.thetaCenter j₂) := by
  rw [intervalIntegral.integral_comp_sub_right f (g.thetaCenter j₁),
    intervalIntegral.integral_comp_sub_right f (g.thetaCenter j₂),
    g.thetaEdge_sub_thetaCenter j₁ j₁'.val, g.thetaEdge_sub_thetaCenter j₁ (j₁'.val + 1),
    g.thetaEdge_sub_thetaCenter j₂ j₂'.val, g.thetaEdge_sub_thetaCenter j₂ (j₂'.val + 1),
    show (j₁'.val : ℤ) - (j₁.val : ℤ) = (j₂'.val : ℤ) - (j₂.val : ℤ) by omega,
    show ((j₁'.val + 1 : ℕ) : ℤ) - (j₁.val : ℤ) = ((j₂'.val + 1 : ℕ) : ℤ) - (j₂.val : ℤ) by omega]

/-- Exact translation invariance of `polarKernelR0`: depends only on `(i - i', j - j')`. -/
theorem polarKernelR0_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelR0 g i₁ i₁' j₁ j₁' = polarKernelR0 g i₂ i₂' j₂ j₂' := by
  rw [polarKernelR0_def, polarKernelR0_def]; simp_rw [polarKernel_dimless_integrand0, hi]
  exact theta_cell_shift_congr g hj (fun u ↦ ∫ s in _.._, radialIntegrand0 1 s u)
/-- Exact translation invariance of `polarKernelRR`: depends only on `(i - i', j - j')`. -/
theorem polarKernelRR_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelRR g i₁ i₁' j₁ j₁' = polarKernelRR g i₂ i₂' j₂ j₂' := by
  have hrad : ∀ i i' : Fin g.numZones, ∀ θ, (g.rCenter i)⁻¹ *
      (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        radialIntegrand0 (g.rCenter i) rb θ * (rb - g.rCenter i')) =
      ∫ s in sLo g ((i.val : ℤ) - (i'.val : ℤ))..sHi g ((i.val : ℤ) - (i'.val : ℤ)),
        radialIntegrand0 1 s θ * (s - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))) := fun i i' θ ↦ by
    have hr := g.rCenter_pos i
    have hfn : ∀ rb, radialIntegrand0 (g.rCenter i) rb θ * (rb - g.rCenter i') =
        radialIntegrand0 1 (rb / g.rCenter i) θ *
          (rb / g.rCenter i - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))) := fun rb ↦ by
      have hs := radialIntegrand0_scale (r := g.rCenter i) (s := rb / g.rCenter i) (θ := θ) hr
      rw [mul_div_cancel₀ _ hr.ne'] at hs
      rw [hs, ← g.rCenter_div_rCenter i i']; field_simp [hr.ne']
    simp_rw [hfn]; exact radial_change_of_var_cell g i i'
      (fun s ↦ radialIntegrand0 1 s θ * (s - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))))
  rw [polarKernelRR_def, polarKernelRR_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]; simp_rw [hrad, hi]
  exact theta_cell_shift_congr g hj (fun u ↦ ∫ s in _.._, radialIntegrand0 1 s u *
    (s - g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ))))
/-- Exact translation invariance of `polarKernelRTheta`: depends only on `(i - i', j - j')`. -/
theorem polarKernelRTheta_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelRTheta g i₁ i₁' j₁ j₁' = polarKernelRTheta g i₂ i₂' j₂ j₂' := by
  have hsh : ∀ j j' : Fin g.numZones, ∀ tb, tb - g.thetaCenter j' =
      (tb - g.thetaCenter j) + (((j.val : ℤ) - (j'.val : ℤ) : ℤ) : ℝ) * g.dTheta := fun j j' tb ↦ by
    have hsub := g.thetaCenter_sub_thetaCenter j j'; push_cast at hsub ⊢; linarith
  rw [polarKernelRTheta_def, polarKernelRTheta_def]
  simp_rw [polarKernel_dimless_integrand0, hsh j₁ j₁', hsh j₂ j₂', hi, hj]
  exact theta_cell_shift_congr g hj (fun u ↦ (u + (((j₂.val : ℤ) - (j₂'.val : ℤ) : ℤ) : ℝ) *
    g.dTheta) * ∫ s in _.._, radialIntegrand0 1 s u)

/-- Discrete zeroth-moment radial force $F^{r,0}_{i,j}$. -/
noncomputable def polarForceR0 (σ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, σ i' j' * polarKernelR0 g i i' j j') +
    ∑ j' : Fin g.numZones, σInner j' * polarKernelR0Inner g i j j'
theorem polarForceR0_def (σ : Fin g.numZones → Fin g.numZones → ℝ) (σInner : Fin g.numZones → ℝ)
    (i j : Fin g.numZones) : polarForceR0 g σ σInner i j =
      (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, σ i' j' * polarKernelR0 g i i' j j') +
        ∑ j' : Fin g.numZones, σInner j' * polarKernelR0Inner g i j j' := rfl
/-- Discrete radial-slope force $F^{r,r}_{i,j}$ factoring out $r_i$. -/
noncomputable def polarForceRR (δr : Fin g.numZones → Fin g.numZones → ℝ)
    (δrInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  g.rCenter i * (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, δr i' j' * polarKernelRR g i i' j j')
    + g.rCenter i * ∑ j' : Fin g.numZones, δrInner j' * polarKernelRRInner g i j j'
theorem polarForceRR_def (δr : Fin g.numZones → Fin g.numZones → ℝ) (δrInner : Fin g.numZones → ℝ)
    (i j : Fin g.numZones) : polarForceRR g δr δrInner i j =
      g.rCenter i *
        (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, δr i' j' * polarKernelRR g i i' j j') +
      g.rCenter i * ∑ j' : Fin g.numZones, δrInner j' * polarKernelRRInner g i j j' := rfl
/-- Discrete azimuthal-slope radial force $F^{r,\theta}_{i,j}$. -/
noncomputable def polarForceRTheta (δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, δθ i' j' * polarKernelRTheta g i i' j j') +
    ∑ j' : Fin g.numZones, δθInner j' * polarKernelRThetaInner g i j j'
theorem polarForceRTheta_def (δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : polarForceRTheta g δθ δθInner i j =
      (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, δθ i' j' * polarKernelRTheta g i i' j j') +
        ∑ j' : Fin g.numZones, δθInner j' * polarKernelRThetaInner g i j j' := rfl
/-- Single-panel trapezoidal approximation to `polarKernelR0` using `polarH1`. -/
noncomputable def polarKernelR0Trap (i i' j j' : Fin g.numZones) : ℝ :=
  trapezoidalRule (fun tb ↦ polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
    polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j))
    (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1))
theorem polarKernelR0Trap_def (i i' j j' : Fin g.numZones) : polarKernelR0Trap g i i' j j' =
    trapezoidalRule (fun tb ↦ polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
      polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j))
      (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := rfl
/-- Single-panel trapezoidal approximation to `polarKernelRR` using `polarH2` and `polarH1`. -/
noncomputable def polarKernelRRTrap (i i' j j' : Fin g.numZones) : ℝ :=
  trapezoidalRule (fun tb ↦ polarH2 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
    polarH2 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j))
    (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) -
  (g.rCenter i' / g.rCenter i) * polarKernelR0Trap g i i' j j'
theorem polarKernelRRTrap_def (i i' j j' : Fin g.numZones) : polarKernelRRTrap g i i' j j' =
    trapezoidalRule (fun tb ↦ polarH2 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
      polarH2 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j))
      (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) -
    (g.rCenter i' / g.rCenter i) * polarKernelR0Trap g i i' j j' := rfl
/-- Unshifted trapezoidal formula printed in the source for $\mathcal{K}^{r,\theta}$. -/
noncomputable def polarKernelRThetaTrapPrinted (i i' j j' : Fin g.numZones) : ℝ :=
  trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j) *
    (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
      polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)))
    (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1))
theorem polarKernelRThetaTrapPrinted_def (i i' j j' : Fin g.numZones) :
    polarKernelRThetaTrapPrinted g i i' j j' = trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j) *
      (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
        polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)))
      (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := rfl
/-- Repaired single-panel trapezoidal approximation to `polarKernelRTheta` using
$(\bar{\theta} - \theta_{j'})$. -/
noncomputable def polarKernelRThetaTrapRepaired (i i' j j' : Fin g.numZones) : ℝ :=
  trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j') *
    (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
      polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)))
    (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1))
theorem polarKernelRThetaTrapRepaired_def (i i' j j' : Fin g.numZones) :
    polarKernelRThetaTrapRepaired g i i' j j' = trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j') *
      (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
        polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)))
      (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := rfl
/-- Exact shift identity: `polarKernelRThetaTrapRepaired` equals `polarKernelRThetaTrapPrinted`
plus $(\theta_j - \theta_{j'}) \mathcal{K}^{r,0,\mathrm{trap}}_{i-i', j-j'}$. -/
theorem polarKernelRThetaTrap_shift_eq (i i' j j' : Fin g.numZones) :
    polarKernelRThetaTrapRepaired g i i' j j' = polarKernelRThetaTrapPrinted g i i' j j' +
      (g.thetaCenter j - g.thetaCenter j') * polarKernelR0Trap g i i' j j' := by
  rw [polarKernelRThetaTrapRepaired_def, polarKernelRThetaTrapPrinted_def, polarKernelR0Trap_def,
    trapezoidalRule_def, trapezoidalRule_def, trapezoidalRule_def]; ring
end RadialKernels

private lemma polarH1_diff_neg_of_cos_nonpos {r a b θ : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a < b)
    (hcos : cos θ ≤ 0) : polarH1 (b / r) θ - polarH1 (a / r) θ < 0 := by
  have hcos1 : cos θ < 1 := lt_of_le_of_lt hcos zero_lt_one
  have hpos : ∀ rb, 0 < rb → 0 < -radialIntegrand0 r rb θ := fun rb hrb ↦ by
    have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb.le hr.le) hcos1
    rw [radialIntegrand0_def, neg_div, neg_neg, denom_rpow_eq_cube_polarDist hr hQ]
    exact div_pos (mul_pos hrb (by nlinarith))
      (mul_pos (pow_pos hr 3) (pow_pos (Real.sqrt_pos.mpr hQ) 3))
  have hneg_int : 0 < -(polarH1 (b / r) θ - polarH1 (a / r) θ) := by
    rw [← integral_radialIntegrand0 hr ha.le (ha.trans hab).le hcos1,
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_pos hab
      (((continuousOn_div_radialDenom hr ha.le (ha.trans hab).le
        hcos1 (by fun_prop)).neg).mono (by rw [Set.uIcc_of_le hab.le]))
      (fun _ hrb ↦ (hpos _ (lt_trans ha hrb.1)).le) ⟨b, ⟨hab.le, le_rfl⟩, hpos b (lt_trans ha hab)⟩
  linarith
private lemma exampleD2_thetaEdge_sub (k : ℕ) :
    PolarGrid.exampleD2.thetaEdge k - PolarGrid.exampleD2.thetaCenter ⟨0, by decide⟩ =
      ((2 * (k : ℝ) - 1) * pi) / 32 := by
  rw [PolarGrid.exampleD2.thetaEdge_sub_thetaCenter ⟨0, by decide⟩ k,
    PolarGrid.exampleD2.dTheta_def]
  change ((((k : ℤ) - (0 : ℤ) : ℤ) : ℝ) - 1 / 2) * (2 * pi / (32 : ℕ)) = _; push_cast; ring

/-- Counterexample on `PolarGrid.exampleD2` showing `polarKernelRThetaTrapPrinted` differs
strictly from `polarKernelRThetaTrapRepaired` for $j = 0, j' = 16$. -/
theorem polarKernelRThetaTrapPrinted_ne_repaired :
    let g := PolarGrid.exampleD2; let i : Fin g.numZones := ⟨0, by decide⟩
    let j : Fin g.numZones := ⟨0, by decide⟩; let j' : Fin g.numZones := ⟨16, by decide⟩
    polarKernelRThetaTrapPrinted g i i j j' ≠ polarKernelRThetaTrapRepaired g i i j j' := by
  intro g i j j' hEq
  have hprod : (g.thetaCenter j - g.thetaCenter j') * polarKernelR0Trap g i i j j' = 0 := by
    linarith [polarKernelRThetaTrap_shift_eq g i i j j']
  have hθne : g.thetaCenter j - g.thetaCenter j' ≠ 0 := by
    rw [g.thetaCenter_sub_thetaCenter j j']
    exact mul_ne_zero (by norm_num [j, j']) g.dTheta_pos.ne'
  have htrap_neg : polarKernelR0Trap g i i j j' < 0 := by
    rw [polarKernelR0Trap_def, trapezoidalRule_def]
    have hstep : 0 < (g.thetaEdge (j'.val + 1) - g.thetaEdge j'.val) / 2 := by
      rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
    have hcos_np : ∀ k : ℕ, 16 ≤ k → k ≤ 17 → cos (g.thetaEdge k - g.thetaCenter j) ≤ 0 := by
      intro k hk1 hk2; rw [exampleD2_thetaEdge_sub]
      have h1 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (k : ℝ) ≤ 17 := by exact_mod_cast hk2
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have hra := g.rEdge_pos i.val; have hrab := g.rEdge_strictMono (Nat.lt_succ_self _) i.isLt
    exact mul_neg_of_pos_of_neg hstep
      (add_neg (polarH1_diff_neg_of_cos_nonpos (g.rCenter_pos i) hra hrab
          (hcos_np 16 (by omega) (by omega)))
        (polarH1_diff_neg_of_cos_nonpos (g.rCenter_pos i) hra hrab
          (hcos_np 17 (by omega) (by omega))))
  exact (mul_ne_zero hθne htrap_neg.ne) hprod

/-! ### 4. Azimuthal Kernels: Exact Repaired Antiderivatives and Source Discrepancy Witnesses -/

/-- Azimuthal kernel integrand
$\bar{r}^2 \sin\theta / (\bar{r}^2 + r^2 - 2 r \bar{r} \cos\theta)^{3/2}$. -/
noncomputable def azimuthalIntegrand0 (r rb θ : ℝ) : ℝ :=
  rb ^ 2 * sin θ / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)
theorem azimuthalIntegrand0_def (r rb θ : ℝ) : azimuthalIntegrand0 r rb θ =
    rb ^ 2 * sin θ / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
@[simp, grind =] theorem azimuthalIntegrand0_apply (r rb θ : ℝ) : azimuthalIntegrand0 r rb θ =
    rb ^ 2 * sin θ / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2) := rfl
private lemma azimuthalIntegrand0_scale {r s θ : ℝ} (hr : 0 < r) :
    azimuthalIntegrand0 r (r * s) θ = (1 / r) * azimuthalIntegrand0 1 s θ := by
  rw [azimuthalIntegrand0_def, azimuthalIntegrand0_def, denom_scale_rpow hr,
    show s ^ 2 + 1 ^ 2 - 2 * 1 * s * cos θ = s ^ 2 + 1 - 2 * s * cos θ by ring]
  by_cases h0 : (s ^ 2 + 1 - 2 * s * cos θ) ^ ((3 : ℝ) / 2) = 0
  · simp [h0]
  · field_simp [hr.ne', h0]
private lemma hasDerivAt_const_div_mul_polarDist {F : ℝ → ℝ → ℝ} {r rb θ c : ℝ} (hr : 0 < r)
    (hrb : 0 ≤ rb) (hcos : cos θ < 1)
    (hF : ∀ t, cos t < 1 → HasDerivAt (fun u ↦ F u t) (c / (r * polarDist (rb / r) t)) rb) :
    HasDerivAt (fun t ↦ deriv (fun u ↦ F u t) rb)
      (-c * r * rb * sin θ / (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)) θ := by
  have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb hr.le) hcos
  have hFne := (Real.sqrt_pos.mpr hQ).ne'
  have hev : (fun t ↦ deriv (fun u ↦ F u t) rb) =ᶠ[nhds θ] (fun t ↦ c / (r * polarDist (rb / r) t))
    := ((Real.continuous_cos.tendsto θ).eventually (Iio_mem_nhds hcos)).mono fun t ht ↦
      (hF t ht).deriv
  refine (((hasDerivAt_const θ c).fun_div ((hasDerivAt_polarDist_theta hQ).const_mul r)
    (mul_ne_zero hr.ne' hFne)).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [denom_rpow_eq_cube_polarDist hr hQ]; field_simp [hr.ne', hFne]; ring

/-- Repaired dimensionless antiderivative for $\mathcal{K}^{\theta,0}$. -/
noncomputable def antiTheta0Dimless (r rb θ : ℝ) : ℝ :=
  -(polarDist (rb / r) θ + cos θ * log (-cos θ + rb / r + polarDist (rb / r) θ))
theorem antiTheta0Dimless_def (r rb θ : ℝ) : antiTheta0Dimless r rb θ =
    -(polarDist (rb / r) θ + cos θ * log (-cos θ + rb / r + polarDist (rb / r) θ)) := rfl
@[simp, grind =] theorem antiTheta0Dimless_apply (r rb θ : ℝ) : antiTheta0Dimless r rb θ =
    -(polarDist (rb / r) θ + cos θ * log (-cos θ + rb / r + polarDist (rb / r) θ)) := rfl
/-- Exact mixed partial derivative $\partial_\theta \partial_{\bar{r}} \text{antiTheta0Dimless}
= \text{azimuthalIntegrand0}$. -/
theorem hasDerivAt_deriv_rb_antiTheta0Dimless {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb)
    (hcos : cos θ < 1) : HasDerivAt (fun t ↦ deriv (fun u ↦ antiTheta0Dimless r u t) rb)
      (azimuthalIntegrand0 r rb θ) θ := by
  have h1 : ∀ t, cos t < 1 → HasDerivAt (fun u ↦ antiTheta0Dimless r u t)
      (-(rb / r) / (r * polarDist (rb / r) t)) rb := fun t ht ↦ by
    have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb hr.le) ht
    have hL := pos_neg_cos_add_add_polarDist (div_nonneg hrb hr.le) ht
    refine ((hasDerivAt_polarDist_div hQ).fun_add
      ((hasDerivAt_log_polarDist_div hQ hL).const_mul (cos t))).fun_neg.congr_deriv ?_
    have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
    field_simp [hr.ne', hFne]; ring
  refine (hasDerivAt_const_div_mul_polarDist hr hrb hcos h1).congr_deriv ?_
  rw [azimuthalIntegrand0_def]; field_simp [hr.ne']

/-- Dimensionless azimuthal kernel $\mathcal{K}^{\theta,0,\mathrm{dimless}}_{i-i', j-j'}$. -/
noncomputable def polarKernelTheta0Dimless (g : PolarGrid) (i i' j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelTheta0Dimless_def (g : PolarGrid) (i i' j j' : Fin g.numZones) :
    polarKernelTheta0Dimless g i i' j j' = ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := rfl
/-- Exact $(i - i', j - j')$-translation invariance of `polarKernelTheta0Dimless`. -/
theorem polarKernelTheta0Dimless_eq_of_sub_eq (g : PolarGrid)
    (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelTheta0Dimless g i₁ i₁' j₁ j₁' = polarKernelTheta0Dimless g i₂ i₂' j₂ j₂' := by
  have hrad : ∀ i i' : Fin g.numZones, ∀ θ, (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      azimuthalIntegrand0 (g.rCenter i) rb θ) =
      ∫ s in sLo g ((i.val : ℤ) - (i'.val : ℤ))..sHi g ((i.val : ℤ) - (i'.val : ℤ)),
        azimuthalIntegrand0 1 s θ := fun i i' θ ↦ by
    have hr := g.rCenter_pos i
    have hfn : ∀ rb, azimuthalIntegrand0 (g.rCenter i) rb θ =
        (g.rCenter i)⁻¹ * azimuthalIntegrand0 1 (rb / g.rCenter i) θ := fun rb ↦ by
      have hs := azimuthalIntegrand0_scale (r := g.rCenter i) (s := rb / g.rCenter i) (θ := θ) hr
      rw [mul_div_cancel₀ _ hr.ne'] at hs; simpa [one_div] using hs
    simp_rw [hfn, intervalIntegral.integral_const_mul]
    exact radial_change_of_var_cell g i i' (fun s ↦ azimuthalIntegrand0 1 s θ)
  rw [polarKernelTheta0Dimless_def, polarKernelTheta0Dimless_def]; simp_rw [hrad, hi]
  exact theta_cell_shift_congr g hj (fun u ↦ ∫ s in _.._, azimuthalIntegrand0 1 s u)

/-- Repaired radial antiderivative for $\mathcal{K}^{\theta,\theta}$. -/
noncomputable def antiThetaThetaRadialRepaired (r rb θ : ℝ) : ℝ :=
  r * sin θ * (log (-cos θ + rb / r + polarDist (rb / r) θ) +
    (rb / r - 2 * cos θ ^ 2 * (rb / r) + cos θ) / ((-1 + cos θ ^ 2) * polarDist (rb / r) θ))
theorem antiThetaThetaRadialRepaired_def (r rb θ : ℝ) : antiThetaThetaRadialRepaired r rb θ =
    r * sin θ * (log (-cos θ + rb / r + polarDist (rb / r) θ) +
      (rb / r - 2 * cos θ ^ 2 * (rb / r) + cos θ) /
        ((-1 + cos θ ^ 2) * polarDist (rb / r) θ)) := rfl
@[simp, grind =] theorem antiThetaThetaRadialRepaired_apply (r rb θ : ℝ) :
    antiThetaThetaRadialRepaired r rb θ = r * sin θ *
      (log (-cos θ + rb / r + polarDist (rb / r) θ) +
        (rb / r - 2 * cos θ ^ 2 * (rb / r) + cos θ) /
          ((-1 + cos θ ^ 2) * polarDist (rb / r) θ)) := rfl
/-- Exact radial derivative of `antiThetaThetaRadialRepaired` when $r > 0$ and
$\sin\theta \ne 0$. -/
theorem hasDerivAt_antiThetaThetaRadialRepaired {r rb θ : ℝ} (hr : 0 < r) (hsin : sin θ ≠ 0) :
    HasDerivAt (fun u ↦ antiThetaThetaRadialRepaired r u θ)
      (r * azimuthalIntegrand0 r rb θ) rb := by
  have hQ := polarDist_radicand_pos_of_sin_ne_zero (s := rb / r) hsin
  have hL := pos_neg_cos_add_add_polarDist_of_sin_ne_zero (s := rb / r) hsin
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) rb := by
    simpa using (hasDerivAt_id rb).div_const r
  have hFne := (Real.sqrt_pos.mpr hQ).ne'
  have hc1 : -1 + cos θ ^ 2 ≠ 0 := by linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hsin]
  refine (((hasDerivAt_log_polarDist_div hQ hL).fun_add
    (((hdiv.fun_sub (hdiv.const_mul (2 * cos θ ^ 2))).add_const (cos θ)).fun_div
      ((hasDerivAt_polarDist_div hQ).const_mul (-1 + cos θ ^ 2))
      (mul_ne_zero hc1 hFne))).const_mul (r * sin θ)).congr_deriv ?_
  rw [azimuthalIntegrand0_def, denom_rpow_eq_cube_polarDist hr hQ]; rw [← polarDist_def] at hFne
  field_simp [hr.ne', hFne, hc1]
  linear_combination -(cos θ ^ 2) * r_sq_mul_polarDist_sq (rb := rb) (θ := θ) hr.ne'

/-- Multiplying `polarKernelTheta0Dimless` by $r_i$ breaks $(i - i')$-invariance on
`PolarGrid.exampleD2`. -/
theorem polarKernelTheta0Scaled_not_shift_invariant :
    let g := PolarGrid.exampleD2; let i₀ : Fin g.numZones := ⟨0, by decide⟩
    let i₁ : Fin g.numZones := ⟨1, by decide⟩; let j : Fin g.numZones := ⟨0, by decide⟩
    let j' : Fin g.numZones := ⟨8, by decide⟩
    g.rCenter i₀ * polarKernelTheta0Dimless g i₀ i₀ j j' ≠
      g.rCenter i₁ * polarKernelTheta0Dimless g i₁ i₁ j j' := by
  intro g i₀ i₁ j j' hEq
  rw [← polarKernelTheta0Dimless_eq_of_sub_eq g i₀ i₀ i₁ i₁ j j' j j' rfl rfl] at hEq
  have hrc_lt : g.rCenter i₀ < g.rCenter i₁ := by
    rw [g.rCenter_def, g.rCenter_def]
    linarith [g.rEdge_strictMono (show (0 : ℕ) < 1 by omega) (by decide : 1 ≤ g.numZones),
      g.rEdge_strictMono (show (1 : ℕ) < 2 by omega) (by decide : 2 ≤ g.numZones)]
  set a := g.thetaEdge j'.val; set b := g.thetaEdge (j'.val + 1); set θj := g.thetaCenter j
  set r0 := g.rEdge i₀.val; set r1 := g.rEdge (i₀.val + 1); set rc := g.rCenter i₀
  have hta : a < b := by
    change g.thetaEdge j'.val < g.thetaEdge (j'.val + 1)
    rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
  have hsin : ∀ tb ∈ Set.Icc a b, 0 < sin (tb - θj) := fun tb htb ↦ by
    have hlo := exampleD2_thetaEdge_sub 8; have hhi := exampleD2_thetaEdge_sub 9
    push_cast at hlo hhi
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [htb.1, hlo, Real.pi_pos])
      (by linarith [htb.2, hhi, Real.pi_pos])
  have hra := g.rEdge_pos i₀.val; have hrab := g.rEdge_strictMono (Nat.lt_succ_self _) i₀.isLt
  have hrc := g.rCenter_pos i₀
  have hcont_az : ∀ tb ∈ Set.Icc a b,
      ContinuousOn (fun rb ↦ azimuthalIntegrand0 rc rb (tb - θj)) (Set.uIcc r0 r1) := fun tb htb ↦
    continuousOn_div_radialDenom hrc hra.le (hra.trans hrab).le
      (by nlinarith [Real.sin_sq_add_cos_sq (tb - θj), sq_pos_of_pos (hsin tb htb)]) (by fun_prop)
  have heval : ∀ tb ∈ Set.uIcc a b, (∫ rb in r0..r1, azimuthalIntegrand0 rc rb (tb - θj)) = rc⁻¹ *
      (antiThetaThetaRadialRepaired rc r1 (tb - θj) -
        antiThetaThetaRadialRepaired rc r0 (tb - θj)) := fun tb htb ↦ by
    rw [Set.uIcc_of_le hta.le] at htb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ _ ↦ hasDerivAt_antiThetaThetaRadialRepaired hrc (hsin tb htb).ne')
      (continuousOn_const.mul (hcont_az tb htb)).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc; rw [← hftc, inv_mul_cancel_left₀ hrc.ne']
  have hpos_in : ∀ tb ∈ Set.Icc a b, 0 < ∫ rb in r0..r1, azimuthalIntegrand0 rc rb (tb - θj) :=
    fun tb htb ↦ by
      have hpt : ∀ rb, 0 < rb → 0 < azimuthalIntegrand0 rc rb (tb - θj) := fun rb hrb ↦ by
        have hQ := polarDist_radicand_pos_of_sin_ne_zero (s := rb / rc) (hsin tb htb).ne'
        rw [azimuthalIntegrand0_def, denom_rpow_eq_cube_polarDist hrc hQ]
        exact div_pos (mul_pos (sq_pos_of_pos hrb) (hsin tb htb))
          (mul_pos (pow_pos hrc 3) (pow_pos (Real.sqrt_pos.mpr hQ) 3))
      exact intervalIntegral.integral_pos hrab ((hcont_az tb htb).mono (by rw [Set.uIcc_of_le
        hrab.le])) (fun _ hrb ↦ (hpt _ (lt_trans hra hrb.1)).le)
        ⟨r1, ⟨hrab.le, le_rfl⟩, hpt r1 (hra.trans hrab)⟩
  have hcont_att : ∀ rb : ℝ, ContinuousOn (fun tb ↦ antiThetaThetaRadialRepaired rc rb (tb - θj))
      (Set.Icc a b) := fun rb ↦ by
    unfold antiThetaThetaRadialRepaired polarDist
    refine (by fun_prop : Continuous (fun tb ↦ rc * sin (tb - θj))).continuousOn.mul
      ((ContinuousOn.log (by fun_prop : Continuous (fun tb ↦ -cos (tb - θj) + rb / rc +
          sqrt (1 + (rb / rc) ^ 2 - 2 * (rb / rc) * cos (tb - θj)))).continuousOn fun tb htb ↦
          (pos_neg_cos_add_add_polarDist_of_sin_ne_zero (hsin tb htb).ne').ne').add
        (ContinuousOn.div (by fun_prop : Continuous (fun tb ↦ rb / rc -
            2 * cos (tb - θj) ^ 2 * (rb / rc) + cos (tb - θj))).continuousOn
          (by fun_prop : Continuous (fun tb ↦ (-1 + cos (tb - θj) ^ 2) *
            sqrt (1 + (rb / rc) ^ 2 - 2 * (rb / rc) * cos (tb - θj)))).continuousOn fun tb htb ↦
          mul_ne_zero (by linarith [Real.sin_sq_add_cos_sq (tb - θj), sq_pos_of_pos (hsin tb htb)])
            (polarDist_pos_of_sin_ne_zero (hsin tb htb).ne').ne'))
  have hKpos : 0 < polarKernelTheta0Dimless g i₀ i₀ j j' := by
    rw [polarKernelTheta0Dimless_def, intervalIntegral.integral_congr heval]
    refine intervalIntegral.integral_pos hta
      (continuousOn_const.mul ((hcont_att _).sub (hcont_att _))) ?_ ?_
    · intro tb htb; rw [← heval tb (by rw [Set.uIcc_of_le hta.le]; exact ⟨htb.1.le, htb.2⟩)]
      exact (hpos_in tb ⟨htb.1.le, htb.2⟩).le
    · refine ⟨a, ⟨le_rfl, hta.le⟩, ?_⟩
      rw [← heval a (by rw [Set.uIcc_of_le hta.le]; exact ⟨le_rfl, hta.le⟩)]
      exact hpos_in a ⟨le_rfl, hta.le⟩
  linarith [mul_lt_mul_of_pos_right hrc_lt hKpos]

/-- Printed antiderivative for $\mathcal{K}^{\theta,0}$ carrying $\bar{r}/r_i$ instead of
$\cos(\bar{\theta}-\theta_j)$. -/
noncomputable def antiTheta0Printed (r rb θ : ℝ) : ℝ :=
  -r * (polarDist (rb / r) θ + (rb / r) * log (-cos θ + rb / r + polarDist (rb / r) θ))
theorem antiTheta0Printed_def (r rb θ : ℝ) : antiTheta0Printed r rb θ =
    -r * (polarDist (rb / r) θ + (rb / r) * log (-cos θ + rb / r + polarDist (rb / r) θ)) := rfl

private lemma azimuthalIntegrand0_one_one_pi_div_two_pos :
    0 < 1 * azimuthalIntegrand0 1 1 (pi / 2) := by
  rw [one_mul, azimuthalIntegrand0_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num; positivity
private lemma polarDist_one_pi_div_two : polarDist 1 (pi / 2) = sqrt 2 := by
  rw [polarDist_def, Real.cos_pi_div_two]; norm_num
private lemma polarDist_radicand_one_pi_div_two_pos :
    0 < 1 + (1 : ℝ) ^ 2 - 2 * 1 * cos (pi / 2) := by rw [Real.cos_pi_div_two]; norm_num
private lemma eventually_cos_lt_one_pi_div_two : ∀ᶠ t in nhds (pi / 2), cos t < 1 :=
  (Real.continuous_cos.tendsto (pi / 2)).eventually
    (Iio_mem_nhds (by rw [Real.cos_pi_div_two]; norm_num))

/-- Counterexample showing `antiTheta0Printed` fails to differentiate to $r \cdot
\text{azimuthalIntegrand0}$ at $(1, 1, \pi/2)$. -/
theorem antiTheta0Printed_mixed_deriv_ne :
    deriv (fun t ↦ deriv (fun u ↦ antiTheta0Printed 1 u t) 1) (pi / 2) ≠
      1 * azimuthalIntegrand0 1 1 (pi / 2) := by
  have hev : (fun t ↦ deriv (fun u ↦ antiTheta0Printed 1 u t) 1) =ᶠ[nhds (pi / 2)]
      (fun t ↦ -((2 - cos t) / polarDist 1 t + log (-cos t + 1 + polarDist 1 t))) :=
    eventually_cos_lt_one_pi_div_two.mono fun t ht ↦ by
      have hQ := polarDist_radicand_pos_of_cos_lt_one (s := (1 : ℝ)) zero_le_one ht
      have hL := pos_neg_cos_add_add_polarDist (s := (1 : ℝ)) zero_le_one ht
      have hsum := ((hasDerivAt_polarDist_s hQ).fun_add
        ((hasDerivAt_id (1 : ℝ)).fun_mul (hasDerivAt_log_polarDist_s hQ hL))).const_mul (-(1 : ℝ))
      have hfn : (fun u ↦ -(1 : ℝ) * (polarDist u t + id u * log (-cos t + u + polarDist u t))) =
          (fun u ↦ antiTheta0Printed 1 u t) := by ext u; rw [antiTheta0Printed_def]; simp
      rw [hfn] at hsum; refine (hsum.congr_deriv ?_).deriv
      have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
      simp only [id_eq]; field_simp [hFne]; ring_nf
  have hFth := hasDerivAt_polarDist_theta polarDist_radicand_one_pi_div_two_pos
  have hnum : HasDerivAt (fun t ↦ 2 - cos t) (sin (pi / 2)) (pi / 2) := by
    simpa using (hasDerivAt_const (pi / 2) (2 : ℝ)).fun_sub (Real.hasDerivAt_cos (pi / 2))
  have h1 : HasDerivAt (fun t ↦ -cos t + 1) (sin (pi / 2)) (pi / 2) := by
    simpa using (Real.hasDerivAt_cos (pi / 2)).fun_neg.add_const 1
  have htot := ((hnum.fun_div hFth (by rw [polarDist_one_pi_div_two]; positivity)).fun_add
    ((h1.fun_add hFth).log (pos_neg_cos_add_add_polarDist (s := (1 : ℝ)) zero_le_one
      (by rw [Real.cos_pi_div_two]; norm_num)).ne')).fun_neg
  have hval : deriv (fun t ↦ deriv (fun u ↦ antiTheta0Printed 1 u t) 1) (pi / 2) =
      -(1 / sqrt 2) := by
    rw [hev.deriv_eq, htot.deriv, Real.cos_pi_div_two, Real.sin_pi_div_two,
      polarDist_one_pi_div_two]
    have hs2 : sqrt 2 ≠ 0 := by positivity
    have hs2_1 : 1 + sqrt 2 ≠ 0 := by positivity
    field_simp [hs2, hs2_1]
    linear_combination -(1 + sqrt 2) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos : (0 : ℝ) < 1 / sqrt 2 := by positivity
  rw [hval]; linarith [azimuthalIntegrand0_one_one_pi_div_two_pos]

/-- Repaired antiderivative for $\mathcal{K}^{\theta,r}$ carrying $-r^2$ on both terms. -/
noncomputable def antiThetaRRepaired (r rb θ : ℝ) : ℝ :=
  -r ^ 2 * (-1 + rb / (2 * r) + (3 / 2) * cos θ) * polarDist (rb / r) θ -
    r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ) * log (-cos θ + rb / r + polarDist (rb / r) θ)
theorem antiThetaRRepaired_def (r rb θ : ℝ) : antiThetaRRepaired r rb θ =
    -r ^ 2 * (-1 + rb / (2 * r) + (3 / 2) * cos θ) * polarDist (rb / r) θ -
      r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ) *
        log (-cos θ + rb / r + polarDist (rb / r) θ) := rfl
@[simp, grind =] theorem antiThetaRRepaired_apply (r rb θ : ℝ) : antiThetaRRepaired r rb θ =
    -r ^ 2 * (-1 + rb / (2 * r) + (3 / 2) * cos θ) * polarDist (rb / r) θ -
      r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ) *
        log (-cos θ + rb / r + polarDist (rb / r) θ) := rfl
/-- Exact radial derivative $\partial_{\bar{r}}$ of `antiThetaRRepaired`. -/
theorem hasDerivAt_rb_antiThetaRRepaired {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb)
    (hcos : cos θ < 1) : HasDerivAt (fun u ↦ antiThetaRRepaired r u θ)
      (-(rb * (rb - r)) / (r * polarDist (rb / r) θ)) rb := by
  have hQ := polarDist_radicand_pos_of_cos_lt_one (div_nonneg hrb hr.le) hcos
  have hL := pos_neg_cos_add_add_polarDist (div_nonneg hrb hr.le) hcos
  have hlin : HasDerivAt (fun u ↦ -1 + u / (2 * r)) (1 / (2 * r)) rb := by
    simpa using (hasDerivAt_const rb (-1 : ℝ)).fun_add
      (by simpa using (hasDerivAt_id rb).div_const (2 * r))
  refine ((((hlin.add_const ((3 / 2) * cos θ)).const_mul (-r ^ 2)).fun_mul
    (hasDerivAt_polarDist_div hQ)).fun_sub ((hasDerivAt_log_polarDist_div hQ hL).const_mul
      (r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ)))).congr_deriv ?_
  have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
  field_simp [hr.ne', hFne]; nlinarith [r_sq_mul_polarDist_sq (rb := rb) (θ := θ) hr.ne']
/-- Exact mixed partial derivative of `antiThetaRRepaired`. -/
theorem hasDerivAt_deriv_rb_antiThetaRRepaired {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb)
    (hcos : cos θ < 1) : HasDerivAt (fun t ↦ deriv (fun u ↦ antiThetaRRepaired r u t) rb)
      (r * rb ^ 2 * (rb - r) * sin θ /
        (rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ) ^ ((3 : ℝ) / 2)) θ := by
  refine (hasDerivAt_const_div_mul_polarDist hr hrb hcos
    (fun _ ht ↦ hasDerivAt_rb_antiThetaRRepaired hr hrb ht)).congr_deriv ?_; ring

/-- Printed antiderivative for $\mathcal{K}^{\theta,r}$ carrying $-r$ on the first term and
$-r^2$ on the second term. -/
noncomputable def antiThetaRPrinted (r rb θ : ℝ) : ℝ :=
  -r * (-1 + rb / (2 * r) + (3 / 2) * cos θ) * polarDist (rb / r) θ -
    r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ) * log (-cos θ + rb / r + polarDist (rb / r) θ)
theorem antiThetaRPrinted_def (r rb θ : ℝ) : antiThetaRPrinted r rb θ =
    -r * (-1 + rb / (2 * r) + (3 / 2) * cos θ) * polarDist (rb / r) θ -
      r ^ 2 * ((3 / 2) * cos θ ^ 2 - 1 / 2 - cos θ) *
        log (-cos θ + rb / r + polarDist (rb / r) θ) := rfl
/-- Counterexample showing `antiThetaRPrinted` has nonzero mixed partial derivative
$-5/(4\sqrt{2})$ at $(2, 2, \pi/2)$, whereas the target integrand vanishes there. -/
theorem antiThetaRPrinted_mixed_deriv_ne :
    deriv (fun t ↦ deriv (fun u ↦ antiThetaRPrinted 2 u t) 2) (pi / 2) ≠
      2 * (2 : ℝ) ^ 2 * (2 - 2) * sin (pi / 2) /
        ((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 - 2 * 2 * 2 * cos (pi / 2)) ^ ((3 : ℝ) / 2) := by
  have hev : (fun t ↦ deriv (fun u ↦ antiThetaRPrinted 2 u t) 2) =ᶠ[nhds (pi / 2)]
      (fun t ↦ (1 / 2 + cos t - (3 / 2) * cos t ^ 2) / polarDist 1 t) :=
    eventually_cos_lt_one_pi_div_two.mono fun t ht ↦ by
      have hrep : HasDerivAt (fun u ↦ antiThetaRRepaired 2 u t) 0 2 := by
        simpa using hasDerivAt_rb_antiThetaRRepaired (r := 2) (rb := 2) two_pos (by norm_num) ht
      have hQ : 0 < 1 + (2 / 2 : ℝ) ^ 2 - 2 * (2 / 2 : ℝ) * cos t := by
        simpa using polarDist_radicand_pos_of_cos_lt_one zero_le_one ht
      have hlin : HasDerivAt (fun u : ℝ ↦ -1 + u / (2 * 2)) (1 / (2 * 2)) (2 : ℝ) := by
        simpa using (hasDerivAt_const (2 : ℝ) (-1 : ℝ)).fun_add
          (by simpa using (hasDerivAt_id (2 : ℝ)).div_const (2 * 2))
      have htot := hrep.fun_add (((hlin.add_const ((3 / 2) * cos t)).const_mul 2).fun_mul
        (hasDerivAt_polarDist_div hQ))
      have hfn : (fun u ↦ antiThetaRRepaired 2 u t + 2 * (-1 + u / (2 * 2) + (3 / 2) * cos t) *
          polarDist (u / 2) t) = (fun u ↦ antiThetaRPrinted 2 u t) := by
        ext u; rw [antiThetaRRepaired_def, antiThetaRPrinted_def]; ring
      rw [hfn] at htot; refine (htot.congr_deriv ?_).deriv; rw [show (2 : ℝ) / 2 = 1 by norm_num]
      have hFne := (polarDist_pos_of_cos_lt_one (s := (1 : ℝ)) zero_le_one ht).ne'
      field_simp [hFne]; linarith [polarDist_sq 1 t]
  have h1 : HasDerivAt (fun t ↦ 1 / 2 + cos t) (-sin (pi / 2)) (pi / 2) := by
    simpa using (hasDerivAt_const (pi / 2) (1 / 2 : ℝ)).fun_add (Real.hasDerivAt_cos (pi / 2))
  have hsq : HasDerivAt (fun t ↦ cos t ^ 2) (2 * cos (pi / 2) * (-sin (pi / 2))) (pi / 2) := by
    simpa [Pi.pow_def] using (Real.hasDerivAt_cos (pi / 2)).pow 2
  have hquot := (h1.fun_sub (hsq.const_mul (3 / 2))).fun_div
    (hasDerivAt_polarDist_theta polarDist_radicand_one_pi_div_two_pos)
    (by rw [polarDist_one_pi_div_two]; positivity)
  have hval : deriv (fun t ↦ deriv (fun u ↦ antiThetaRPrinted 2 u t) 2) (pi / 2) =
      -(5 / (4 * sqrt 2)) := by
    rw [hev.deriv_eq, hquot.deriv, Real.cos_pi_div_two, Real.sin_pi_div_two,
      polarDist_one_pi_div_two]
    have hs2 : sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hzero : 2 * (2 : ℝ) ^ 2 * (2 - 2) * sin (pi / 2) /
      ((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 - 2 * 2 * 2 * cos (pi / 2)) ^ ((3 : ℝ) / 2) = 0 := by simp
  have hpos : (0 : ℝ) < 5 / (4 * sqrt 2) := by positivity
  rw [hval, hzero]; linarith

/-- Printed radial antiderivative for $\mathcal{K}^{\theta,\theta}$ in the source. -/
noncomputable def antiThetaThetaRadialPrinted (r rb θ : ℝ) : ℝ :=
  r / (-1 + cos θ ^ 2) * (sin θ * (rb / r - 2 * cos θ ^ 2 * (rb / r) + cos θ) +
    (cos θ ^ 2 - sin θ) * log (-cos θ + rb / r + polarDist (rb / r) θ))
theorem antiThetaThetaRadialPrinted_def (r rb θ : ℝ) : antiThetaThetaRadialPrinted r rb θ =
    r / (-1 + cos θ ^ 2) * (sin θ * (rb / r - 2 * cos θ ^ 2 * (rb / r) + cos θ) +
      (cos θ ^ 2 - sin θ) * log (-cos θ + rb / r + polarDist (rb / r) θ)) := rfl
/-- Counterexample showing `antiThetaThetaRadialPrinted` has $\bar{r}$-derivative
$-1 + 1/\sqrt{2} < 0$ at $(1, 1, \pi/2)$ whereas the target integrand is positive. -/
theorem antiThetaThetaRadialPrinted_deriv_ne :
    deriv (fun u ↦ antiThetaThetaRadialPrinted 1 u (pi / 2)) 1 ≠
      1 * azimuthalIntegrand0 1 1 (pi / 2) := by
  have hfn : (fun u ↦ antiThetaThetaRadialPrinted 1 u (pi / 2)) =
      (fun u ↦ -u + log (-cos (pi / 2) + u + polarDist u (pi / 2))) := by
    ext u; rw [antiThetaThetaRadialPrinted_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp; ring
  have hderiv : HasDerivAt (fun u ↦ -u + log (-cos (pi / 2) + u + polarDist u (pi / 2)))
      (-1 + 1 / polarDist 1 (pi / 2)) 1 :=
    (hasDerivAt_id (1 : ℝ)).fun_neg.fun_add
      (hasDerivAt_log_polarDist_s polarDist_radicand_one_pi_div_two_pos
        (pos_neg_cos_add_add_polarDist (s := (1 : ℝ)) zero_le_one
          (by rw [Real.cos_pi_div_two]; norm_num)))
  rw [hfn, hderiv.deriv, polarDist_one_pi_div_two]
  have hlt1 : (1 : ℝ) < sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith [(div_lt_one (by positivity)).mpr hlt1, azimuthalIntegrand0_one_one_pi_div_two_pos]

end Papers.arxiv_1210_1912

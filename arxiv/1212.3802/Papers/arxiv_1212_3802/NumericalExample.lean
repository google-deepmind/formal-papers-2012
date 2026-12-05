module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_1212_3802.IndexOneIAE
public import Papers.arxiv_1212_3802.IndirectConvergence
public import Papers.arxiv_1212_3802.ProjectionMethod
public import Papers.arxiv_1212_3802.ShiftedLegendre

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Index-1 Trigonometric System and Spectral Best-Approximation Decay

This module formalizes under standard Lean axioms the numerical benchmark system, the
shifted-Legendre spectral best-approximation analysis, and the end-to-end indirect Galerkin
factorial convergence rates from Section 4 of B. Shiri, *Galerkin method for linear
Integral-Algebraic Equations of index $1$*, `arXiv:1212.3802v1`:

1. **Exact kernel and forcing data**: the polynomial Volterra kernels
   $k^{11}(t, s) = s + t$, $k^{12}(t, s) = s^2 + t^2$, $k^{21}(t, s) = s - t^2$,
   $k^{22}(t, s) = s + t + 1$ and smooth trigonometric right-hand sides $f_1, f_2$.
2. **Joint regularity, differential index $1$, and variable diagonal ratio**: $C^\infty$ and $C^1$
   regularity on $[0, T]$ and on the Volterra triangle $\mathbb{D}$, compatibility $f_2(0) = 0$,
   uniform diagonal lower bound $|k^{22}(t, t)| = 2t + 1 \ge 1$ on $[0, T]$, exact Gear
   differential index $1$, and non-constancy of the diagonal ratio
   $k^{21}(t, t) / k^{22}(t, t) = (t - t^2) / (2t + 1)$ on $[0, T]$ for every $T > 0$.
3. **Closed-form analytical solution and global uniqueness**: closed-form Volterra antiderivatives
   certifying $\mathcal{K}(\sin, \cos)(t) = (f_1(t), f_2(t))$ for all $t \in \mathbb{R}$, exact
   satisfaction of the semi-explicit IAE, indirect Volterra system, and substituted second-kind
   Fredholm--Volterra system on $[0, T]$, and uniqueness of $(\sin, \cos)$ among all continuous
   solutions on $[0, T]$.
4. **Polynomial exactness and super-exponential shifted-Legendre best-approximation decay**:
   inclusion of all polynomials of degree $< n$ inside the $n$-dimensional shifted-Legendre
   Galerkin subspace $X_n \subset L^2[0, T]$, $L^2$-to-uniform best-approximation bounds,
   midpoint Lagrange--Taylor factorial bounds
   $\|\sin - P_n \sin\|_{L^2[0, T]} \le \sqrt{T}\,(T / 2)^n / n! \le \sqrt{T}\,T^n / n!$ and
   $\|\cos - P_n \cos\|_{L^2[0, T]} \le \sqrt{T}\,(T / 2)^n / n! \le \sqrt{T}\,T^n / n!$, coupled
   product-space decay in $(L^2[0, T])^2$, and super-exponential convergence
   $R^n \|u - P_n u\| \to 0$ for every $R \ge 0$.
5. **End-to-end indirect Galerkin factorial convergence**: combining Theorem 3.4 with the exact
   solution $(\sin, \cos)$ and shifted-Legendre Taylor bounds yields unique discrete solvability,
   two-sided `Metric.infDist` quasi-optimality, explicit factorial $L^2$ error bounds
   $c_2 \sqrt{2T}\,(T / 2)^n / n!$, `Asymptotics.IsTheta` best-approximation equivalence, and
   super-exponential convergence for both the substituted Fredholm--Volterra indirect Galerkin
   method and the repaired indirect Galerkin method despite the non-constant diagonal ratio.

## Main declarations

* Benchmark data: `example1K11`, `example1K12`, `example1K21`, `example1K22`, `example1F1`,
  `example1F2`.
* Intended-domain regularity & index $1$: `contDiffOn_example1F1`, `contDiffOn_example1F2`,
  `example1F2_zero`, `contDiffOn_example1K11`, `contDiffOn_example1K12`, `contDiffOn_example1K21`,
  `contDiffOn_example1K22`, `example1K22_diag_ge_one`, `abs_example1K22_diag_ge_one`,
  `hasIAEIndex_one_example1`, `not_const_diagRatio_example1`, `partialT_example1K21`,
  `partialT_example1K22`.
* Analytical solution & uniqueness: `integral_example1_row1_sin_cos`,
  `integral_example1_row2_sin_cos`, `iaeDirectOp_example1_sin_cos`,
  `isSemiExplicitIAESolution_example1`, `isIndirectVolterraSolution_example1`,
  `isSubstitutedVolterraSolution_example1`, `eqOn_sin_cos_of_isSemiExplicitIAESolution_example1`.
* Shifted-Legendre best-approximation decay: `toL2Icc_eval_mem_galerkinSubspace`,
  `norm_toL2Icc_sub_galerkinProj_le_of_poly_approx`,
  `norm_toL2Icc_sub_galerkinProj_le_of_iteratedDeriv_le`, `example1SinL2`, `example1CosL2`,
  `example1ExactL2`, `norm_sin_sub_galerkinProj_le_half_pow`, `norm_sin_sub_galerkinProj_le`,
  `norm_cos_sub_galerkinProj_le_half_pow`, `norm_cos_sub_galerkinProj_le`,
  `norm_example1ExactL2_sub_prodProj_le`, `norm_example1ExactL2_sub_galerkinProj_prodBasis_le`,
  `tendsto_pow_mul_norm_sin_sub_galerkinProj`, `tendsto_pow_mul_norm_cos_sub_galerkinProj`.
* End-to-end indirect Galerkin factorial convergence:
  `example1_inf_galerkin_factorial_convergence`,
  `example1_repaired_e3ac_galerkin_factorial_convergence`.

## Source correspondence

* `galer.tex`, §4, Example 1 (lines 371--384): `example1K11`,
  `example1K12`, `example1K21`, `example1K22`, `example1F1`, `example1F2`,
  `hasIAEIndex_one_example1`, `not_const_diagRatio_example1`, `iaeDirectOp_example1_sin_cos`,
  `isSemiExplicitIAESolution_example1`, `isIndirectVolterraSolution_example1`,
  `isSubstitutedVolterraSolution_example1`, `eqOn_sin_cos_of_isSemiExplicitIAESolution_example1`.
* `galer.tex`, §4, Table 3 (`\label{T7}`, lines 346--355 and
  380--382): `toL2Icc_eval_mem_galerkinSubspace`,
  `norm_toL2Icc_sub_galerkinProj_le_of_poly_approx`, `norm_sin_sub_galerkinProj_le_half_pow`,
  `norm_sin_sub_galerkinProj_le`, `norm_cos_sub_galerkinProj_le_half_pow`,
  `norm_cos_sub_galerkinProj_le`, `norm_example1ExactL2_sub_prodProj_le`,
  `norm_example1ExactL2_sub_galerkinProj_prodBasis_le`.
* `galer.tex`, §4, Table 2 (`\label{T6}`, lines 331--344) and
  Figures 2--3 (lines 380--409): `example1_inf_galerkin_factorial_convergence`,
  `example1_repaired_e3ac_galerkin_factorial_convergence`.

## Formalization Notes

* In `arXiv:1212.3802v1`, §4, Example 1 (`galer.tex`, line 374), the $(2, 2)$ kernel entry of the
  $2 \times 2$ semi-explicit system is printed with typographical subscript $k^{31} = s + t + 1$
  in place of $k^{22} = s + t + 1$. Defining `example1K22 (t s : ℝ) := s + t + 1` yields the exact
  analytical identity `iaeDirectOp_example1_sin_cos` for $(x(t), y(t)) = (\sin t, \cos t)$ across
  all $t \in \mathbb{R}$, whereas omitting $k^{22}$ (`k₂₂ = 0`) violates the second component at
  $t = \pi$ (`example1_row2_discrepancy_zero_k22`).
-/

public section

open Filter MeasureTheory Metric Polynomial Set intervalIntegral
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1212_3802

/-! ### 1. Exact Kernel and Forcing Data of the Trigonometric Benchmark IAE -/

/-- The $(1, 1)$ Volterra kernel $k^{11}(t, s) = s + t$ of the trigonometric benchmark system. -/
def example1K11 (t s : ℝ) : ℝ := s + t
theorem example1K11_def : example1K11 = fun t s : ℝ ↦ s + t := by rfl
@[simp, grind =] theorem example1K11_apply (t s : ℝ) : example1K11 t s = s + t := by rfl

/-- The $(1, 2)$ Volterra kernel $k^{12}(t, s) = s^2 + t^2$ of the trigonometric benchmark
system. -/
def example1K12 (t s : ℝ) : ℝ := s ^ 2 + t ^ 2
theorem example1K12_def : example1K12 = fun t s : ℝ ↦ s ^ 2 + t ^ 2 := by rfl
@[simp, grind =] theorem example1K12_apply (t s : ℝ) : example1K12 t s = s ^ 2 + t ^ 2 := by rfl

/-- The $(2, 1)$ Volterra kernel $k^{21}(t, s) = s - t^2$ of the trigonometric benchmark system. -/
def example1K21 (t s : ℝ) : ℝ := s - t ^ 2
theorem example1K21_def : example1K21 = fun t s : ℝ ↦ s - t ^ 2 := by rfl
@[simp, grind =] theorem example1K21_apply (t s : ℝ) : example1K21 t s = s - t ^ 2 := by rfl

/-- The $(2, 2)$ Volterra kernel $k^{22}(t, s) = s + t + 1$ of the trigonometric benchmark
system. -/
def example1K22 (t s : ℝ) : ℝ := s + t + 1
theorem example1K22_def : example1K22 = fun t s : ℝ ↦ s + t + 1 := by rfl
@[simp, grind =] theorem example1K22_apply (t s : ℝ) : example1K22 t s = s + t + 1 := by rfl

/-- First forcing component $f_1(t) = -t - 2 (\sin t) t^2 + 2 \sin t$ of the trigonometric
benchmark system. -/
noncomputable def example1F1 (t : ℝ) : ℝ := -t - 2 * Real.sin t * t ^ 2 + 2 * Real.sin t
theorem example1F1_def :
    example1F1 = fun t : ℝ ↦ -t - 2 * Real.sin t * t ^ 2 + 2 * Real.sin t := by rfl
@[simp, grind =] theorem example1F1_apply (t : ℝ) :
    example1F1 t = -t - 2 * Real.sin t * t ^ 2 + 2 * Real.sin t := by rfl

/-- Second forcing component
$f_2(t) = t^2 - 2 \sin t + (\cos t) t - (\cos t) t^2 + 1 - \cos t - 2 (\sin t) t$ of the
trigonometric benchmark system. -/
noncomputable def example1F2 (t : ℝ) : ℝ :=
  t ^ 2 - 2 * Real.sin t + Real.cos t * t - Real.cos t * t ^ 2 + 1 - Real.cos t -
    2 * Real.sin t * t
theorem example1F2_def :
    example1F2 = fun t : ℝ ↦
      t ^ 2 - 2 * Real.sin t + Real.cos t * t - Real.cos t * t ^ 2 + 1 - Real.cos t -
        2 * Real.sin t * t := by rfl
@[simp, grind =] theorem example1F2_apply (t : ℝ) :
    example1F2 t =
      t ^ 2 - 2 * Real.sin t + Real.cos t * t - Real.cos t * t ^ 2 + 1 - Real.cos t -
        2 * Real.sin t * t := by rfl

/-! ### 2. Smoothness, Differential Index 1, and Non-Constant Diagonal Ratio on `[0, T]` -/

/-- Smoothness of `example1F1` of all orders on $\mathbb{R}$. -/
theorem contDiff_example1F1 {n : WithTop ℕ∞} : ContDiff ℝ n example1F1 := by
  rw [example1F1_def]; fun_prop

/-- Continuous differentiability of `example1F1` on $[0, T]$. -/
theorem contDiffOn_example1F1 {T : ℝ} : ContDiffOn ℝ 1 example1F1 (Icc 0 T) :=
  contDiff_example1F1.contDiffOn

/-- Smoothness of `example1F2` of all orders on $\mathbb{R}$. -/
theorem contDiff_example1F2 {n : WithTop ℕ∞} : ContDiff ℝ n example1F2 := by
  rw [example1F2_def]; fun_prop

/-- Continuous differentiability of `example1F2` on $[0, T]$. -/
theorem contDiffOn_example1F2 {T : ℝ} : ContDiffOn ℝ 1 example1F2 (Icc 0 T) :=
  contDiff_example1F2.contDiffOn

/-- `example1F1` vanishes at $t = 0$. -/
theorem example1F1_zero : example1F1 0 = 0 := by simp

/-- Compatibility condition $f_2(0) = 0$ for the algebraic constraint at $t = 0$. -/
theorem example1F2_zero : example1F2 0 = 0 := by simp

/-- Smoothness of `Function.uncurry example1K11` on $\mathbb{R}^2$. -/
theorem contDiff_uncurry_example1K11 {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry example1K11) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 + p.1); fun_prop

/-- Continuous differentiability of `example1K11` on the Volterra triangle $\mathbb{D}$. -/
theorem contDiffOn_example1K11 {T : ℝ} :
    ContDiffOn ℝ 1 (Function.uncurry example1K11) (iaeTriangle T) :=
  contDiff_uncurry_example1K11.contDiffOn

/-- Smoothness of `Function.uncurry example1K12` on $\mathbb{R}^2$. -/
theorem contDiff_uncurry_example1K12 {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry example1K12) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 ^ 2 + p.1 ^ 2); fun_prop

/-- Continuous differentiability of `example1K12` on the Volterra triangle $\mathbb{D}$. -/
theorem contDiffOn_example1K12 {T : ℝ} :
    ContDiffOn ℝ 1 (Function.uncurry example1K12) (iaeTriangle T) :=
  contDiff_uncurry_example1K12.contDiffOn

/-- Smoothness of `Function.uncurry example1K21` on $\mathbb{R}^2$. -/
theorem contDiff_uncurry_example1K21 {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry example1K21) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2); fun_prop

/-- Continuous differentiability of `example1K21` on the Volterra triangle $\mathbb{D}$. -/
theorem contDiffOn_example1K21 {T : ℝ} :
    ContDiffOn ℝ 1 (Function.uncurry example1K21) (iaeTriangle T) :=
  contDiff_uncurry_example1K21.contDiffOn

/-- Smoothness of `Function.uncurry example1K22` on $\mathbb{R}^2$. -/
theorem contDiff_uncurry_example1K22 {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry example1K22) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 + p.1 + 1); fun_prop

/-- Continuous differentiability of `example1K22` on the Volterra triangle $\mathbb{D}$. -/
theorem contDiffOn_example1K22 {T : ℝ} :
    ContDiffOn ℝ 1 (Function.uncurry example1K22) (iaeTriangle T) :=
  contDiff_uncurry_example1K22.contDiffOn

/-- Diagonal evaluation $k^{22}(t, t) = 2 t + 1$. -/
theorem example1K22_diag (t : ℝ) : example1K22 t t = 2 * t + 1 := by rw [example1K22_apply]; ring

/-- For $t \ge 0$, the diagonal entry $k^{22}(t, t) = 2 t + 1$ is bounded below by $1$. -/
theorem example1K22_diag_ge_one {t : ℝ} (ht : 0 ≤ t) : example1K22 t t ≥ 1 := by
  rw [example1K22_diag]; linarith

/-- Uniform diagonal lower bound $k^{22}(t, t) \ge 1$ across $[0, T]$. -/
theorem example1K22_diag_ge_one_on_Icc {T : ℝ} : ∀ t ∈ Icc 0 T, example1K22 t t ≥ 1 :=
  fun _ ht ↦ example1K22_diag_ge_one ht.1

/-- Uniform absolute diagonal lower bound $|k^{22}(t, t)| \ge 1$ across $[0, T]$. -/
theorem abs_example1K22_diag_ge_one {T : ℝ} : ∀ t ∈ Icc 0 T, |example1K22 t t| ≥ 1 :=
  fun _ ht ↦ (example1K22_diag_ge_one ht.1).trans (le_abs_self _)

/-- Non-vanishing of $k^{22}(t, t)$ on $[0, T]$. -/
theorem example1K22_diag_ne_zero {T : ℝ} : ∀ t ∈ Icc 0 T, example1K22 t t ≠ 0 :=
  fun _ ht ↦ by linarith [example1K22_diag_ge_one ht.1]

/-- For every $T > 0$, the benchmark semi-explicit system has exact Gear differential index $1$. -/
theorem hasIAEIndex_one_example1 {T : ℝ} (hT : 0 < T) :
    HasIAEIndex T semiExplicitMatrixA
      (semiExplicitMatrixK example1K11 example1K12 example1K21 example1K22) 1 :=
  hasIAEIndex_one_semiExplicit hT contDiffOn_example1K11.continuousOn
    contDiffOn_example1K12.continuousOn contDiffOn_example1K21 contDiffOn_example1K22
    ⟨1, zero_lt_one, abs_example1K22_diag_ge_one⟩

/-- For every $T > 0$, the benchmark semi-explicit system does not have differential index $0$. -/
theorem not_hasIAEIndex_zero_example1 {T : ℝ} (hT : 0 < T) :
    ¬ HasIAEIndex T semiExplicitMatrixA
      (semiExplicitMatrixK example1K11 example1K12 example1K21 example1K22) 0 :=
  fun h0 ↦ Nat.one_ne_zero ((hasIAEIndex_one_example1 hT).unique h0)

/-- The diagonal ratio $k^{21}(t, t) / k^{22}(t, t) = (t - t^2) / (2t + 1)$ is non-constant on
$[0, T]$ for every $T > 0$, confirming that the benchmark exercises the variable-coefficient
coupling regime. -/
theorem not_const_diagRatio_example1 {T : ℝ} (hT : 0 < T) :
    ¬ ∃ c : ℝ, ∀ t ∈ Icc 0 T, example1K21 t t / example1K22 t t = c := by
  rintro ⟨c, hc⟩
  have hc0 : c = 0 := by simpa using (hc 0 ⟨le_rfl, hT.le⟩).symm
  let t₁ : ℝ := min (T / 2) (1 / 2)
  have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
  have ht₁_lt_one : t₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₁_pos.le, (min_le_left _ _).trans (by linarith)⟩
  have hnum_pos : 0 < example1K21 t₁ t₁ := by rw [example1K21_apply]; nlinarith
  have hden_pos : 0 < example1K22 t₁ t₁ := by linarith [example1K22_diag_ge_one ht₁_pos.le]
  linarith [div_pos hnum_pos hden_pos, hc t₁ ht₁_mem]

/-- Explicit partial $t$-derivative $\partial_t k^{21}(t, s) = -2 t$ on $\mathbb{D}$ for
$T > 0$. -/
theorem partialT_example1K21 {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : (t, s) ∈ iaeTriangle T) :
    partialT T example1K21 t s = -2 * t := by
  rw [partialT_eq_deriv hT contDiff_uncurry_example1K21 hts]
  have hd : HasDerivAt (fun τ : ℝ ↦ example1K21 τ s) (0 - 2 * t ^ (2 - 1) * 1) t :=
    (hasDerivAt_const t s).sub ((hasDerivAt_id t).pow 2)
  rw [hd.deriv]; ring

/-- Explicit partial $t$-derivative $\partial_t k^{22}(t, s) = 1$ on $\mathbb{D}$ for $T > 0$. -/
theorem partialT_example1K22 {T : ℝ} (hT : 0 < T) {t s : ℝ} (hts : (t, s) ∈ iaeTriangle T) :
    partialT T example1K22 t s = 1 := by
  rw [partialT_eq_deriv hT contDiff_uncurry_example1K22 hts]
  have hd : HasDerivAt (fun τ : ℝ ↦ example1K22 τ s) (0 + 1 + 0) t :=
    ((hasDerivAt_const t s).add (hasDerivAt_id t)).add (hasDerivAt_const t 1)
  rw [hd.deriv]; ring

/-! ### 3. Closed-Form Analytical Solution `(sin, cos)` and Global Uniqueness -/

/-- Exact Volterra integral of the first row applied to $(\sin s, \cos s)$:
$\int_0^t ((s + t) \sin s + (s^2 + t^2) \cos s)\,ds = t + 2 t^2 \sin t - \sin t$. -/
theorem integral_example1_row1_sin_cos (t : ℝ) :
    (∫ s in (0 : ℝ)..t, ((s + t) * Real.sin s + (s ^ 2 + t ^ 2) * Real.cos s)) =
      t + 2 * t ^ 2 * Real.sin t - Real.sin t := by
  let G₁ : ℝ → ℝ := fun s ↦ (s - t) * Real.cos s + (s ^ 2 + t ^ 2 - 1) * Real.sin s
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt G₁ ((s + t) * Real.sin s + (s ^ 2 + t ^ 2) * Real.cos s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - t) (1 - 0) s :=
      (hasDerivAt_id s).sub (hasDerivAt_const s t)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + t ^ 2 - 1) (2 * s ^ (2 - 1) * 1 + 0 - 0) s :=
      (((hasDerivAt_id s).pow 2).add (hasDerivAt_const s (t ^ 2))).sub (hasDerivAt_const s 1)
    convert (h1.mul (Real.hasDerivAt_cos s)).add (h2.mul (Real.hasDerivAt_sin s)) using 1; ring
  have hint : IntervalIntegrable
      (fun s ↦ (s + t) * Real.sin s + (s ^ 2 + t ^ 2) * Real.cos s) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G₁, Real.cos_zero, Real.sin_zero]; ring

/-- Exact Volterra integral of the second row applied to $(\sin s, \cos s)$:
$\int_0^t ((s - t^2) \sin s + (s + t + 1) \cos s)\,ds =
-t^2 + 2 \sin t - (\cos t) t + (\cos t) t^2 - 1 + \cos t + 2 (\sin t) t$. -/
theorem integral_example1_row2_sin_cos (t : ℝ) :
    (∫ s in (0 : ℝ)..t, ((s - t ^ 2) * Real.sin s + (s + t + 1) * Real.cos s)) =
      -t ^ 2 + 2 * Real.sin t - Real.cos t * t + Real.cos t * t ^ 2 - 1 + Real.cos t +
        2 * Real.sin t * t := by
  let G₂ : ℝ → ℝ := fun s ↦ (t ^ 2 - s + 1) * Real.cos s + (s + t + 2) * Real.sin s
  have hderiv : ∀ s ∈ uIcc 0 t,
      HasDerivAt G₂ ((s - t ^ 2) * Real.sin s + (s + t + 1) * Real.cos s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ t ^ 2 - u + 1) (0 - 1 + 0) s :=
      ((hasDerivAt_const s (t ^ 2)).sub (hasDerivAt_id s)).add (hasDerivAt_const s 1)
    have h2 : HasDerivAt (fun u : ℝ ↦ u + t + 2) (1 + 0 + 0) s :=
      ((hasDerivAt_id s).add (hasDerivAt_const s t)).add (hasDerivAt_const s 2)
    convert (h1.mul (Real.hasDerivAt_cos s)).add (h2.mul (Real.hasDerivAt_sin s)) using 1; ring
  have hint : IntervalIntegrable
      (fun s ↦ (s - t ^ 2) * Real.sin s + (s + t + 1) * Real.cos s) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G₂, Real.cos_zero, Real.sin_zero]; ring

/-- Omitting the $(2, 2)$ kernel ($k^{22} = 0$) violates the second algebraic constraint at
$t = \pi$ by $2 \ne 0$, confirming that the printed entry $s + t + 1$ belongs to $k^{22}$. -/
theorem example1_row2_discrepancy_zero_k22 :
    example1F2 Real.pi +
        (∫ s in (0 : ℝ)..Real.pi, (example1K21 Real.pi s * Real.sin s + 0 * Real.cos s)) = 2 ∧
      example1F2 Real.pi +
        (∫ s in (0 : ℝ)..Real.pi, (example1K21 Real.pi s * Real.sin s + 0 * Real.cos s)) ≠ 0 := by
  let H : ℝ → ℝ := fun s ↦ (Real.pi ^ 2 - s) * Real.cos s + Real.sin s
  have hderiv : ∀ s ∈ uIcc 0 Real.pi,
      HasDerivAt H (example1K21 Real.pi s * Real.sin s + 0 * Real.cos s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi ^ 2 - u) (0 - 1) s :=
      (hasDerivAt_const s (Real.pi ^ 2)).sub (hasDerivAt_id s)
    convert (h1.mul (Real.hasDerivAt_cos s)).add (Real.hasDerivAt_sin s) using 1
    simp only [example1K21_apply]; ring
  have hint : IntervalIntegrable
      (fun s ↦ example1K21 Real.pi s * Real.sin s + 0 * Real.cos s) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    simp only [example1K21_apply]; fun_prop
  have hval : example1F2 Real.pi +
      (∫ s in (0 : ℝ)..Real.pi, (example1K21 Real.pi s * Real.sin s + 0 * Real.cos s)) = 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [H, example1F2_apply, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]; ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Pointwise evaluation $\mathcal{K}(\sin, \cos)(t) = (f_1(t), f_2(t))$ across all
$t \in \mathbb{R}$. -/
theorem iaeDirectOp_example1_sin_cos (t : ℝ) :
    iaeDirectOp example1K11 example1K12 example1K21 example1K22 Real.sin Real.cos t =
      (example1F1 t, example1F2 t) := by
  refine Prod.ext ?_ ?_
  · rw [iaeDirectOp_fst]
    simp only [example1K11_apply, example1K12_apply, example1F1_apply,
      integral_example1_row1_sin_cos]; ring
  · rw [iaeDirectOp_snd]
    simp only [example1K21_apply, example1K22_apply, example1F2_apply,
      integral_example1_row2_sin_cos]; ring

/-- The pair $(\sin, \cos)$ solves the benchmark semi-explicit linear IAE on $[0, T]$. -/
theorem isSemiExplicitIAESolution_example1 {T : ℝ} :
    IsSemiExplicitIAESolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 Real.sin Real.cos :=
  isSemiExplicitIAESolution_iff_iaeDirectOp.mpr
    ⟨Real.continuous_sin.continuousOn, Real.continuous_cos.continuousOn,
      fun t _ ↦ iaeDirectOp_example1_sin_cos t⟩

/-- Matrix-form linear IAE solution property for `![Real.sin t, Real.cos t]` on $[0, T]$. -/
theorem isLinearIAESolution_example1 {T : ℝ} :
    IsLinearIAESolution T semiExplicitMatrixA
      (semiExplicitMatrixK example1K11 example1K12 example1K21 example1K22)
      (fun t ↦ ![example1F1 t, example1F2 t]) (fun t ↦ ![Real.sin t, Real.cos t]) :=
  isSemiExplicitIAESolution_iff_isLinearIAESolution.mp isSemiExplicitIAESolution_example1

/-- For every $T > 0$, $(\sin, \cos)$ solves the indirect differentiated Volterra system on
$[0, T]$. -/
theorem isIndirectVolterraSolution_example1 {T : ℝ} (hT : 0 < T) :
    IsIndirectVolterraSolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 Real.sin Real.cos :=
  (isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT contDiffOn_example1F2
    example1F2_zero contDiffOn_example1K21 contDiffOn_example1K22
    example1K22_diag_ne_zero).mp isSemiExplicitIAESolution_example1

/-- For every $T > 0$, $(\sin, \cos)$ solves the substituted Fredholm--Volterra second-kind system
$(I - K)(x, y) = (F_1, F_2)$ on $[0, T]$. -/
theorem isSubstitutedVolterraSolution_example1 {T : ℝ} (hT : 0 < T) :
    IsSubstitutedVolterraSolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 Real.sin Real.cos :=
  (isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution hT contDiffOn_example1F2
    example1F2_zero contDiffOn_example1K11.continuousOn contDiffOn_example1K12.continuousOn
    contDiffOn_example1K21 contDiffOn_example1K22
    example1K22_diag_ne_zero).mp isSemiExplicitIAESolution_example1

/-- **Global uniqueness of $(\sin, \cos)$**: for $T > 0$, every continuous solution pair $(x, y)$
of the benchmark semi-explicit IAE on $[0, T]$ coincides with $(\sin, \cos)$ at every point of
$[0, T]$. -/
theorem eqOn_sin_cos_of_isSemiExplicitIAESolution_example1 {T : ℝ} (hT : 0 < T) {x y : ℝ → ℝ}
    (hsol : IsSemiExplicitIAESolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 x y) :
    EqOn x Real.sin (Icc 0 T) ∧ EqOn y Real.cos (Icc 0 T) := by
  obtain ⟨_, _, _, huniq⟩ := exists_unique_semiExplicitIAESolution hT
    contDiffOn_example1F1.continuousOn contDiffOn_example1F2 example1F2_zero
    contDiffOn_example1K11.continuousOn contDiffOn_example1K12.continuousOn
    contDiffOn_example1K21 contDiffOn_example1K22 ⟨1, zero_lt_one, abs_example1K22_diag_ge_one⟩
  obtain ⟨hx, hy⟩ := huniq x y hsol
  obtain ⟨hsin, hcos⟩ := huniq Real.sin Real.cos isSemiExplicitIAESolution_example1
  exact ⟨hx.trans hsin.symm, hy.trans hcos.symm⟩

/-- Uniqueness of $(\sin, \cos)$ among continuous solutions of the indirect Volterra system on
$[0, T]$ ($T > 0$). -/
theorem eqOn_sin_cos_of_isIndirectVolterraSolution_example1 {T : ℝ} (hT : 0 < T) {x y : ℝ → ℝ}
    (hsol : IsIndirectVolterraSolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 x y) :
    EqOn x Real.sin (Icc 0 T) ∧ EqOn y Real.cos (Icc 0 T) :=
  eqOn_sin_cos_of_isSemiExplicitIAESolution_example1 hT
    ((isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT contDiffOn_example1F2
      example1F2_zero contDiffOn_example1K21 contDiffOn_example1K22
      example1K22_diag_ne_zero).mpr hsol)

/-- Uniqueness of $(\sin, \cos)$ among continuous solutions of the substituted Volterra system on
$[0, T]$ ($T > 0$). -/
theorem eqOn_sin_cos_of_isSubstitutedVolterraSolution_example1 {T : ℝ} (hT : 0 < T) {x y : ℝ → ℝ}
    (hsol : IsSubstitutedVolterraSolution T example1K11 example1K12 example1K21 example1K22
      example1F1 example1F2 x y) :
    EqOn x Real.sin (Icc 0 T) ∧ EqOn y Real.cos (Icc 0 T) :=
  eqOn_sin_cos_of_isSemiExplicitIAESolution_example1 hT
    ((isSemiExplicitIAESolution_iff_isSubstitutedVolterraSolution hT contDiffOn_example1F2
      example1F2_zero contDiffOn_example1K11.continuousOn contDiffOn_example1K12.continuousOn
      contDiffOn_example1K21 contDiffOn_example1K22 example1K22_diag_ne_zero).mpr hsol)

/-! ### 4. Polynomial Exactness and Factorial Best-Approximation Decay on `[0, T]` -/

private noncomputable def shiftedLegendrePolyAux (T : ℝ) (i : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 / T)) *
    (legendreOrthonormalPoly i).comp (Polynomial.C (2 / T) * Polynomial.X - 1)

private lemma eval_shiftedLegendrePolyAux {T : ℝ} (hT : T ≠ 0) (i : ℕ) (s : ℝ) :
    (shiftedLegendrePolyAux T i).eval s = shiftedLegendreFun T i s := by
  rw [shiftedLegendrePolyAux, shiftedLegendreFun_def]
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one]
  exact congrArg (Real.sqrt (2 / T) * (legendreOrthonormalPoly i).eval ·) (by field_simp [hT])

private lemma degree_shiftedLegendrePolyAux {T : ℝ} (hT : 0 < T) (i : ℕ) :
    (shiftedLegendrePolyAux T i).degree = (i : WithBot ℕ) := by
  have hc : Real.sqrt (2 / T) ≠ 0 := (Real.sqrt_pos.mpr (div_pos two_pos hT)).ne'
  have ha : (2 / T : ℝ) ≠ 0 := (div_pos two_pos hT).ne'
  let L : ℝ[X] := Polynomial.C (2 / T) * Polynomial.X - 1
  have hlin_nd : L.natDegree = 1 := le_antisymm
    ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
    (Polynomial.le_natDegree_of_ne_zero (by simpa [L, Polynomial.coeff_one] using ha))
  have hcomp_ne : (legendreOrthonormalPoly i).comp L ≠ 0 := fun h0 ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [legendreOrthonormalPoly_zero, Polynomial.C_comp] at h0
      exact (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne') (Polynomial.C_eq_zero.mp h0)
    · have hnd := Polynomial.natDegree_comp (p := legendreOrthonormalPoly i) (q := L)
      rw [h0, Polynomial.natDegree_zero, natDegree_legendreOrthonormalPoly, hlin_nd, mul_one]
        at hnd
      exact hi hnd.symm
  rw [shiftedLegendrePolyAux,
    Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hcomp_ne),
    Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp,
    natDegree_legendreOrthonormalPoly, hlin_nd, mul_one]

private noncomputable def polyEvalToL2LM (T : ℝ) : ℝ[X] →ₗ[ℝ] L2Icc T where
  toFun q := toL2Icc (fun t ↦ q.eval t) q.continuous.continuousOn
  map_add' p q := by
    rw [← toL2Icc_add p.continuous.continuousOn q.continuous.continuousOn]
    exact toL2Icc_congr _ _ fun t _ ↦ by simp
  map_smul' c q := by
    rw [RingHom.id_apply, ← toL2Icc_smul c q.continuous.continuousOn]
    exact toL2Icc_congr _ _ fun t _ ↦ by simp [Algebra.smul_def]

/-- Every polynomial $p \in \mathbb{R}[X]$ with $\deg p < n$ embeds into the $n$-dimensional
shifted-Legendre Galerkin trial subspace `galerkinSubspace (shiftedLegendreBasis hT) n`. -/
theorem toL2Icc_eval_mem_galerkinSubspace_of_degree_lt {T : ℝ} (hT : 0 < T) {n : ℕ} {p : ℝ[X]}
    (hp : p.degree < (n : WithBot ℕ))
    (hcont : ContinuousOn (fun t ↦ p.eval t) (Icc 0 T) := p.continuous.continuousOn) :
    toL2Icc (fun t ↦ p.eval t) hcont ∈ galerkinSubspace (shiftedLegendreBasis hT) n := by
  let S : Polynomial.Sequence ℝ := ⟨shiftedLegendrePolyAux T, degree_shiftedLegendrePolyAux hT⟩
  have hspan : Submodule.span ℝ (S '' Iio n) = Polynomial.degreeLT ℝ n :=
    S.span_degreeLT fun i _ ↦
      isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have hp_mem : p ∈ Submodule.span ℝ (S '' Iio n) := by
    rw [hspan, Polynomial.mem_degreeLT]; exact hp
  have hsub : Submodule.span ℝ (S '' Iio n) ≤
      (galerkinSubspace (shiftedLegendreBasis hT) n).comap (polyEvalToL2LM T) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have heq : polyEvalToL2LM T (S i) = shiftedLegendreBasis hT i := by
      rw [shiftedLegendreBasis_eq_toL2Icc]
      exact toL2Icc_congr _ _ fun s _ ↦ eval_shiftedLegendrePolyAux hT.ne' i s
    rw [heq]; exact basis_mem_galerkinSubspace (shiftedLegendreBasis hT) (mem_Iio.mp hi)
  rw [toL2Icc_congr hcont p.continuous.continuousOn fun _ _ ↦ rfl]; exact hsub hp_mem

/-- Every polynomial $p \in \mathbb{R}[X]$ with `p.natDegree < n` embeds into
`galerkinSubspace (shiftedLegendreBasis hT) n`. -/
theorem toL2Icc_eval_mem_galerkinSubspace {T : ℝ} (hT : 0 < T) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < n)
    (hcont : ContinuousOn (fun t ↦ p.eval t) (Icc 0 T) := p.continuous.continuousOn) :
    toL2Icc (fun t ↦ p.eval t) hcont ∈ galerkinSubspace (shiftedLegendreBasis hT) n :=
  toL2Icc_eval_mem_galerkinSubspace_of_degree_lt hT
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)) hcont

/-- Orthogonal projection `galerkinProj (shiftedLegendreBasis hT) n` reproduces every polynomial of
`natDegree < n` identically in `L2Icc T`. -/
theorem galerkinProj_toL2Icc_eval_eq_self {T : ℝ} (hT : 0 < T) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < n)
    (hcont : ContinuousOn (fun t ↦ p.eval t) (Icc 0 T) := p.continuous.continuousOn) :
    galerkinProj (shiftedLegendreBasis hT) n (toL2Icc (fun t ↦ p.eval t) hcont) =
      toL2Icc (fun t ↦ p.eval t) hcont :=
  (galerkinProj_eq_self_iff (shiftedLegendreBasis hT) n _).mpr
    (toL2Icc_eval_mem_galerkinSubspace hT hp hcont)

/-- Pointwise uniform bound $|g(t)| \le \varepsilon$ on $[0, T]$ ($\varepsilon \ge 0$) implies the
$L^2([0, T])$ norm bound $\|g\|_{L^2[0, T]} \le \sqrt{T}\,\varepsilon$. -/
theorem norm_toL2Icc_le_sqrt_mul_of_abs_le {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {ε : ℝ} (hε : 0 ≤ ε) (hbd : ∀ t ∈ Icc 0 T, |g t| ≤ ε) :
    ‖toL2Icc g hg‖ ≤ Real.sqrt T * ε := by
  have hint : IntervalIntegrable (fun t ↦ g t * g t) volume 0 T :=
    ((hg.mul hg).mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hpt : ∀ t ∈ Icc 0 T, g t * g t ≤ ε ^ 2 := fun t ht ↦ by
    obtain ⟨hl, hu⟩ := abs_le.mp (hbd t ht); nlinarith
  have hsq_le : ‖toL2Icc g hg‖ ^ 2 ≤ (Real.sqrt T * ε) ^ 2 := by
    calc ‖toL2Icc g hg‖ ^ 2 = ∫ t in (0 : ℝ)..T, g t * g t := by
          rw [← real_inner_self_eq_norm_sq, inner_toL2Icc_eq_intervalIntegral hT hg hg]
      _ ≤ ∫ _ in (0 : ℝ)..T, ε ^ 2 :=
          intervalIntegral.integral_mono_on hT hint intervalIntegrable_const hpt
      _ = (Real.sqrt T * ε) ^ 2 := by simp [smul_eq_mul, mul_pow, Real.sq_sqrt hT]
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (Real.sqrt_nonneg T) hε)).2

/-- **$L^2$-to-uniform polynomial best-approximation bound**: if $p \in \mathbb{R}[X]$ has
`p.natDegree < n` and $|g(t) - p(t)| \le \varepsilon$ across $[0, T]$, then the shifted-Legendre
projection error satisfies $\|g - P_n g\|_{L^2[0, T]} \le \sqrt{T}\,\varepsilon$. -/
theorem norm_toL2Icc_sub_galerkinProj_le_of_poly_approx {T : ℝ} (hT : 0 < T) {n : ℕ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) {p : ℝ[X]} (hp : p.natDegree < n)
    {ε : ℝ} (hε : 0 ≤ ε) (hbd : ∀ t ∈ Icc 0 T, |g t - p.eval t| ≤ ε) :
    ‖toL2Icc g hg - galerkinProj (shiftedLegendreBasis hT) n (toL2Icc g hg)‖ ≤
      Real.sqrt T * ε := by
  calc ‖toL2Icc g hg - galerkinProj (shiftedLegendreBasis hT) n (toL2Icc g hg)‖
      ≤ ‖toL2Icc g hg - toL2Icc (fun t ↦ p.eval t) p.continuous.continuousOn‖ :=
        norm_sub_galerkinProj_le (shiftedLegendreBasis hT) n (toL2Icc g hg) _
          (toL2Icc_eval_mem_galerkinSubspace hT hp)
    _ = ‖toL2Icc (fun t ↦ g t - p.eval t) (hg.sub p.continuous.continuousOn)‖ := by
        rw [← toL2Icc_sub hg p.continuous.continuousOn]
    _ ≤ Real.sqrt T * ε := norm_toL2Icc_le_sqrt_mul_of_abs_le hT.le _ hε hbd

private noncomputable def taylorPolyAt (g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n,
    (((Nat.factorial k : ℝ)⁻¹) * iteratedDeriv k g x₀) • (Polynomial.X - Polynomial.C x₀) ^ k

private lemma taylorPolyAt_mem_degreeLT (g : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    taylorPolyAt g x₀ n ∈ Polynomial.degreeLT ℝ n := by
  rw [taylorPolyAt]
  refine Submodule.sum_mem (Polynomial.degreeLT ℝ n) fun k hk ↦ ?_
  have hpow_mem : (Polynomial.X - Polynomial.C x₀) ^ k ∈ Polynomial.degreeLT ℝ n := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul,
      mul_one]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)
  exact Submodule.smul_mem (Polynomial.degreeLT ℝ n) _ hpow_mem

private lemma natDegree_taylorPolyAt_lt (g : ℝ → ℝ) (x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (taylorPolyAt g x₀ n).natDegree < n := by
  by_cases hp0 : taylorPolyAt g x₀ n = 0
  · rw [hp0, Polynomial.natDegree_zero]; omega
  · have hdeg := Polynomial.mem_degreeLT.mp (taylorPolyAt_mem_degreeLT g x₀ n)
    rw [Polynomial.degree_eq_natDegree hp0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg

private lemma eval_taylorPolyAt (g : ℝ → ℝ) (x₀ x : ℝ) (n : ℕ) :
    (taylorPolyAt g x₀ n).eval x =
      ∑ k ∈ Finset.range n,
        (((Nat.factorial k : ℝ)⁻¹) * iteratedDeriv k g x₀) * (x - x₀) ^ k := by
  induction n with
  | zero => simp [taylorPolyAt]
  | succ k ih =>
    rw [taylorPolyAt, Finset.sum_range_succ, Polynomial.eval_add, ← taylorPolyAt, ih,
      Finset.sum_range_succ, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma abs_sub_eval_taylorPolyAt_le {T : ℝ} {g : ℝ → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1 : ℕ) g) {M : ℝ} (hM : ∀ y ∈ Icc 0 T, |iteratedDeriv (m + 1) g y| ≤ M)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc 0 T) (hx : x ∈ Icc 0 T) :
    |g x - (taylorPolyAt g x₀ (m + 1)).eval x| ≤
      M * |x - x₀| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    rw [eval_taylorPolyAt, Finset.sum_range_succ',
      Finset.sum_eq_zero (fun k _ ↦ by simp), zero_add]
    simp [zero_pow (Nat.succ_ne_zero m)]
  · have hne : x₀ ≠ x := Ne.symm hxx₀
    have hu_sub : uIcc x₀ x ⊆ Icc 0 T := uIcc_subset_Icc hx₀ hx
    have huniq : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hne
    have htaylor_eq : taylorWithinEval g m (uIcc x₀ x) x₀ x =
        (taylorPolyAt g x₀ (m + 1)).eval x := by
      rw [taylor_within_apply, eval_taylorPolyAt]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hg.of_le hk_le).contDiffAt left_mem_uIcc,
        smul_eq_mul]; ring
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hg.contDiffOn
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [htaylor_eq] at hrem; rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM x' (hu_sub (Ioo_subset_Icc_self hx')))
        (pow_nonneg (abs_nonneg _) _)) hfac_pos.le

/-- **General midpoint Taylor--Legendre $L^2$ error estimate**: for $T > 0$, any $n \in \mathbb{N}$,
and any $g \in C^n(\mathbb{R})$ with $|g^{(n)}(t)| \le M$ ($M \ge 0$) on $[0, T]$, the
$n$-dimensional shifted-Legendre best-approximation error satisfies
$\|g - P_n g\|_{L^2[0, T]} \le \sqrt{T}\,M\,(T / 2)^n / n!$. -/
theorem norm_toL2Icc_sub_galerkinProj_le_of_iteratedDeriv_le {T : ℝ} (hT : 0 < T) (n : ℕ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ n g) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ t ∈ Icc 0 T, |iteratedDeriv n g t| ≤ M) :
    ‖toL2Icc g hg.continuous.continuousOn -
        galerkinProj (shiftedLegendreBasis hT) n (toL2Icc g hg.continuous.continuousOn)‖ ≤
      Real.sqrt T * M * (T / 2) ^ n / (Nat.factorial n : ℝ) := by
  cases n with
  | zero =>
    simp only [galerkinProj_zero, zero_apply, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]
    exact norm_toL2Icc_le_sqrt_mul_of_abs_le hT.le hg.continuous.continuousOn hM_nonneg
      fun t ht ↦ by simpa only [iteratedDeriv_zero] using hM t ht
  | succ m =>
    let x₀ : ℝ := T / 2
    have hx₀ : x₀ ∈ Icc 0 T := ⟨by positivity, by dsimp [x₀]; linarith⟩
    let ε : ℝ := M * (T / 2) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
    have hbd : ∀ t ∈ Icc 0 T, |g t - (taylorPolyAt g x₀ (m + 1)).eval t| ≤ ε := fun t ht ↦ by
      have hdist : |t - x₀| ≤ T / 2 := abs_le.mpr
        ⟨by dsimp [x₀]; linarith [ht.1], by dsimp [x₀]; linarith [ht.2]⟩
      exact (abs_sub_eval_taylorPolyAt_le hg hM hx₀ ht).trans (by dsimp [ε]; gcongr)
    exact (norm_toL2Icc_sub_galerkinProj_le_of_poly_approx hT hg.continuous.continuousOn
      (natDegree_taylorPolyAt_lt g x₀ (Nat.succ_le_succ (Nat.zero_le m))) (by positivity)
      hbd).trans_eq (by dsimp [ε]; ring)

/-- Canonical `L2Icc T` embedding of the exact state component $x(t) = \sin t$. -/
noncomputable def example1SinL2 (T : ℝ) : L2Icc T :=
  toL2Icc Real.sin Real.continuous_sin.continuousOn
theorem example1SinL2_def (T : ℝ) :
    example1SinL2 T = toL2Icc Real.sin Real.continuous_sin.continuousOn := by rfl

/-- Canonical `L2Icc T` embedding of the exact algebraic component $y(t) = \cos t$. -/
noncomputable def example1CosL2 (T : ℝ) : L2Icc T :=
  toL2Icc Real.cos Real.continuous_cos.continuousOn
theorem example1CosL2_def (T : ℝ) :
    example1CosL2 T = toL2Icc Real.cos Real.continuous_cos.continuousOn := by rfl

/-- Canonical `L2ProdIcc T` embedding of the exact solution pair $(\sin t, \cos t)$. -/
noncomputable def example1ExactL2 (T : ℝ) : L2ProdIcc T :=
  WithLp.toLp 2 (example1SinL2 T, example1CosL2 T)
theorem example1ExactL2_def (T : ℝ) :
    example1ExactL2 T = WithLp.toLp 2 (example1SinL2 T, example1CosL2 T) := by rfl
@[simp] theorem example1ExactL2_fst (T : ℝ) : (example1ExactL2 T).fst = example1SinL2 T := by rfl
@[simp] theorem example1ExactL2_snd (T : ℝ) : (example1ExactL2 T).snd = example1CosL2 T := by rfl

/-- **Midpoint factorial decay for $\sin$**: for $T > 0$ and all $n \in \mathbb{N}$,
$\|\sin - P_n \sin\|_{L^2[0, T]} \le \sqrt{T}\,(T / 2)^n / n!$. -/
theorem norm_sin_sub_galerkinProj_le_half_pow {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1SinL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1SinL2 T)‖ ≤
      Real.sqrt T * (T / 2) ^ n / (Nat.factorial n : ℝ) := by
  have h := norm_toL2Icc_sub_galerkinProj_le_of_iteratedDeriv_le hT n
    (Real.contDiff_sin (n := n)) zero_le_one (fun t _ ↦ Real.abs_iteratedDeriv_sin_le_one n t)
  have hconv : toL2Icc Real.sin (Real.contDiff_sin (n := n)).continuous.continuousOn =
      example1SinL2 T := toL2Icc_congr _ _ fun _ _ ↦ rfl
  rwa [hconv, mul_one] at h

/-- **Factorial best-approximation decay for $\sin$**: for $T > 0$ and all $n \in \mathbb{N}$,
$\|\sin - P_n \sin\|_{L^2[0, T]} \le \sqrt{T}\,T^n / n!$. -/
theorem norm_sin_sub_galerkinProj_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1SinL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1SinL2 T)‖ ≤
      Real.sqrt T * T ^ n / (Nat.factorial n : ℝ) := by
  refine (norm_sin_sub_galerkinProj_le_half_pow hT n).trans ?_
  have hpow : (T / 2) ^ n ≤ T ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  gcongr

/-- **Midpoint factorial decay for $\cos$**: for $T > 0$ and all $n \in \mathbb{N}$,
$\|\cos - P_n \cos\|_{L^2[0, T]} \le \sqrt{T}\,(T / 2)^n / n!$. -/
theorem norm_cos_sub_galerkinProj_le_half_pow {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1CosL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1CosL2 T)‖ ≤
      Real.sqrt T * (T / 2) ^ n / (Nat.factorial n : ℝ) := by
  have h := norm_toL2Icc_sub_galerkinProj_le_of_iteratedDeriv_le hT n
    (Real.contDiff_cos (n := n)) zero_le_one (fun t _ ↦ Real.abs_iteratedDeriv_cos_le_one n t)
  have hconv : toL2Icc Real.cos (Real.contDiff_cos (n := n)).continuous.continuousOn =
      example1CosL2 T := toL2Icc_congr _ _ fun _ _ ↦ rfl
  rwa [hconv, mul_one] at h

/-- **Factorial best-approximation decay for $\cos$**: for $T > 0$ and all $n \in \mathbb{N}$,
$\|\cos - P_n \cos\|_{L^2[0, T]} \le \sqrt{T}\,T^n / n!$. -/
theorem norm_cos_sub_galerkinProj_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1CosL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1CosL2 T)‖ ≤
      Real.sqrt T * T ^ n / (Nat.factorial n : ℝ) := by
  refine (norm_cos_sub_galerkinProj_le_half_pow hT n).trans ?_
  have hpow : (T / 2) ^ n ≤ T ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  gcongr

/-- **Coupled product-space factorial decay** of `example1ExactL2 T` under componentwise
shifted-Legendre Galerkin projection `prodProj`:
$\|(\sin, \cos) - (P_n \sin, P_n \cos)\|_{(L^2[0, T])^2} \le \sqrt{2T}\,(T / 2)^n / n!$. -/
theorem norm_example1ExactL2_sub_prodProj_le_half_pow {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1ExactL2 T -
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n (example1ExactL2 T)‖ ≤
      Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ) := by
  let B : ℝ := Real.sqrt T * (T / 2) ^ n / (Nat.factorial n : ℝ)
  have hsq : ‖example1ExactL2 T -
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n (example1ExactL2 T)‖ ^ 2 ≤
      (Real.sqrt 2 * B) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, prodProj_fst, prodProj_snd,
      example1ExactL2_fst, example1ExactL2_snd]
    have hs1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sin_sub_galerkinProj_le_half_pow hT n) 2
    have hs2 := pow_le_pow_left₀ (norm_nonneg _) (norm_cos_sub_galerkinProj_le_half_pow hT n) 2
    calc ‖example1SinL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1SinL2 T)‖ ^ 2 +
            ‖example1CosL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1CosL2 T)‖ ^ 2
        ≤ B ^ 2 + B ^ 2 := add_le_add hs1 hs2
      _ = (Real.sqrt 2 * B) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  refine (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans_eq ?_
  dsimp only [B]; rw [← mul_div_assoc, ← mul_assoc, ← Real.sqrt_mul zero_le_two T]

/-- Coupled product-space factorial decay `≤ √(2T) * T^n / n!` under `prodProj`. -/
theorem norm_example1ExactL2_sub_prodProj_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1ExactL2 T -
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n (example1ExactL2 T)‖ ≤
      Real.sqrt (2 * T) * T ^ n / (Nat.factorial n : ℝ) := by
  refine (norm_example1ExactL2_sub_prodProj_le_half_pow hT n).trans ?_
  have hpow : (T / 2) ^ n ≤ T ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  gcongr

/-- Coupled product-space factorial decay under the interleaved basis projection
`galerkinProj (shiftedLegendreProdBasis hT) (2 * n)`. -/
theorem norm_example1ExactL2_sub_galerkinProj_prodBasis_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ‖example1ExactL2 T -
        galerkinProj (shiftedLegendreProdBasis hT) (2 * n) (example1ExactL2 T)‖ ≤
      Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ) := by
  rw [galerkinProj_shiftedLegendreProdBasis_two_mul]
  exact norm_example1ExactL2_sub_prodProj_le_half_pow hT n

/-- **Explicit numerical benchmark bound at $T = 1, n = 10$**: the shifted-Legendre best
$L^2([0, 1])$ approximation errors for $\sin t$ and $\cos t$ are strictly below $3 \times 10^{-10}$
already from the midpoint Taylor polynomial of degree $9$. -/
theorem norm_sin_cos_sub_galerkinProj_one_ten_lt :
    ‖example1SinL2 1 - galerkinProj (shiftedLegendreBasis zero_lt_one) 10 (example1SinL2 1)‖ <
        3e-10 ∧
      ‖example1CosL2 1 - galerkinProj (shiftedLegendreBasis zero_lt_one) 10 (example1CosL2 1)‖ <
        3e-10 := by
  have hnum : Real.sqrt 1 * ((1 : ℝ) / 2) ^ 10 / (Nat.factorial 10 : ℝ) < 3e-10 := by
    rw [Real.sqrt_one]; norm_num [Nat.factorial]
  exact ⟨(norm_sin_sub_galerkinProj_le_half_pow zero_lt_one 10).trans_lt hnum,
    (norm_cos_sub_galerkinProj_le_half_pow zero_lt_one 10).trans_lt hnum⟩

private lemma tendsto_pow_mul_of_le_factorial {T R : ℝ} (_hT : 0 < T) (hR : 0 ≤ R)
    {e : ℕ → ℝ} (he_nonneg : ∀ n, 0 ≤ e n)
    (he_bd : ∀ n, e n ≤ Real.sqrt T * (T / 2) ^ n / (Nat.factorial n : ℝ)) :
    Tendsto (fun n : ℕ ↦ R ^ n * e n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt T * ((R * (T / 2)) ^ n / (Nat.factorial n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.summable_pow_div_factorial (R * (T / 2))).tendsto_atTop_zero.const_mul (Real.sqrt T)
  refine squeeze_zero (fun n ↦ mul_nonneg (pow_nonneg hR n) (he_nonneg n)) (fun n ↦ ?_) hlim
  calc R ^ n * e n ≤ R ^ n * (Real.sqrt T * (T / 2) ^ n / (Nat.factorial n : ℝ)) :=
        mul_le_mul_of_nonneg_left (he_bd n) (pow_nonneg hR n)
    _ = Real.sqrt T * ((R * (T / 2)) ^ n / (Nat.factorial n : ℝ)) := by rw [mul_pow]; ring

/-- **Super-exponential convergence for $\sin$**: for every $T > 0$ and every exponential weight
$R \ge 0$, $R^n \|\sin - P_n \sin\|_{L^2[0, T]} \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_mul_norm_sin_sub_galerkinProj {T : ℝ} (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦
      R ^ n * ‖example1SinL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1SinL2 T)‖)
      atTop (𝓝 0) :=
  tendsto_pow_mul_of_le_factorial hT hR (fun _ ↦ norm_nonneg _)
    (norm_sin_sub_galerkinProj_le_half_pow hT)

/-- **Super-exponential convergence for $\cos$**: for every $T > 0$ and every exponential weight
$R \ge 0$, $R^n \|\cos - P_n \cos\|_{L^2[0, T]} \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_mul_norm_cos_sub_galerkinProj {T : ℝ} (hT : 0 < T) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦
      R ^ n * ‖example1CosL2 T - galerkinProj (shiftedLegendreBasis hT) n (example1CosL2 T)‖)
      atTop (𝓝 0) :=
  tendsto_pow_mul_of_le_factorial hT hR (fun _ ↦ norm_nonneg _)
    (norm_cos_sub_galerkinProj_le_half_pow hT)

/-! ### 5. End-to-End Indirect Galerkin Factorial Convergence on the Trigonometric Benchmark -/

private lemma example1_factorial_convergence_of_order {T : ℝ} (hT : 0 < T)
    {Pred : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (hord :
      ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
        IsSemiExplicitIAESolution T example1K11 example1K12 example1K21 example1K22
          example1F1 example1F2 x y ∧
        (∀ x' y' : ℝ → ℝ,
          IsSemiExplicitIAESolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 x' y' → EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
        ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
          ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
            (∀ n ≥ N,
              (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2) ∧
              Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
                ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
              ∀ cx cy : Fin n → ℝ, Pred cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) ∧
            ∀ u_seq : ℕ → L2ProdIcc T,
              (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ, Pred cx cy ∧ u_seq n = galerkinPairL2 T cx cy) →
                Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
                Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                  (fun n ↦ Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)))) :
    ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ n ≥ N,
        (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2) ∧
        ∀ cx cy : Fin n → ℝ, Pred cx cy →
          c₁ * Metric.infDist (example1ExactL2 T)
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
            ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ∧
          ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
            c₂ * Metric.infDist (example1ExactL2 T)
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ∧
          ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
            c₂ * (Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ))) ∧
      (∃ u_seq : ℕ → L2ProdIcc T,
        ∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ, Pred cx cy ∧ u_seq n = galerkinPairL2 T cx cy) ∧
      ∀ u_seq : ℕ → L2ProdIcc T,
        (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ, Pred cx cy ∧ u_seq n = galerkinPairL2 T cx cy) →
          Tendsto (fun n ↦ ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖example1ExactL2 T - u_seq n‖)
            (fun n ↦ Metric.infDist (example1ExactL2 T)
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) ∧
          ∀ {R : ℝ}, 0 ≤ R →
            Tendsto (fun n ↦ R ^ n * ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) := by
  classical
  obtain ⟨x, y, hx, hy, hsol, -, u, rfl, N, c₁, c₂, hc₁, hc₁₂, hN, hseq⟩ := hord
  obtain ⟨heq_x, heq_y⟩ := eqOn_sin_cos_of_isSemiExplicitIAESolution_example1 hT hsol
  have hu_eq : WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) = example1ExactL2 T :=
    WithLp.ofLp_injective 2 (Prod.ext
      (toL2Icc_congr hx Real.continuous_sin.continuousOn heq_x)
      (toL2Icc_congr hy Real.continuous_cos.continuousOn heq_y))
  rw [hu_eq] at hN hseq
  have hc₂_nonneg : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  have hfac_n : ∀ n ≥ N, ∀ cx cy : Fin n → ℝ, Pred cx cy →
      ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
        c₂ * (Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ)) := fun n hn cx cy hp ↦
    ((hN n hn).2.2 cx cy hp).2.trans (mul_le_mul_of_nonneg_left
      ((hN n hn).2.1.trans_le (norm_example1ExactL2_sub_prodProj_le_half_pow hT n)) hc₂_nonneg)
  let cseq : ∀ n : ℕ, (Fin n → ℝ) × (Fin n → ℝ) := fun n ↦
    if h : ∃ coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2 then Classical.choose h
    else (0, 0)
  refine ⟨N, c₁, c₂, hc₁, hc₁₂, fun n hn ↦ ⟨(hN n hn).1, fun cx cy hp ↦
      ⟨((hN n hn).2.2 cx cy hp).1, ((hN n hn).2.2 cx cy hp).2, hfac_n n hn cx cy hp⟩⟩,
    ⟨fun n ↦ galerkinPairL2 T (cseq n).1 (cseq n).2, ?_⟩, fun u_seq hu_seq ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hex : ∃ coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2 := (hN n hn).1.exists
    have hspec : Pred (cseq n).1 (cseq n).2 := by
      dsimp only [cseq]; split_ifs; exact Classical.choose_spec hex
    exact ⟨(cseq n).1, (cseq n).2, hspec, rfl⟩
  · obtain ⟨htend, htheta⟩ := hseq u_seq hu_seq
    refine ⟨htend, htheta, fun {R} hR ↦ ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦
        (c₂ * Real.sqrt (2 * T)) * ((R * (T / 2)) ^ n / (Nat.factorial n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (Real.summable_pow_div_factorial (R * (T / 2))).tendsto_atTop_zero.const_mul
          (c₂ * Real.sqrt (2 * T))
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg hR n) (norm_nonneg _)) ?_ hlim
    filter_upwards [eventually_ge_atTop N, hu_seq] with n hn ⟨cx, cy, hp, hu_n⟩
    rw [hu_n]
    calc R ^ n * ‖example1ExactL2 T - galerkinPairL2 T cx cy‖
        ≤ R ^ n * (c₂ * (Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hfac_n n hn cx cy hp) (pow_nonneg hR n)
      _ = (c₂ * Real.sqrt (2 * T)) * ((R * (T / 2)) ^ n / (Nat.factorial n : ℝ)) := by
          rw [mul_pow]; ring

/-- **End-to-end factorial convergence of the substituted indirect Galerkin method** on the
trigonometric benchmark index-$1$ IAE: for every $T > 0$, there exist $N \in \mathbb{N}$ and
$0 < c_1 \le c_2$ such that for all $n \ge N$, the discrete substituted Galerkin system has a
unique coefficient solution, every discrete solution satisfies two-sided `Metric.infDist`
quasi-optimality around `example1ExactL2 T` together with the explicit factorial bound
$\|(\sin, \cos) - u_n\|_{(L^2[0, T])^2} \le c_2 \sqrt{2T}\,(T / 2)^n / n!$, and every eventually
discrete solution sequence achieves `Asymptotics.IsTheta` best-approximation order and
super-exponential decay $R^n \|(\sin, \cos) - u_n\| \to 0$ for all $R \ge 0$. -/
theorem example1_inf_galerkin_factorial_convergence {T : ℝ} (hT : 0 < T) :
    ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ n ≥ N,
        (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
          IsInfGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 coeff.1 coeff.2) ∧
        ∀ cx cy : Fin n → ℝ,
          IsInfGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy →
            c₁ * Metric.infDist (example1ExactL2 T)
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
              ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ∧
            ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
              c₂ * Metric.infDist (example1ExactL2 T)
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ∧
            ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
              c₂ * (Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ))) ∧
      (∃ u_seq : ℕ → L2ProdIcc T,
        ∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
          IsInfGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy ∧ u_seq n = galerkinPairL2 T cx cy) ∧
      ∀ u_seq : ℕ → L2ProdIcc T,
        (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
          IsInfGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy ∧ u_seq n = galerkinPairL2 T cx cy) →
          Tendsto (fun n ↦ ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖example1ExactL2 T - u_seq n‖)
            (fun n ↦ Metric.infDist (example1ExactL2 T)
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) ∧
          ∀ {R : ℝ}, 0 ≤ R →
            Tendsto (fun n ↦ R ^ n * ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) :=
  example1_factorial_convergence_of_order hT
    (indirect_inf_galerkin_convergence_order_of_ge hT contDiffOn_example1F1 contDiffOn_example1F2
      example1F2_zero contDiffOn_example1K11 contDiffOn_example1K12 contDiffOn_example1K21
      contDiffOn_example1K22 zero_lt_one example1K22_diag_ge_one_on_Icc)

/-- **End-to-end factorial convergence of the repaired indirect Galerkin method** on the
trigonometric benchmark index-$1$ IAE (whose diagonal ratio $(t - t^2) / (2t + 1)$ is non-constant
by `not_const_diagRatio_example1`): for every $T > 0$, there exist $N \in \mathbb{N}$ and
$0 < c_1 \le c_2$ such that for all $n \ge N$, `IsRepairedIndirectGalerkinCoeffSolution` has a
unique coefficient solution, every discrete solution satisfies two-sided `Metric.infDist`
quasi-optimality around `example1ExactL2 T` together with the explicit factorial bound
$\|(\sin, \cos) - u_n\|_{(L^2[0, T])^2} \le c_2 \sqrt{2T}\,(T / 2)^n / n!$, and every eventually
discrete solution sequence achieves `Asymptotics.IsTheta` best-approximation order and
super-exponential decay $R^n \|(\sin, \cos) - u_n\| \to 0$ for all $R \ge 0$. -/
theorem example1_repaired_e3ac_galerkin_factorial_convergence {T : ℝ} (hT : 0 < T) :
    ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ n ≥ N,
        (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
          IsRepairedIndirectGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 coeff.1 coeff.2) ∧
        ∀ cx cy : Fin n → ℝ,
          IsRepairedIndirectGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy →
            c₁ * Metric.infDist (example1ExactL2 T)
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
              ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ∧
            ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
              c₂ * Metric.infDist (example1ExactL2 T)
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ∧
            ‖example1ExactL2 T - galerkinPairL2 T cx cy‖ ≤
              c₂ * (Real.sqrt (2 * T) * (T / 2) ^ n / (Nat.factorial n : ℝ))) ∧
      (∃ u_seq : ℕ → L2ProdIcc T,
        ∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
          IsRepairedIndirectGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy ∧ u_seq n = galerkinPairL2 T cx cy) ∧
      ∀ u_seq : ℕ → L2ProdIcc T,
        (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
          IsRepairedIndirectGalerkinCoeffSolution T example1K11 example1K12 example1K21 example1K22
            example1F1 example1F2 cx cy ∧ u_seq n = galerkinPairL2 T cx cy) →
          Tendsto (fun n ↦ ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖example1ExactL2 T - u_seq n‖)
            (fun n ↦ Metric.infDist (example1ExactL2 T)
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) ∧
          ∀ {R : ℝ}, 0 ≤ R →
            Tendsto (fun n ↦ R ^ n * ‖example1ExactL2 T - u_seq n‖) atTop (𝓝 0) :=
  example1_factorial_convergence_of_order hT
    (repaired_e3ac_galerkin_convergence_order_of_ge hT contDiffOn_example1F1 contDiffOn_example1F2
      example1F2_zero contDiffOn_example1K11 contDiffOn_example1K12 contDiffOn_example1K21
      contDiffOn_example1K22 zero_lt_one example1K22_diag_ge_one_on_Icc)

end Papers.arxiv_1212_3802

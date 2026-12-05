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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact 2D Cartesian Antiderivatives and Box Integrals for Thin-Disk Gravity

This module formalizes the six elementary two-dimensional Cartesian antiderivatives and the
corresponding exact rectangular box integral evaluation formulas used in the self-gravitational
force calculation for infinitesimally thin gaseous disks.

## Main declarations

* **Rectangle corner-evaluation operator**:
  `rectEval`, `rectEval_def`, `rectEval_apply`, `rectEval_add_x`, `rectEval_add_y`,
  `rectEval_neg`, `rectEval_const_mul`, `rectEval_add_fun`, `rectEval_swap`,
  `rectEval_translate`, `rectEval_eq_zero_of_even_x_symm`, `rectEval_eq_zero_of_even_y_symm`.
* **Six Cartesian integrand kernels and elementary 2D antiderivatives**:
  `kernelX0`, `kernelY0`, `kernelXY`, `kernelXX`, `kernelYY`, `kernelOne`,
  `antiX0`, `antiY0`, `antiXY`, `antiXX`, `antiYY`, `antiOne`.
* **Positivity and exact partial / mixed partial derivatives (`HasDerivAt`)**:
  `pos_add_sqrt_sq_add_sq`, `pos_add_sqrt_sq_add_sq_left`,
  `hasDerivAt_antiX0_y`, `hasDerivAt_antiX0_x`,
  `hasDerivAt_deriv_y_antiX0_x`, `hasDerivAt_deriv_x_antiX0_y`,
  `hasDerivAt_antiY0_x`, `hasDerivAt_antiY0_y`,
  `hasDerivAt_deriv_x_antiY0_y`, `hasDerivAt_deriv_y_antiY0_x`,
  `hasDerivAt_antiXY_x`, `hasDerivAt_antiXY_y`,
  `hasDerivAt_deriv_x_antiXY_y`, `hasDerivAt_deriv_y_antiXY_x`,
  `hasDerivAt_antiXX_x`, `hasDerivAt_deriv_x_antiXX_y`,
  `hasDerivAt_antiYY_y`, `hasDerivAt_deriv_y_antiYY_x`,
  `hasDerivAt_antiOne_x`, `hasDerivAt_antiOne_y`,
  `hasDerivAt_deriv_x_antiOne_y`, `hasDerivAt_deriv_y_antiOne_x`.
* **Exact 2D Lebesgue box integrals, integrability, and self-cell formulas**:
  `integrableOn_kernelX0_box`, `integrableOn_kernelY0_box`,
  `integrableOn_kernelXY_box`, `integrableOn_kernelXX_box`,
  `integrableOn_kernelYY_box`, `integral_kernelX0_box`,
  `integral_kernelY0_box`, `integral_kernelXY_box`,
  `integral_kernelXX_box`, `integral_kernelYY_box`,
  `integral_kernelOne_box`, `rectEval_antiX0_symm`,
  `rectEval_antiY0_symm`, `rectEval_antiXY_symm`,
  `rectEval_antiXX_symm`, `rectEval_antiYY_symm`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`):
  - Section 3 (`\label{secCartesian}`, `\label{K0iijj}`, lines 372–417): `rectEval`, `kernelX0`,
    `kernelXY`, `kernelXX`, `kernelOne`, `antiX0`, `antiXY`, `antiXX`, `antiOne`, and their mixed
    partial derivative and box integral theorems.
  - Appendix A (lines 1478–1522): `kernelY0`, `kernelYY`, `antiY0`, `antiYY`, and their mixed
    partial derivative and box integral theorems.

-/

public section

namespace Papers.arxiv_1210_1912

open MeasureTheory Set

/-! ### 1. Rectangle Corner-Evaluation Operator -/

/-- Alternating corner-evaluation operator of a bivariate function $F$ on
$[x_1, x_2] \times [y_1, y_2]$, given by
$F(x_2, y_2) - F(x_1, y_2) - F(x_2, y_1) + F(x_1, y_1)$. -/
def rectEval (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  F x₂ y₂ - F x₁ y₂ - F x₂ y₁ + F x₁ y₁

theorem rectEval_def :
    rectEval = fun (F : ℝ → ℝ → ℝ) x₁ x₂ y₁ y₂ ↦
      F x₂ y₂ - F x₁ y₂ - F x₂ y₁ + F x₁ y₁ := by rfl

@[simp, grind =]
theorem rectEval_apply (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectEval F x₁ x₂ y₁ y₂ = F x₂ y₂ - F x₁ y₂ - F x₂ y₁ + F x₁ y₁ := by rfl

/-- Additivity of `rectEval` under splitting the $x$-interval at $x_m$. -/
theorem rectEval_add_x (F : ℝ → ℝ → ℝ) (x₁ xₘ x₂ y₁ y₂ : ℝ) :
    rectEval F x₁ xₘ y₁ y₂ + rectEval F xₘ x₂ y₁ y₂ = rectEval F x₁ x₂ y₁ y₂ := by
  simp only [rectEval_apply]; ring

/-- Additivity of `rectEval` under splitting the $y$-interval at $y_m$. -/
theorem rectEval_add_y (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ yₘ y₂ : ℝ) :
    rectEval F x₁ x₂ y₁ yₘ + rectEval F x₁ x₂ yₘ y₂ = rectEval F x₁ x₂ y₁ y₂ := by
  simp only [rectEval_apply]; ring

/-- Negation linearity of `rectEval` in the bivariate function $F$. -/
theorem rectEval_neg (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectEval (fun x y ↦ -F x y) x₁ x₂ y₁ y₂ = -rectEval F x₁ x₂ y₁ y₂ := by
  simp only [rectEval_apply]; ring

/-- Scalar multiplication linearity of `rectEval` in the bivariate function $F$. -/
theorem rectEval_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectEval (fun x y ↦ c * F x y) x₁ x₂ y₁ y₂ = c * rectEval F x₁ x₂ y₁ y₂ := by
  simp only [rectEval_apply]; ring

/-- Additivity of `rectEval` in the bivariate function argument. -/
theorem rectEval_add_fun (F G : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectEval (fun x y ↦ F x y + G x y) x₁ x₂ y₁ y₂ =
      rectEval F x₁ x₂ y₁ y₂ + rectEval G x₁ x₂ y₁ y₂ := by simp only [rectEval_apply]; ring

/-- Symmetry of `rectEval` under swapping the two coordinates. -/
theorem rectEval_swap (F : ℝ → ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectEval (fun x y ↦ F y x) x₁ x₂ y₁ y₂ = rectEval F y₁ y₂ x₁ x₂ := by
  simp only [rectEval_apply]; ring

/-- Translation invariance of `rectEval` under shifting the arguments by $(a, b)$. -/
theorem rectEval_translate (F : ℝ → ℝ → ℝ) (a b x₁ x₂ y₁ y₂ : ℝ) :
    rectEval (fun x y ↦ F (x - a) (y - b)) x₁ x₂ y₁ y₂ =
      rectEval F (x₁ - a) (x₂ - a) (y₁ - b) (y₂ - b) := by simp only [rectEval_apply]

/-- Vanishing of `rectEval` on $[-a, a] \times [y_1, y_2]$ when $F$ is even in $x$. -/
theorem rectEval_eq_zero_of_even_x_symm {F : ℝ → ℝ → ℝ}
    (hF : ∀ x y, F (-x) y = F x y) (a y₁ y₂ : ℝ) : rectEval F (-a) a y₁ y₂ = 0 := by
  simp only [rectEval_apply, hF]; ring

/-- Vanishing of `rectEval` on $[x_1, x_2] \times [-b, b]$ when $F$ is even in $y$. -/
theorem rectEval_eq_zero_of_even_y_symm {F : ℝ → ℝ → ℝ}
    (hF : ∀ x y, F x (-y) = F x y) (x₁ x₂ b : ℝ) : rectEval F x₁ x₂ (-b) b = 0 := by
  simp only [rectEval_apply, hF]; ring

/-! ### 2. Six Integrand Kernels and Elementary 2D Antiderivatives -/

/-- The Cartesian force kernel $x / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelX0 (x y : ℝ) : ℝ := x / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelX0_def : kernelX0 = fun x y ↦ x / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelX0_apply (x y : ℝ) : kernelX0 x y = x / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The Cartesian force kernel $y / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelY0 (x y : ℝ) : ℝ := y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelY0_def : kernelY0 = fun x y ↦ y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelY0_apply (x y : ℝ) : kernelY0 x y = y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The bilinear Cartesian kernel $x y / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelXY (x y : ℝ) : ℝ := x * y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelXY_def : kernelXY = fun x y ↦ x * y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelXY_apply (x y : ℝ) : kernelXY x y = x * y / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The quadratic $x$-moment Cartesian kernel $x^2 / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelXX (x y : ℝ) : ℝ := x ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelXX_def : kernelXX = fun x y ↦ x ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelXX_apply (x y : ℝ) : kernelXX x y = x ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The quadratic $y$-moment Cartesian kernel $y^2 / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelYY (x y : ℝ) : ℝ := y ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelYY_def : kernelYY = fun x y ↦ y ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelYY_apply (x y : ℝ) : kernelYY x y = y ^ 2 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- The inverse-cube Cartesian kernel $1 / (x^2 + y^2)^{3/2}$. -/
noncomputable def kernelOne (x y : ℝ) : ℝ := 1 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)
theorem kernelOne_def : kernelOne = fun x y ↦ 1 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =]
theorem kernelOne_apply (x y : ℝ) : kernelOne x y = 1 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Elementary 2D antiderivative $-\ln(y + \sqrt{x^2 + y^2})$ of `kernelX0`. -/
noncomputable def antiX0 (x y : ℝ) : ℝ := -Real.log (y + Real.sqrt (x ^ 2 + y ^ 2))
theorem antiX0_def : antiX0 = fun x y ↦ -Real.log (y + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl
@[simp, grind =]
theorem antiX0_apply (x y : ℝ) : antiX0 x y = -Real.log (y + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl

/-- Elementary 2D antiderivative $-\ln(x + \sqrt{x^2 + y^2})$ of `kernelY0`. -/
noncomputable def antiY0 (x y : ℝ) : ℝ := -Real.log (x + Real.sqrt (x ^ 2 + y ^ 2))
theorem antiY0_def : antiY0 = fun x y ↦ -Real.log (x + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl
@[simp, grind =]
theorem antiY0_apply (x y : ℝ) : antiY0 x y = -Real.log (x + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl

/-- Elementary 2D antiderivative $-\sqrt{x^2 + y^2}$ of `kernelXY`. -/
noncomputable def antiXY (x y : ℝ) : ℝ := -Real.sqrt (x ^ 2 + y ^ 2)
theorem antiXY_def : antiXY = fun x y ↦ -Real.sqrt (x ^ 2 + y ^ 2) := by rfl
@[simp, grind =]
theorem antiXY_apply (x y : ℝ) : antiXY x y = -Real.sqrt (x ^ 2 + y ^ 2) := by rfl

/-- Elementary 2D antiderivative $y \ln(x + \sqrt{x^2 + y^2})$ of `kernelXX`. -/
noncomputable def antiXX (x y : ℝ) : ℝ := y * Real.log (x + Real.sqrt (x ^ 2 + y ^ 2))
theorem antiXX_def : antiXX = fun x y ↦ y * Real.log (x + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl
@[simp, grind =]
theorem antiXX_apply (x y : ℝ) : antiXX x y = y * Real.log (x + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl

/-- Elementary 2D antiderivative $x \ln(y + \sqrt{x^2 + y^2})$ of `kernelYY`. -/
noncomputable def antiYY (x y : ℝ) : ℝ := x * Real.log (y + Real.sqrt (x ^ 2 + y ^ 2))
theorem antiYY_def : antiYY = fun x y ↦ x * Real.log (y + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl
@[simp, grind =]
theorem antiYY_apply (x y : ℝ) : antiYY x y = x * Real.log (y + Real.sqrt (x ^ 2 + y ^ 2)) := by rfl

/-- Elementary 2D antiderivative $-\sqrt{x^2 + y^2} / (x y)$ of `kernelOne`. -/
noncomputable def antiOne (x y : ℝ) : ℝ := -Real.sqrt (x ^ 2 + y ^ 2) / (x * y)
theorem antiOne_def : antiOne = fun x y ↦ -Real.sqrt (x ^ 2 + y ^ 2) / (x * y) := by rfl
@[simp, grind =]
theorem antiOne_apply (x y : ℝ) : antiOne x y = -Real.sqrt (x ^ 2 + y ^ 2) / (x * y) := by rfl

/-! ### 3. Algebraic Helpers, Positivity, and Exact `HasDerivAt` Lemmas -/

private lemma rpow_three_halves_eq_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add' hu (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private lemma sq_add_sq_pos_of_ne {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  rcases h with hx | hy <;> positivity

/-- Strict positivity of $y + \sqrt{x^2 + y^2}$ whenever $x \ne 0$ or $y > 0$. -/
theorem pos_add_sqrt_sq_add_sq {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    0 < y + Real.sqrt (x ^ 2 + y ^ 2) := by
  rcases h with hx | hy
  · have hlt : y ^ 2 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
    have hsqrt : |y| < Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) hlt
    linarith [neg_abs_le y]
  · linarith [Real.sqrt_pos.mpr (show 0 < x ^ 2 + y ^ 2 by positivity)]

/-- Strict positivity of $x + \sqrt{x^2 + y^2}$ whenever $y \ne 0$ or $x > 0$. -/
theorem pos_add_sqrt_sq_add_sq_left {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    0 < x + Real.sqrt (x ^ 2 + y ^ 2) := by
  simpa [add_comm (x ^ 2)] using pos_add_sqrt_sq_add_sq (x := y) (y := x) h

private lemma hasDerivAt_sqrt_sq_add_sq_x {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 + y ^ 2)) (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  have h1 : HasDerivAt (fun t ↦ t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  convert h1.sqrt (sq_add_sq_pos_of_ne h).ne' using 1; field_simp

private lemma hasDerivAt_sqrt_sq_add_sq_y {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt (x ^ 2 + t ^ 2)) (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  simpa [add_comm (x ^ 2)] using hasDerivAt_sqrt_sq_add_sq_x (x := y) (y := x) h.symm

private lemma hasDerivAt_inv_sqrt_sq_add_sq_x {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sqrt (t ^ 2 + y ^ 2))⁻¹) (-kernelX0 x y) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne h
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  convert (hasDerivAt_sqrt_sq_add_sq_x h).inv hsqrt_pos.ne' using 1
  rw [kernelX0_apply, rpow_three_halves_eq_mul_sqrt hpos.le]
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  field_simp; rw [hsq]

private lemma hasDerivAt_neg_inv_sqrt_sq_add_sq_x {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ -(Real.sqrt (t ^ 2 + y ^ 2))⁻¹) (kernelX0 x y) x := by
  convert (hasDerivAt_inv_sqrt_sq_add_sq_x h).neg using 1; ring

private lemma hasDerivAt_inv_sqrt_sq_add_sq_y {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sqrt (x ^ 2 + t ^ 2))⁻¹) (-kernelY0 x y) y := by
  simpa [kernelX0_apply, kernelY0_apply, add_comm (x ^ 2)] using
    hasDerivAt_inv_sqrt_sq_add_sq_x (x := y) (y := x) h.symm

private lemma hasDerivAt_div_sqrt_sq_add_sq_same_y {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ t / Real.sqrt (x ^ 2 + t ^ 2)) (kernelXX x y) y := by
  have hpos : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne h
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have hdiv := (hasDerivAt_id y).div (hasDerivAt_sqrt_sq_add_sq_y h) hsqrt_pos.ne'
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [kernelXX_apply, rpow_three_halves_eq_mul_sqrt hpos.le]
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  dsimp only [id_eq]; field_simp; rw [hsq]; ring

/-- Partial $y$-derivative of `antiX0`:
$\partial_y (-\ln(y + \sqrt{x^2 + y^2})) = -(x^2 + y^2)^{-1/2}$. -/
theorem hasDerivAt_antiX0_y {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ antiX0 x t) (-(Real.sqrt (x ^ 2 + y ^ 2))⁻¹) y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := h.imp_right ne_of_gt
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne hne)
  have harg : 0 < y + Real.sqrt (x ^ 2 + y ^ 2) := pos_add_sqrt_sq_add_sq h
  have h1 := (hasDerivAt_id y).add (hasDerivAt_sqrt_sq_add_sq_y hne)
  refine ((h1.log harg.ne').neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.add_apply, id_eq]
  field_simp; ring

/-- Partial $x$-derivative of `antiX0`:
$\partial_x (-\ln(y + \sqrt{x^2 + y^2})) = -x / (\sqrt{x^2 + y^2}(y + \sqrt{x^2 + y^2}))$. -/
theorem hasDerivAt_antiX0_x {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ antiX0 t y)
      (-(x / (Real.sqrt (x ^ 2 + y ^ 2) * (y + Real.sqrt (x ^ 2 + y ^ 2))))) x := by
  have hne : x ≠ 0 ∨ y ≠ 0 := h.imp_right ne_of_gt
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne hne)
  have harg : 0 < y + Real.sqrt (x ^ 2 + y ^ 2) := pos_add_sqrt_sq_add_sq h
  have h1 : HasDerivAt (fun t ↦ y + Real.sqrt (t ^ 2 + y ^ 2))
      (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
    simpa using (hasDerivAt_sqrt_sq_add_sq_x hne).const_add y
  refine ((h1.log harg.ne').neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  field_simp

/-- Mixed partial derivative $\partial_x \partial_y \mathrm{antiX0} = \mathrm{kernelX0}$. -/
theorem hasDerivAt_deriv_y_antiX0_x {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ antiX0 s t) y) (kernelX0 x y) x := by
  have hne : x ≠ 0 ∨ y ≠ 0 := h.imp_right ne_of_gt
  have hev : (fun s ↦ deriv (fun t ↦ antiX0 s t) y) =ᶠ[nhds x]
      (fun s ↦ -(Real.sqrt (s ^ 2 + y ^ 2))⁻¹) := by
    rcases h with hx | hy
    · filter_upwards [isOpen_ne.mem_nhds hx] with s hs
      exact (hasDerivAt_antiX0_y (Or.inl hs)).deriv
    · exact Filter.Eventually.of_forall fun s ↦ (hasDerivAt_antiX0_y (Or.inr hy)).deriv
  exact (hasDerivAt_neg_inv_sqrt_sq_add_sq_x hne).congr_of_eventuallyEq hev

/-- Mixed partial derivative $\partial_y \partial_x \mathrm{antiX0} = \mathrm{kernelX0}$. -/
theorem hasDerivAt_deriv_x_antiX0_y {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ antiX0 s t) x) (kernelX0 x y) y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := h.imp_right ne_of_gt
  have hpos : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne hne
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have harg : 0 < y + Real.sqrt (x ^ 2 + y ^ 2) := pos_add_sqrt_sq_add_sq h
  have hev : (fun t ↦ deriv (fun s ↦ antiX0 s t) x) =ᶠ[nhds y]
      (fun t ↦ -(x / (Real.sqrt (x ^ 2 + t ^ 2) * (t + Real.sqrt (x ^ 2 + t ^ 2))))) := by
    rcases h with hx | hy
    · exact Filter.Eventually.of_forall fun t ↦ (hasDerivAt_antiX0_x (Or.inl hx)).deriv
    · filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      exact (hasDerivAt_antiX0_x (Or.inr ht)).deriv
  have hr := hasDerivAt_sqrt_sq_add_sq_y hne
  have hdiv := ((hasDerivAt_const y x).div (hr.mul ((hasDerivAt_id y).add hr))
    (mul_ne_zero hsqrt_pos.ne' harg.ne')).neg
  have hbase : HasDerivAt
      (fun t ↦ -(x / (Real.sqrt (x ^ 2 + t ^ 2) * (t + Real.sqrt (x ^ 2 + t ^ 2)))))
      (kernelX0 x y) y := by
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [kernelX0_apply, rpow_three_halves_eq_mul_sqrt hpos.le]
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
    dsimp only [Pi.mul_apply, Pi.add_apply, id_eq]
    field_simp; rw [hsq]; ring
  exact hbase.congr_of_eventuallyEq hev

/-- Partial $x$-derivative of `antiY0`:
$\partial_x (-\ln(x + \sqrt{x^2 + y^2})) = -(x^2 + y^2)^{-1/2}$. -/
theorem hasDerivAt_antiY0_x {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ antiY0 t y) (-(Real.sqrt (x ^ 2 + y ^ 2))⁻¹) x := by
  convert hasDerivAt_antiX0_y (x := y) (y := x) h using 1
  · ext t; simp only [antiY0_apply, antiX0_apply, add_comm (t ^ 2)]
  · rw [add_comm (x ^ 2)]

/-- Partial $y$-derivative of `antiY0`:
$\partial_y (-\ln(x + \sqrt{x^2 + y^2})) = -y / (\sqrt{x^2 + y^2}(x + \sqrt{x^2 + y^2}))$. -/
theorem hasDerivAt_antiY0_y {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ antiY0 x t)
      (-(y / (Real.sqrt (x ^ 2 + y ^ 2) * (x + Real.sqrt (x ^ 2 + y ^ 2))))) y := by
  convert hasDerivAt_antiX0_x (x := y) (y := x) h using 1
  · ext t; simp only [antiY0_apply, antiX0_apply, add_comm (x ^ 2)]
  · rw [add_comm (x ^ 2)]

/-- Mixed partial derivative $\partial_y \partial_x \mathrm{antiY0} = \mathrm{kernelY0}$. -/
theorem hasDerivAt_deriv_x_antiY0_y {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ antiY0 s t) x) (kernelY0 x y) y := by
  convert hasDerivAt_deriv_y_antiX0_x (x := y) (y := x) h using 1
  · ext t; congr 1; ext s; simp only [antiY0_apply, antiX0_apply, add_comm (s ^ 2)]
  · simp only [kernelY0_apply, kernelX0_apply, add_comm (x ^ 2)]

/-- Mixed partial derivative $\partial_x \partial_y \mathrm{antiY0} = \mathrm{kernelY0}$. -/
theorem hasDerivAt_deriv_y_antiY0_x {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ antiY0 s t) y) (kernelY0 x y) x := by
  convert hasDerivAt_deriv_x_antiX0_y (x := y) (y := x) h using 1
  · ext s; congr 1; ext t; simp only [antiY0_apply, antiX0_apply, add_comm (s ^ 2)]
  · simp only [kernelY0_apply, kernelX0_apply, add_comm (x ^ 2)]

/-- Partial $x$-derivative of `antiXY`:
$\partial_x (-\sqrt{x^2 + y^2}) = -x / \sqrt{x^2 + y^2}$. -/
theorem hasDerivAt_antiXY_x {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ antiXY t y) (-(x / Real.sqrt (x ^ 2 + y ^ 2))) x :=
  (hasDerivAt_sqrt_sq_add_sq_x h).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Partial $y$-derivative of `antiXY`:
$\partial_y (-\sqrt{x^2 + y^2}) = -y / \sqrt{x^2 + y^2}$. -/
theorem hasDerivAt_antiXY_y {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ antiXY x t) (-(y / Real.sqrt (x ^ 2 + y ^ 2))) y :=
  (hasDerivAt_sqrt_sq_add_sq_y h).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Mixed partial derivative $\partial_y \partial_x \mathrm{antiXY} = \mathrm{kernelXY}$. -/
theorem hasDerivAt_deriv_x_antiXY_y {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ antiXY s t) x) (kernelXY x y) y := by
  have hev : (fun t ↦ deriv (fun s ↦ antiXY s t) x) =ᶠ[nhds y]
      (fun t ↦ -(x * (Real.sqrt (x ^ 2 + t ^ 2))⁻¹)) := by
    rcases h with hx | hy
    · exact Filter.Eventually.of_forall fun t ↦ by
        change deriv (fun s ↦ antiXY s t) x = -(x * (Real.sqrt (x ^ 2 + t ^ 2))⁻¹)
        rw [(hasDerivAt_antiXY_x (Or.inl hx)).deriv, div_eq_mul_inv]
    · filter_upwards [isOpen_ne.mem_nhds hy] with t ht
      rw [(hasDerivAt_antiXY_x (Or.inr ht)).deriv, div_eq_mul_inv]
  have hbase : HasDerivAt (fun t ↦ -(x * (Real.sqrt (x ^ 2 + t ^ 2))⁻¹)) (kernelXY x y) y := by
    refine (((hasDerivAt_inv_sqrt_sq_add_sq_y h).const_mul x).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [kernelXY_apply, kernelY0_apply]; ring
  exact hbase.congr_of_eventuallyEq hev

/-- Mixed partial derivative $\partial_x \partial_y \mathrm{antiXY} = \mathrm{kernelXY}$. -/
theorem hasDerivAt_deriv_y_antiXY_x {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ antiXY s t) y) (kernelXY x y) x := by
  have hev : (fun s ↦ deriv (fun t ↦ antiXY s t) y) =ᶠ[nhds x]
      (fun s ↦ -(y * (Real.sqrt (s ^ 2 + y ^ 2))⁻¹)) := by
    rcases h with hx | hy
    · filter_upwards [isOpen_ne.mem_nhds hx] with s hs
      rw [(hasDerivAt_antiXY_y (Or.inl hs)).deriv, div_eq_mul_inv]
    · exact Filter.Eventually.of_forall fun s ↦ by
        change deriv (fun t ↦ antiXY s t) y = -(y * (Real.sqrt (s ^ 2 + y ^ 2))⁻¹)
        rw [(hasDerivAt_antiXY_y (Or.inr hy)).deriv, div_eq_mul_inv]
  have hbase : HasDerivAt (fun s ↦ -(y * (Real.sqrt (s ^ 2 + y ^ 2))⁻¹)) (kernelXY x y) x := by
    refine (((hasDerivAt_inv_sqrt_sq_add_sq_x h).const_mul y).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [kernelXY_apply, kernelX0_apply]; ring
  exact hbase.congr_of_eventuallyEq hev

/-- Partial $x$-derivative of `antiXX`:
$\partial_x (y \ln(x + \sqrt{x^2 + y^2})) = y / \sqrt{x^2 + y^2}$. -/
theorem hasDerivAt_antiXX_x {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ antiXX t y) (y / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  refine (((hasDerivAt_antiY0_x h).neg.const_mul y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · change y * Real.log (t + Real.sqrt (t ^ 2 + y ^ 2)) =
      y * -(-Real.log (t + Real.sqrt (t ^ 2 + y ^ 2)))
    ring
  · ring

/-- Mixed partial derivative $\partial_y \partial_x \mathrm{antiXX} = \mathrm{kernelXX}$. -/
theorem hasDerivAt_deriv_x_antiXX_y {x y : ℝ} (h : y ≠ 0 ∨ 0 < x) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ antiXX s t) x) (kernelXX x y) y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := (h.imp_right ne_of_gt).symm
  have hev : (fun t ↦ deriv (fun s ↦ antiXX s t) x) =ᶠ[nhds y]
      (fun t ↦ t / Real.sqrt (x ^ 2 + t ^ 2)) := by
    rcases h with hy | hx
    · filter_upwards [isOpen_ne.mem_nhds hy] with t ht
      exact (hasDerivAt_antiXX_x (Or.inl ht)).deriv
    · exact Filter.Eventually.of_forall fun t ↦ (hasDerivAt_antiXX_x (Or.inr hx)).deriv
  exact (hasDerivAt_div_sqrt_sq_add_sq_same_y hne).congr_of_eventuallyEq hev

/-- Partial $y$-derivative of `antiYY`:
$\partial_y (x \ln(y + \sqrt{x^2 + y^2})) = x / \sqrt{x^2 + y^2}$. -/
theorem hasDerivAt_antiYY_y {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun t ↦ antiYY x t) (x / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  convert hasDerivAt_antiXX_x (x := y) (y := x) h using 1
  · ext t; simp only [antiYY_apply, antiXX_apply, add_comm (x ^ 2)]
  · rw [add_comm (x ^ 2)]

/-- Mixed partial derivative $\partial_x \partial_y \mathrm{antiYY} = \mathrm{kernelYY}$. -/
theorem hasDerivAt_deriv_y_antiYY_x {x y : ℝ} (h : x ≠ 0 ∨ 0 < y) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ antiYY s t) y) (kernelYY x y) x := by
  convert hasDerivAt_deriv_x_antiXX_y (x := y) (y := x) h using 1
  · ext s; congr 1; ext t; simp only [antiYY_apply, antiXX_apply, add_comm (s ^ 2)]
  · simp only [kernelYY_apply, kernelXX_apply, add_comm (x ^ 2)]

/-- Partial $x$-derivative of `antiOne`:
$\partial_x (-\sqrt{x^2 + y^2} / (x y)) = y / (x^2 \sqrt{x^2 + y^2})$. -/
theorem hasDerivAt_antiOne_x {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ antiOne t y) (y / (x ^ 2 * Real.sqrt (x ^ 2 + y ^ 2))) x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne (Or.inl hx)
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun t ↦ -Real.sqrt (t ^ 2 + y ^ 2))
      (-(x / Real.sqrt (x ^ 2 + y ^ 2))) x :=
    (hasDerivAt_sqrt_sq_add_sq_x (Or.inl hx)).neg
  have hden : HasDerivAt (fun t ↦ t * y) y x := by
    simpa using (hasDerivAt_id x).mul_const y
  refine ((hnum.div hden (mul_ne_zero hx hy)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  field_simp; rw [hsq]; ring

/-- Partial $y$-derivative of `antiOne`:
$\partial_y (-\sqrt{x^2 + y^2} / (x y)) = x / (y^2 \sqrt{x^2 + y^2})$. -/
theorem hasDerivAt_antiOne_y {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ antiOne x t) (x / (y ^ 2 * Real.sqrt (x ^ 2 + y ^ 2))) y := by
  convert hasDerivAt_antiOne_x (x := y) (y := x) hy hx using 1
  · ext t; simp only [antiOne_apply, add_comm (x ^ 2), mul_comm x t]
  · rw [add_comm (x ^ 2)]

/-- Mixed partial derivative $\partial_y \partial_x \mathrm{antiOne} = \mathrm{kernelOne}$. -/
theorem hasDerivAt_deriv_x_antiOne_y {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ antiOne s t) x) (kernelOne x y) y := by
  have hev : (fun t ↦ deriv (fun s ↦ antiOne s t) x) =ᶠ[nhds y]
      (fun t ↦ (x ^ 2)⁻¹ * (t / Real.sqrt (x ^ 2 + t ^ 2))) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with t ht
    rw [(hasDerivAt_antiOne_x hx ht).deriv]; ring
  have hbase : HasDerivAt (fun t ↦ (x ^ 2)⁻¹ * (t / Real.sqrt (x ^ 2 + t ^ 2)))
      (kernelOne x y) y := by
    have h1 := (hasDerivAt_div_sqrt_sq_add_sq_same_y (x := x) (y := y) (Or.inl hx)).const_mul
      (x ^ 2)⁻¹
    refine h1.congr_deriv ?_
    simp only [kernelOne_apply, kernelXX_apply]; field_simp
  exact hbase.congr_of_eventuallyEq hev

/-- Mixed partial derivative $\partial_x \partial_y \mathrm{antiOne} = \mathrm{kernelOne}$. -/
theorem hasDerivAt_deriv_y_antiOne_x {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ antiOne s t) y) (kernelOne x y) x := by
  convert hasDerivAt_deriv_x_antiOne_y (x := y) (y := x) hy hx using 1
  · ext s; congr 1; ext t; simp only [antiOne_apply, add_comm (s ^ 2), mul_comm s t]
  · simp only [kernelOne_apply, add_comm (x ^ 2)]

/-! ### 4. Exact 2D Lebesgue Box Integrals and Integrability -/

private lemma norm_inv_sqrt_le_pow {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ^ 2 + y ^ 2) ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) * |x| ^ (-(1 : ℝ) / 2) *
      |y| ^ (-(1 : ℝ) / 2) := by
  have hpos_x : 0 < |x| := abs_pos.mpr hx
  have hpos_y : 0 < |y| := abs_pos.mpr hy
  have h2xy : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  calc (x ^ 2 + y ^ 2) ^ (-(1 : ℝ) / 2)
      ≤ (2 * |x| * |y|) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2xy (by norm_num)
    _ = (2 * |x|) ^ (-(1 : ℝ) / 2) * |y| ^ (-(1 : ℝ) / 2) :=
        Real.mul_rpow (by positivity) hpos_y.le
    _ = (2 : ℝ) ^ (-(1 : ℝ) / 2) * |x| ^ (-(1 : ℝ) / 2) * |y| ^ (-(1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) hpos_x.le]

private lemma integrableOn_abs_rpow_neg_half (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (-(1 : ℝ) / 2)) (Icc a b) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ (-(1 : ℝ) / 2)) volume a b := by
    have hbase : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) volume (-a) (-b) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (IntervalIntegrable.iff_comp_neg (a := a) (b := b)
      (f := fun t : ℝ ↦ (-t) ^ (-(1 : ℝ) / 2))).mpr (by simpa using hbase)
  have hIoc : IntegrableOn (fun t : ℝ ↦ ‖t ^ (-(1 : ℝ) / 2)‖ + ‖(-t) ^ (-(1 : ℝ) / 2)‖)
      (Ioc a b) := (h1.1.norm).add (h2.1.norm)
  refine hIoc.mono' (continuous_abs.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [abs_of_nonpos ht, Real.norm_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht) _)]
    exact le_add_of_nonneg_left (norm_nonneg _)

private lemma integrableOn_of_le_inv_sqrt {f : ℝ × ℝ → ℝ} (x₁ x₂ y₁ y₂ : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc x₁ x₂ ×ˢ Icc y₁ y₂)))
    (hf_bound : ∀ p : ℝ × ℝ, p.1 ≠ 0 → p.2 ≠ 0 →
      ‖f p‖ ≤ (p.1 ^ 2 + p.2 ^ 2) ^ (-(1 : ℝ) / 2)) :
    IntegrableOn f (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
  have hx := (integrableOn_abs_rpow_neg_half x₁ x₂).const_mul ((2 : ℝ) ^ (-(1 : ℝ) / 2))
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦
      (2 : ℝ) ^ (-(1 : ℝ) / 2) * |p.1| ^ (-(1 : ℝ) / 2) * |p.2| ^ (-(1 : ℝ) / 2))
      (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
    simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using
      hx.mul_prod (integrableOn_abs_rpow_neg_half y₁ y₂)
  refine hdom.mono' hf_meas ?_
  have hx0 : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
    have heq : {p : ℝ × ℝ | p.1 = 0} = ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hy0 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    have heq : {p : ℝ × ℝ | p.2 = 0} = (Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
      ext ⟨x, y⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hx0 hy0)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hp
    exact hp
  filter_upwards [ae_restrict_of_ae hae] with p ⟨hx, hy⟩
  exact (hf_bound p hx hy).trans (norm_inv_sqrt_le_pow hx hy)

private lemma div_rpow_three_halves_eq {u : ℝ} (hu : 0 < u) :
    u / u ^ ((3 : ℝ) / 2) = u ^ (-(1 : ℝ) / 2) := by
  calc u / u ^ ((3 : ℝ) / 2) = u ^ (1 : ℝ) / u ^ ((3 : ℝ) / 2) := by rw [Real.rpow_one]
    _ = u ^ ((1 : ℝ) - (3 : ℝ) / 2) := (Real.rpow_sub hu _ _).symm
    _ = u ^ (-(1 : ℝ) / 2) := by norm_num

private lemma measurable_kernel_rpow :
    Measurable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) :=
  ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).pow_const _

/-- Integrability of `kernelXY` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$, including
rectangles containing the origin. -/
theorem integrableOn_kernelXY_box (x₁ x₂ y₁ y₂ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelXY p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
  refine integrableOn_of_le_inv_sqrt x₁ x₂ y₁ y₂
    ((measurable_fst.mul measurable_snd).div measurable_kernel_rpow).aestronglyMeasurable ?_
  intro ⟨x, y⟩ hx hy
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [kernelXY_apply, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hxy : |x| * |y| ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  exact (div_le_div_of_nonneg_right hxy (Real.rpow_pos_of_pos hpos _).le).trans_eq
    (div_rpow_three_halves_eq hpos)

/-- Integrability of `kernelXX` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$, including
rectangles containing the origin. -/
theorem integrableOn_kernelXX_box (x₁ x₂ y₁ y₂ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelXX p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
  refine integrableOn_of_le_inv_sqrt x₁ x₂ y₁ y₂
    ((measurable_fst.pow_const 2).div measurable_kernel_rpow).aestronglyMeasurable ?_
  intro ⟨x, y⟩ hx hy
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [kernelXX_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg y))
    (Real.rpow_pos_of_pos hpos _).le).trans_eq (div_rpow_three_halves_eq hpos)

/-- Integrability of `kernelYY` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$, including
rectangles containing the origin. -/
theorem integrableOn_kernelYY_box (x₁ x₂ y₁ y₂ : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelYY p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) := by
  refine integrableOn_of_le_inv_sqrt x₁ x₂ y₁ y₂
    ((measurable_snd.pow_const 2).div measurable_kernel_rpow).aestronglyMeasurable ?_
  intro ⟨x, y⟩ hx hy
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  rw [kernelYY_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg y),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  exact (div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg x))
    (Real.rpow_pos_of_pos hpos _).le).trans_eq (div_rpow_three_halves_eq hpos)

private lemma continuousOn_kernel_rpow_ne_zero {x₁ x₂ y₁ y₂ : ℝ}
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    ∀ p ∈ Icc x₁ x₂ ×ˢ Icc y₁ y₂, (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by
  intro ⟨x, y⟩ hp
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact h0 hp
  exact (Real.rpow_pos_of_pos (sq_add_sq_pos_of_ne hne) _).ne'

private lemma continuousOn_kernel_rpow (s : Set (ℝ × ℝ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) s :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.rpow_const
    (fun _ _ ↦ Or.inr (by norm_num))

/-- Integrability of `kernelX0` on any closed rectangle avoiding the origin. -/
theorem integrableOn_kernelX0_box {x₁ x₂ y₁ y₂ : ℝ}
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelX0 p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (continuous_fst.continuousOn.div (continuousOn_kernel_rpow _)
      (continuousOn_kernel_rpow_ne_zero h0))

/-- Integrability of `kernelY0` on any closed rectangle avoiding the origin. -/
theorem integrableOn_kernelY0_box {x₁ x₂ y₁ y₂ : ℝ}
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelY0 p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (continuous_snd.continuousOn.div (continuousOn_kernel_rpow _)
      (continuousOn_kernel_rpow_ne_zero h0))

private lemma integrableOn_kernelOne_box {x₁ x₂ y₁ y₂ : ℝ}
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ kernelOne p.1 p.2) (Icc x₁ x₂ ×ˢ Icc y₁ y₂) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (continuousOn_const.div (continuousOn_kernel_rpow _) (continuousOn_kernel_rpow_ne_zero h0))

private lemma setIntegral_box_eq_iterated {f : ℝ × ℝ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hint : IntegrableOn f (Icc x₁ x₂ ×ˢ Icc y₁ y₂)) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, f p = ∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) := by
  rw [Measure.volume_eq_prod, setIntegral_prod f hint,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]

private lemma setIntegral_box_eq_iterated_yx {f : ℝ × ℝ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hint : IntegrableOn f (Icc x₁ x₂ ×ˢ Icc y₁ y₂)) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, f p = ∫ y in y₁..y₂, ∫ x in x₁..x₂, f (x, y) := by
  rw [Measure.volume_eq_prod]
  have hint' : Integrable f ((volume.restrict (Icc x₁ x₂)).prod (volume.restrict (Icc y₁ y₂))) := by
    simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hint
  rw [← Measure.prod_restrict, integral_prod_symm f hint',
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]

private lemma integral_sub_of_hasDerivAt_cont (f : ℝ → ℝ) {f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hcont : ContinuousOn f' (Icc a b)) :
    ∫ x in a..b, f' x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)

private lemma continuousOn_rpow_const_sum (x : ℝ) (s : Set ℝ) :
    ContinuousOn (fun y : ℝ ↦ (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2)) s :=
  (continuousOn_const.add (continuousOn_id.pow 2)).rpow_const (fun _ _ ↦ Or.inr (by norm_num))

/-- Exact 2D box integral of `kernelX0` on $[x_1, x_2] \times [y_1, y_2]$ avoiding the origin
with $x_1 \ne 0$ and $x_2 \ne 0$. -/
theorem integral_kernelX0_box {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelX0 p.1 p.2 = rectEval antiX0 x₁ x₂ y₁ y₂ := by
  rw [setIntegral_box_eq_iterated_yx hx.le hy.le (integrableOn_kernelX0_box h0)]
  have hinner : ∀ y ∈ uIcc y₁ y₂, ∫ x in x₁..x₂, kernelX0 x y =
      (-(Real.sqrt (x₂ ^ 2 + y ^ 2))⁻¹) - (-(Real.sqrt (x₁ ^ 2 + y ^ 2))⁻¹) := by
    intro y hy_mem; rw [uIcc_of_le hy.le] at hy_mem
    have hcont : ContinuousOn (fun x ↦ kernelX0 x y) (Icc x₁ x₂) :=
      continuousOn_id.div
        (((continuousOn_id.pow 2).add continuousOn_const).rpow_const
          (fun _ _ ↦ Or.inr (by norm_num)))
        (fun x hx_mem ↦ continuousOn_kernel_rpow_ne_zero h0 (x, y) ⟨hx_mem, hy_mem⟩)
    refine integral_sub_of_hasDerivAt_cont (fun t ↦ -(Real.sqrt (t ^ 2 + y ^ 2))⁻¹) hx.le
      (fun x hx_mem ↦ ?_) hcont
    rw [uIcc_of_le hx.le] at hx_mem
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; exact h0 ⟨hx_mem, hy_mem⟩
    exact hasDerivAt_neg_inv_sqrt_sq_add_sq_x hne
  rw [intervalIntegral.integral_congr hinner]
  have hc : ∀ a : ℝ, a ≠ 0 → Continuous (fun y : ℝ ↦ -(Real.sqrt (a ^ 2 + y ^ 2))⁻¹) :=
    fun a ha ↦ (((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀ fun _ ↦
      (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne (Or.inl ha))).ne').neg
  rw [integral_sub_of_hasDerivAt_cont (fun t ↦ antiX0 x₂ t - antiX0 x₁ t) hy.le
    (fun _ _ ↦ (hasDerivAt_antiX0_y (Or.inl hx₂)).sub (hasDerivAt_antiX0_y (Or.inl hx₁)))
    ((hc x₂ hx₂).sub (hc x₁ hx₁)).continuousOn]
  simp only [rectEval_apply]; ring

/-- Exact 2D box integral of `kernelY0` on $[x_1, x_2] \times [y_1, y_2]$ avoiding the origin
with $y_1 \ne 0$ and $y_2 \ne 0$. -/
theorem integral_kernelY0_box {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelY0 p.1 p.2 = rectEval antiY0 x₁ x₂ y₁ y₂ := by
  have h0' : ((0 : ℝ), (0 : ℝ)) ∉ Icc y₁ y₂ ×ˢ Icc x₁ x₂ := fun h ↦ h0 ⟨h.2, h.1⟩
  have hswap : ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelY0 p.1 p.2 =
      ∫ p in Icc y₁ y₂ ×ˢ Icc x₁ x₂, kernelX0 p.1 p.2 := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ⟨y, x⟩ _ ↦ ?_
    simp only [Prod.swap_prod_mk, kernelY0_apply, kernelX0_apply, add_comm (x ^ 2)]
  rw [hswap, integral_kernelX0_box hy hx hy₁ hy₂ h0']
  simp only [rectEval_apply, antiX0_apply, antiY0_apply, add_comm]; ring

private lemma intervalIntegral_neg_div_sqrt_zero (a b : ℝ) (hab : a ≤ b) :
    ∫ x in a..b, (-x / Real.sqrt (x ^ 2 + 0 ^ 2)) = antiXY b 0 - antiXY a 0 := by
  have hanti : ∀ t : ℝ, antiXY t 0 = -|t| := fun t ↦ by
    simp only [antiXY_apply, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
  have hsub : ∀ u v : ℝ, u ≤ v → (0 ≤ u ∨ v ≤ 0) →
      ∫ x in u..v, (-x / Real.sqrt (x ^ 2 + 0 ^ 2)) = antiXY v 0 - antiXY u 0 := by
    intro u v huv hsign; rw [hanti v, hanti u]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ v := by rw [ae_iff]; simp
    rcases hsign with hu | hv
    · have hcongr : ∀ᵐ x ∂volume, x ∈ uIoc u v →
          -x / Real.sqrt (x ^ 2 + 0 ^ 2) = -(1 : ℝ) := by
        filter_upwards [hne] with x _ hxmem; rw [uIoc_of_le huv] at hxmem
        have hpos : 0 < x := lt_of_le_of_lt hu hxmem.1
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hpos,
          neg_div, div_self hpos.ne']
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
        smul_eq_mul, abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]; ring
    · have hcongr : ∀ᵐ x ∂volume, x ∈ uIoc u v →
          -x / Real.sqrt (x ^ 2 + 0 ^ 2) = (1 : ℝ) := by
        filter_upwards [hne] with x hxv hxmem; rw [uIoc_of_le huv] at hxmem
        have hneg : x < 0 := lt_of_lt_of_le (lt_of_le_of_ne hxmem.2 hxv) hv
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hneg,
          div_self (neg_pos.mpr hneg).ne']
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
        smul_eq_mul, abs_of_nonpos hv, abs_of_nonpos (huv.trans hv)]; ring
  rcases le_or_gt 0 a with ha | ha
  · exact hsub a b hab (Or.inl ha)
  · rcases le_or_gt b 0 with hb | hb
    · exact hsub a b hab (Or.inr hb)
    · have hint : ∀ u v : ℝ, IntervalIntegrable
          (fun x ↦ -x / Real.sqrt (x ^ 2 + 0 ^ 2)) volume u v := by
        intro u v
        refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
          (continuous_id.neg.measurable.div
            (((continuous_id.pow 2).add continuous_const).sqrt.measurable)).aestronglyMeasurable ?_
        filter_upwards with x
        change ‖-x / Real.sqrt (x ^ 2 + 0 ^ 2)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_div, abs_neg, zero_pow (by norm_num), add_zero,
          Real.sqrt_sq_eq_abs, abs_abs]
        by_cases hx0 : x = 0
        · simp [hx0]
        · rw [div_self (abs_pos.mpr hx0).ne']
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a 0) (hint 0 b),
        hsub a 0 ha.le (Or.inr le_rfl), hsub 0 b hb.le (Or.inl le_rfl)]; ring

/-- Exact 2D box integral of `kernelXY` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$,
including rectangles containing the origin. -/
theorem integral_kernelXY_box {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelXY p.1 p.2 = rectEval antiXY x₁ x₂ y₁ y₂ := by
  rw [setIntegral_box_eq_iterated hx.le hy.le (integrableOn_kernelXY_box x₁ x₂ y₁ y₂)]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc x₁ x₂ → ∫ y in y₁..y₂, kernelXY x y =
      (-x / Real.sqrt (x ^ 2 + y₂ ^ 2)) - (-x / Real.sqrt (x ^ 2 + y₁ ^ 2)) := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with x hx0 _
    have hcont : ContinuousOn (fun y ↦ kernelXY x y) (Icc y₁ y₂) :=
      (continuousOn_const.mul continuousOn_id).div (continuousOn_rpow_const_sum x _)
        (fun _ _ ↦ (Real.rpow_pos_of_pos (sq_add_sq_pos_of_ne (Or.inl hx0)) _).ne')
    refine integral_sub_of_hasDerivAt_cont (fun t ↦ -x / Real.sqrt (x ^ 2 + t ^ 2)) hy.le
      (fun y _ ↦ ?_) hcont
    have h1 := (hasDerivAt_inv_sqrt_sq_add_sq_y (x := x) (y := y) (Or.inl hx0)).const_mul (-x)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    simp only [kernelXY_apply, kernelY0_apply]; ring
  rw [intervalIntegral.integral_congr_ae hae]
  have h1 : ∀ a : ℝ, ∫ x in x₁..x₂, (-x / Real.sqrt (x ^ 2 + a ^ 2)) =
      antiXY x₂ a - antiXY x₁ a := by
    intro a
    by_cases ha : a = 0
    · subst ha; exact intervalIntegral_neg_div_sqrt_zero x₁ x₂ hx.le
    · have hcont : ContinuousOn (fun x ↦ -x / Real.sqrt (x ^ 2 + a ^ 2)) (Icc x₁ x₂) :=
        continuousOn_id.neg.div (((continuousOn_id.pow 2).add continuousOn_const).sqrt)
          (fun _ _ ↦ (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne (Or.inr ha))).ne')
      refine integral_sub_of_hasDerivAt_cont (fun t ↦ antiXY t a) hx.le (fun x _ ↦ ?_) hcont
      simpa [neg_div] using hasDerivAt_antiXY_x (x := x) (y := a) (Or.inr ha)
  have hint_sub : ∀ a : ℝ,
      IntervalIntegrable (fun x ↦ -x / Real.sqrt (x ^ 2 + a ^ 2)) volume x₁ x₂ := by
    intro a
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      (continuous_id.neg.measurable.div
        (((continuous_id.pow 2).add continuous_const).sqrt.measurable)).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖-x / Real.sqrt (x ^ 2 + a ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h0 : Real.sqrt (x ^ 2 + a ^ 2) = 0
    · rw [h0, div_zero]; exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg a))
  rw [intervalIntegral.integral_sub (hint_sub y₂) (hint_sub y₁), h1 y₂, h1 y₁]
  simp only [rectEval_apply]; ring

/-- Exact 2D box integral of `kernelXX` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$
with $y_1 \ne 0$ and $y_2 \ne 0$, including rectangles containing the origin. -/
theorem integral_kernelXX_box {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelXX p.1 p.2 = rectEval antiXX x₁ x₂ y₁ y₂ := by
  rw [setIntegral_box_eq_iterated hx.le hy.le (integrableOn_kernelXX_box x₁ x₂ y₁ y₂)]
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc x₁ x₂ → ∫ y in y₁..y₂, kernelXX x y =
      (y₂ / Real.sqrt (x ^ 2 + y₂ ^ 2)) - (y₁ / Real.sqrt (x ^ 2 + y₁ ^ 2)) := by
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with x hx0 _
    exact integral_sub_of_hasDerivAt_cont (fun t ↦ t / Real.sqrt (x ^ 2 + t ^ 2)) hy.le
      (fun _ _ ↦ hasDerivAt_div_sqrt_sq_add_sq_same_y (Or.inl hx0))
      (continuousOn_const.div (continuousOn_rpow_const_sum x _)
        fun _ _ ↦ (Real.rpow_pos_of_pos (sq_add_sq_pos_of_ne (Or.inl hx0)) _).ne')
  rw [intervalIntegral.integral_congr_ae hae]
  have hc : ∀ b : ℝ, b ≠ 0 → Continuous (fun x : ℝ ↦ b / Real.sqrt (x ^ 2 + b ^ 2)) :=
    fun b hb ↦ continuous_const.div (((continuous_id.pow 2).add continuous_const).sqrt)
      fun _ ↦ (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne (Or.inr hb))).ne'
  rw [integral_sub_of_hasDerivAt_cont (fun t ↦ antiXX t y₂ - antiXX t y₁) hx.le
    (fun _ _ ↦ (hasDerivAt_antiXX_x (Or.inl hy₂)).sub (hasDerivAt_antiXX_x (Or.inl hy₁)))
    ((hc y₂ hy₂).sub (hc y₁ hy₁)).continuousOn]
  simp only [rectEval_apply]; ring

/-- Exact 2D box integral of `kernelYY` on any closed rectangle $[x_1, x_2] \times [y_1, y_2]$
with $x_1 \ne 0$ and $x_2 \ne 0$, including rectangles containing the origin. -/
theorem integral_kernelYY_box {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelYY p.1 p.2 = rectEval antiYY x₁ x₂ y₁ y₂ := by
  have hswap : ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelYY p.1 p.2 =
      ∫ p in Icc y₁ y₂ ×ˢ Icc x₁ x₂, kernelXX p.1 p.2 := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ⟨y, x⟩ _ ↦ ?_
    simp only [Prod.swap_prod_mk, kernelYY_apply, kernelXX_apply, add_comm (x ^ 2)]
  rw [hswap, integral_kernelXX_box hy hx hx₁ hx₂]
  simp only [rectEval_apply, antiXX_apply, antiYY_apply, add_comm]; ring

/-- Exact 2D box integral of `kernelOne` on $[x_1, x_2] \times [y_1, y_2]$ avoiding both
coordinate axes ($0 \notin [x_1, x_2]$ and $0 \notin [y_1, y_2]$). -/
theorem integral_kernelOne_box {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hx0 : (0 : ℝ) ∉ Icc x₁ x₂) (hy0 : (0 : ℝ) ∉ Icc y₁ y₂) :
    ∫ p in Icc x₁ x₂ ×ˢ Icc y₁ y₂, kernelOne p.1 p.2 = rectEval antiOne x₁ x₂ y₁ y₂ := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∉ Icc x₁ x₂ ×ˢ Icc y₁ y₂ := fun h ↦ hx0 h.1
  rw [setIntegral_box_eq_iterated hx.le hy.le (integrableOn_kernelOne_box h0)]
  have hinner : ∀ x ∈ uIcc x₁ x₂, ∫ y in y₁..y₂, kernelOne x y =
      (y₂ / (x ^ 2 * Real.sqrt (x ^ 2 + y₂ ^ 2))) -
        (y₁ / (x ^ 2 * Real.sqrt (x ^ 2 + y₁ ^ 2))) := by
    intro x hx_mem; rw [uIcc_of_le hx.le] at hx_mem
    have hx_ne : x ≠ 0 := fun h ↦ hx0 (h ▸ hx_mem)
    refine integral_sub_of_hasDerivAt_cont (fun t ↦ t / (x ^ 2 * Real.sqrt (x ^ 2 + t ^ 2))) hy.le
      (fun y _ ↦ ?_) (continuousOn_const.div (continuousOn_rpow_const_sum x _)
        fun _ _ ↦ (Real.rpow_pos_of_pos (sq_add_sq_pos_of_ne (Or.inl hx_ne)) _).ne')
    have h1 := (hasDerivAt_div_sqrt_sq_add_sq_same_y (x := x) (y := y) (Or.inl hx_ne)).const_mul
      (x ^ 2)⁻¹
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv ?_
    simp only [kernelOne_apply, kernelXX_apply]; field_simp
  rw [intervalIntegral.integral_congr hinner]
  have hy₁ : y₁ ≠ 0 := fun h ↦ hy0 (h ▸ left_mem_Icc.mpr hy.le)
  have hy₂ : y₂ ≠ 0 := fun h ↦ hy0 (h ▸ right_mem_Icc.mpr hy.le)
  have houter_deriv : ∀ x ∈ uIcc x₁ x₂, HasDerivAt (fun t ↦ antiOne t y₂ - antiOne t y₁)
      ((y₂ / (x ^ 2 * Real.sqrt (x ^ 2 + y₂ ^ 2))) -
        (y₁ / (x ^ 2 * Real.sqrt (x ^ 2 + y₁ ^ 2)))) x := by
    intro x hx_mem; rw [uIcc_of_le hx.le] at hx_mem
    have hx_ne : x ≠ 0 := fun h ↦ hx0 (h ▸ hx_mem)
    exact (hasDerivAt_antiOne_x hx_ne hy₂).sub (hasDerivAt_antiOne_x hx_ne hy₁)
  have hc : ∀ b : ℝ, b ≠ 0 →
      ContinuousOn (fun x : ℝ ↦ b / (x ^ 2 * Real.sqrt (x ^ 2 + b ^ 2))) (Icc x₁ x₂) := by
    intro b hb
    refine continuousOn_const.div
      ((continuousOn_id.pow 2).mul (((continuousOn_id.pow 2).add continuousOn_const).sqrt)) ?_
    intro x hx_mem; have hx_ne : x ≠ 0 := fun h ↦ hx0 (h ▸ hx_mem)
    exact mul_ne_zero (pow_ne_zero 2 hx_ne)
      (Real.sqrt_pos.mpr (sq_add_sq_pos_of_ne (Or.inr hb))).ne'
  rw [integral_sub_of_hasDerivAt_cont (fun t ↦ antiOne t y₂ - antiOne t y₁) hx.le houter_deriv
    ((hc y₂ hy₂).sub (hc y₁ hy₁))]
  simp only [rectEval_apply]; ring

/-! ### 5. Exact Self-Cell Corner Evaluations on $[-a, a] \times [-a, a]$ -/

/-- Exact self-cell corner evaluation of `antiX0` on $[-a, a]^2$ vanishes for every real $a$. -/
theorem rectEval_antiX0_symm (a : ℝ) : rectEval antiX0 (-a) a (-a) a = 0 := by
  refine rectEval_eq_zero_of_even_x_symm (fun x y ↦ ?_) a (-a) a; simp only [antiX0_apply, neg_sq]

/-- Exact self-cell corner evaluation of `antiY0` on $[-a, a]^2$ vanishes for every real $a$. -/
theorem rectEval_antiY0_symm (a : ℝ) : rectEval antiY0 (-a) a (-a) a = 0 := by
  refine rectEval_eq_zero_of_even_y_symm (fun x y ↦ ?_) (-a) a a; simp only [antiY0_apply, neg_sq]

/-- Exact self-cell corner evaluation of `antiXY` on $[-a, a]^2$ vanishes for every real $a$. -/
theorem rectEval_antiXY_symm (a : ℝ) : rectEval antiXY (-a) a (-a) a = 0 := by
  refine rectEval_eq_zero_of_even_x_symm (fun x y ↦ ?_) a (-a) a; simp only [antiXY_apply, neg_sq]

/-- Exact self-cell corner evaluation of `antiXX` on $[-a, a]^2$ equals
$4 a \ln(1 + \sqrt{2})$ for $a > 0$. -/
theorem rectEval_antiXX_symm {a : ℝ} (ha : 0 < a) :
    rectEval antiXX (-a) a (-a) a = 4 * a * Real.log (1 + Real.sqrt 2) := by
  have hsqrt : Real.sqrt (a ^ 2 + a ^ 2) = a * Real.sqrt 2 := by
    rw [show a ^ 2 + a ^ 2 = a ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hpos1 : 0 < 1 + Real.sqrt 2 := by positivity
  have hpos2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hinv : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  have hlog_pos : Real.log (a + a * Real.sqrt 2) = Real.log a + Real.log (1 + Real.sqrt 2) := by
    rw [show a + a * Real.sqrt 2 = a * (1 + Real.sqrt 2) by ring, Real.log_mul ha.ne' hpos1.ne']
  have hlog_neg : Real.log (-a + a * Real.sqrt 2) = Real.log a - Real.log (1 + Real.sqrt 2) := by
    rw [show -a + a * Real.sqrt 2 = a * (Real.sqrt 2 - 1) by ring,
      Real.log_mul ha.ne' hpos2.ne', hinv, Real.log_inv]; ring
  simp only [rectEval_apply, antiXX_apply, neg_sq, hsqrt, hlog_pos, hlog_neg]; ring

/-- Exact self-cell corner evaluation of `antiYY` on $[-a, a]^2$ equals
$4 a \ln(1 + \sqrt{2})$ for $a > 0$. -/
theorem rectEval_antiYY_symm {a : ℝ} (ha : 0 < a) :
    rectEval antiYY (-a) a (-a) a = 4 * a * Real.log (1 + Real.sqrt 2) := by
  have hswap : rectEval antiYY (-a) a (-a) a = rectEval antiXX (-a) a (-a) a := by
    simp only [rectEval_apply, antiYY_apply, antiXX_apply, neg_sq]; ring
  rw [hswap, rectEval_antiXX_symm ha]

end Papers.arxiv_1210_1912

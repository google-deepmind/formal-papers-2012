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

public import Papers.arxiv_1210_1912.CartesianAntiderivatives
public import Papers.arxiv_1210_1912.Defs
public import Papers.arxiv_1210_1912.FFTConvolution

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cartesian Thin-Disk Force Calculation and Exact Principal-Value Recovery

This module formalizes the uniform Cartesian grid self-gravitational force calculation for
infinitesimally thin gaseous disks under standard Lean axioms, establishing closed-form lag
kernels, exact cell-box Lebesgue integral identities, two-dimensional FFT convolution recovery,
and exact Cauchy principal-value evaluation for cellwise-linear surface densities.

## Main declarations

* **Shifted cell-interface offsets & closed-form Cartesian lag kernels**:
  `CartesianGrid.lagLeft`, `CartesianGrid.lagRight`, `CartesianGrid.lagLeft_lt_lagRight`,
  `CartesianGrid.lagLeft_ne_zero`, `CartesianGrid.lagRight_ne_zero`,
  `CartesianGrid.zero_notMem_Icc_lag`, `CartesianGrid.edgeX_sub_centerX_eq_lagLeft`,
  `CartesianGrid.edgeX_succ_sub_centerX_eq_lagRight`,
  `cartesianKernelX0`, `cartesianKernelXX`, `cartesianKernelXY`,
  `cartesianKernelY0`, `cartesianKernelYX`, `cartesianKernelYY`,
  `cartesianKernelYXPrinted`, `cartesianKernelYYPrinted`.
* **Exact self-cell evaluations (`dxLag = 0`, `dyLag = 0`)**:
  `cartesianKernelX0_zero`, `cartesianKernelY0_zero`, `cartesianKernelXY_zero`,
  `cartesianKernelYX_zero`, `cartesianKernelXX_zero`, `cartesianKernelYY_zero`.
* **Exact 2D Lebesgue cell-box integral identities & Appendix A counterexamples**:
  `integrableOn_forceXKernel_cellBox`, `integral_forceXKernel_cellBox`,
  `integrableOn_forceYKernel_cellBox`, `integral_forceYKernel_cellBox`,
  `integrableOn_forceXKernel_mul_sub_x_cellBox`, `integral_forceXKernel_mul_sub_x_cellBox`,
  `integrableOn_forceXKernel_mul_sub_y_cellBox`, `integral_forceXKernel_mul_sub_y_cellBox`,
  `integrableOn_forceYKernel_mul_sub_x_cellBox`, `integral_forceYKernel_mul_sub_x_cellBox`,
  `integrableOn_forceYKernel_mul_sub_y_cellBox`, `integral_forceYKernel_mul_sub_y_cellBox`,
  `appendixA_cartesianKernelYXPrinted_ne_integral`,
  `appendixA_cartesianKernelYYPrinted_ne_integral`.
* **Discrete force convolutions, 2D FFT recovery, and exact Cauchy principal-value theorem**:
  `cartesianForceX0`, `cartesianForceXX`, `cartesianForceXY`, `cartesianForceX`,
  `cartesianForceY0`, `cartesianForceYX`, `cartesianForceYY`, `cartesianForceY`,
  `cartesianMethodForceX`, `cartesianMethodForceY`,
  `unitaryDFT2D_recover_cartesianForceX`, `unitaryDFT2D_recover_cartesianForceY`,
  `piecewiseLinearDensity`, `piecewiseLinearDensity_eq_zero_of_notMem_domain`,
  `piecewiseLinearDensity_ae_eq_on_cellBox`, `tendsto_setIntegral_excised_of_integrableOn`,
  `setIntegral_excised_eq_inter_domain`, `abs_forceXKernel_le_inv_sq`,
  `abs_forceYKernel_le_inv_sq`,
  `hasThinDiskForceXPV_piecewiseLinearDensity`, `thinDiskForceXPV_piecewiseLinearDensity`,
  `hasThinDiskForceYPV_piecewiseLinearDensity`, `thinDiskForceYPV_piecewiseLinearDensity`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`):
  - Section 3 (`\label{secCartesian}`, `\label{eqnFxFy}`–`\label{K0iijj}`, lines 297–426):
    `cartesianKernelX0`, `cartesianKernelXX`, `cartesianKernelXY`,
    `integral_forceXKernel_cellBox`, `integral_forceXKernel_mul_sub_x_cellBox`,
    `integral_forceXKernel_mul_sub_y_cellBox`, `cartesianForceX0`, `cartesianForceXX`,
    `cartesianForceXY`, `cartesianForceX`, `cartesianMethodForceX`,
    `hasThinDiskForceXPV_piecewiseLinearDensity`.
  - Section 6 (lines 1345–1353): `unitaryDFT2D_recover_cartesianForceX`,
    `unitaryDFT2D_recover_cartesianForceY`.
  - Appendix A (`\label{eqn:K0A}`–`\label{Fxy0jiA}`, lines 1425–1523):
    `cartesianKernelY0`, `cartesianKernelYX`, `cartesianKernelYY`,
    `cartesianKernelYXPrinted`, `cartesianKernelYYPrinted`,
    `integral_forceYKernel_cellBox`, `integral_forceYKernel_mul_sub_x_cellBox`,
    `integral_forceYKernel_mul_sub_y_cellBox`, `cartesianForceY0`, `cartesianForceYX`,
    `cartesianForceYY`, `cartesianForceY`, `cartesianMethodForceY`,
    `hasThinDiskForceYPV_piecewiseLinearDensity`.

## Formalization notes

* Appendix A (lines 1509–1521): after correctly decomposing $(\bar y - y_j)(\bar y - y_{j'})$ and
  $(\bar y - y_j)(\bar x - x_{i'})$ in lines 1504–1506, the displayed closed forms swap the
  right-hand sides of $\mathcal{K}^{y,x}_{i-i',j-j'}$ and $\mathcal{K}^{y,y}_{i-i',j-j'}$
  (`cartesianKernelYXPrinted`, `cartesianKernelYYPrinted`). On `CartesianGrid.example1 5` at the
  self-cell $(0, 0)$, the exact integrals equal $0$ and $2 \Delta x \ln(1 + \sqrt{2}) > 0$,
  disproving both swapped formulas (`appendixA_cartesianKernelYXPrinted_ne_integral`,
  `appendixA_cartesianKernelYYPrinted_ne_integral`).
-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set

namespace Papers.arxiv_1210_1912

/-! ### 1. Shifted Cell-Interface Offsets and Closed-Form Cartesian Lag Kernels -/

namespace CartesianGrid

/-- Left shifted cell-interface offset $(-\mathrm{lag} - 1/2)\,\Delta x$ for integer index lag. -/
noncomputable def lagLeft (g : CartesianGrid) (lag : ℤ) : ℝ := (-(lag : ℝ) - 1 / 2) * g.dx
theorem lagLeft_def (g : CartesianGrid) :
    g.lagLeft = fun lag : ℤ ↦ (-(lag : ℝ) - 1 / 2) * g.dx := by rfl
@[simp, grind =] theorem lagLeft_apply (g : CartesianGrid) (lag : ℤ) :
    g.lagLeft lag = (-(lag : ℝ) - 1 / 2) * g.dx := by rfl

/-- Right shifted cell-interface offset $(-\mathrm{lag} + 1/2)\,\Delta x$ for integer index lag. -/
noncomputable def lagRight (g : CartesianGrid) (lag : ℤ) : ℝ := (-(lag : ℝ) + 1 / 2) * g.dx
theorem lagRight_def (g : CartesianGrid) :
    g.lagRight = fun lag : ℤ ↦ (-(lag : ℝ) + 1 / 2) * g.dx := by rfl
@[simp, grind =] theorem lagRight_apply (g : CartesianGrid) (lag : ℤ) :
    g.lagRight lag = (-(lag : ℝ) + 1 / 2) * g.dx := by rfl

/-- At zero index lag, `lagLeft` equals $-\Delta x / 2$. -/
theorem lagLeft_zero (g : CartesianGrid) : g.lagLeft 0 = -(g.dx / 2) := by
  rw [lagLeft_apply]; push_cast; ring

/-- At zero index lag, `lagRight` equals $+\Delta x / 2$. -/
theorem lagRight_zero (g : CartesianGrid) : g.lagRight 0 = g.dx / 2 := by
  rw [lagRight_apply]; push_cast; ring

/-- The left shifted offset is strictly less than the right shifted offset. -/
theorem lagLeft_lt_lagRight (g : CartesianGrid) (lag : ℤ) : g.lagLeft lag < g.lagRight lag := by
  rw [lagLeft_apply, lagRight_apply]; linarith [g.dx_pos]

/-- Every half-integer shifted left edge offset is strictly nonzero. -/
theorem lagLeft_ne_zero (g : CartesianGrid) (lag : ℤ) : g.lagLeft lag ≠ 0 := by
  rw [lagLeft_apply]; refine mul_ne_zero (fun h ↦ ?_) g.dx_pos.ne'
  have h2 : ((2 * lag : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have hint := Int.cast_injective h2; omega

/-- Every half-integer shifted right edge offset is strictly nonzero. -/
theorem lagRight_ne_zero (g : CartesianGrid) (lag : ℤ) : g.lagRight lag ≠ 0 := by
  rw [lagRight_apply]; refine mul_ne_zero (fun h ↦ ?_) g.dx_pos.ne'
  have h2 : ((2 * lag : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hint := Int.cast_injective h2; omega

/-- For nonzero integer lag, zero does not belong to `[g.lagLeft lag, g.lagRight lag]`. -/
theorem zero_notMem_Icc_lag (g : CartesianGrid) {lag : ℤ} (hlag : lag ≠ 0) :
    (0 : ℝ) ∉ Icc (g.lagLeft lag) (g.lagRight lag) := by
  rintro ⟨h1, h2⟩
  rw [lagLeft_apply] at h1; rw [lagRight_apply] at h2
  have hlo := nonpos_of_mul_nonpos_left h1 g.dx_pos
  have hhi := nonneg_of_mul_nonneg_left h2 g.dx_pos
  have hz1 : (-1 : ℤ) ≤ 2 * lag := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ 2 * (lag : ℝ))
  have hz2 : 2 * lag ≤ (1 : ℤ) := by exact_mod_cast (by linarith : 2 * (lag : ℝ) ≤ (1 : ℝ))
  omega

/-- The left edge of cell `i'` shifted by `centerX i` equals `g.lagLeft (i - i')`. -/
theorem edgeX_sub_centerX_eq_lagLeft (g : CartesianGrid) (i i' : Fin g.numZones) :
    g.edgeX i'.val - g.centerX i = g.lagLeft ((i.val : ℤ) - i'.val) := by
  rw [g.edgeX_sub_centerX i'.val i, lagLeft_apply]; push_cast; ring

/-- The right edge of cell `i'` shifted by `centerX i` equals `g.lagRight (i - i')`. -/
theorem edgeX_succ_sub_centerX_eq_lagRight (g : CartesianGrid) (i i' : Fin g.numZones) :
    g.edgeX (i'.val + 1) - g.centerX i = g.lagRight ((i.val : ℤ) - i'.val) := by
  rw [g.edgeX_sub_centerX (i'.val + 1) i, lagRight_apply]; push_cast; ring

end CartesianGrid

/-- Closed-form Cartesian zeroth-moment $x$-force lag kernel $\mathcal{K}^{x,0}_{\Delta i,\Delta j}$
evaluated via `rectEval antiX0` on the shifted cell interfaces. -/
noncomputable def cartesianKernelX0 (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  rectEval antiX0 (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelX0_def (g : CartesianGrid) : cartesianKernelX0 g = fun (dxLag dyLag : ℤ) ↦
    rectEval antiX0 (g.lagLeft dxLag) (g.lagRight dxLag)
      (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelX0_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelX0 g dxLag dyLag =
      rectEval antiX0 (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Closed-form Cartesian $x$-slope $x$-force lag kernel $\mathcal{K}^{x,x}_{\Delta i,\Delta j}$. -/
noncomputable def cartesianKernelXX (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dxLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
    rectEval antiXX (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelXX_def (g : CartesianGrid) : cartesianKernelXX g = fun (dxLag dyLag : ℤ) ↦
    (dxLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
      rectEval antiXX (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelXX_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelXX g dxLag dyLag =
      (dxLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
        rectEval antiXX (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Closed-form Cartesian $y$-slope $x$-force lag kernel $\mathcal{K}^{x,y}_{\Delta i,\Delta j}$. -/
noncomputable def cartesianKernelXY (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dyLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
    rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelXY_def (g : CartesianGrid) : cartesianKernelXY g = fun (dxLag dyLag : ℤ) ↦
    (dyLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
      rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelXY_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelXY g dxLag dyLag =
      (dyLag : ℝ) * g.dx * cartesianKernelX0 g dxLag dyLag +
        rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Closed-form Cartesian zeroth-moment $y$-force lag kernel $\mathcal{K}^{y,0}_{\Delta i,\Delta j}$
evaluated via `rectEval antiY0` on the shifted cell interfaces. -/
noncomputable def cartesianKernelY0 (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  rectEval antiY0 (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelY0_def (g : CartesianGrid) : cartesianKernelY0 g = fun (dxLag dyLag : ℤ) ↦
    rectEval antiY0 (g.lagLeft dxLag) (g.lagRight dxLag)
      (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelY0_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelY0 g dxLag dyLag =
      rectEval antiY0 (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Repaired exact closed-form Cartesian $x$-slope $y$-force lag kernel
$\mathcal{K}^{y,x}_{\Delta i,\Delta j}$. -/
noncomputable def cartesianKernelYX (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
    rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelYX_def (g : CartesianGrid) : cartesianKernelYX g = fun (dxLag dyLag : ℤ) ↦
    (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
      rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelYX_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelYX g dxLag dyLag =
      (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Repaired exact closed-form Cartesian $y$-slope $y$-force lag kernel
$\mathcal{K}^{y,y}_{\Delta i,\Delta j}$. -/
noncomputable def cartesianKernelYY (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
    rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelYY_def (g : CartesianGrid) : cartesianKernelYY g = fun (dxLag dyLag : ℤ) ↦
    (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
      rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag)
        (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelYY_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelYY g dxLag dyLag =
      (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Verbatim printed expression for $\mathcal{K}^{y,x}$ in the source appendix, where the
right-hand sides of $\mathcal{K}^{y,x}$ and $\mathcal{K}^{y,y}$ were transposed. -/
noncomputable def cartesianKernelYXPrinted (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
    rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelYXPrinted_def (g : CartesianGrid) :
    cartesianKernelYXPrinted g = fun (dxLag dyLag : ℤ) ↦
      (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelYXPrinted_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelYXPrinted g dxLag dyLag =
      (dyLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiYY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-- Verbatim printed expression for $\mathcal{K}^{y,y}$ in the source appendix, where the
right-hand sides of $\mathcal{K}^{y,x}$ and $\mathcal{K}^{y,y}$ were transposed. -/
noncomputable def cartesianKernelYYPrinted (g : CartesianGrid) (dxLag dyLag : ℤ) : ℝ :=
  (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
    rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag) (g.lagLeft dyLag) (g.lagRight dyLag)
theorem cartesianKernelYYPrinted_def (g : CartesianGrid) :
    cartesianKernelYYPrinted g = fun (dxLag dyLag : ℤ) ↦
      (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl
@[simp, grind =] theorem cartesianKernelYYPrinted_apply (g : CartesianGrid) (dxLag dyLag : ℤ) :
    cartesianKernelYYPrinted g dxLag dyLag =
      (dxLag : ℝ) * g.dx * cartesianKernelY0 g dxLag dyLag +
        rectEval antiXY (g.lagLeft dxLag) (g.lagRight dxLag)
          (g.lagLeft dyLag) (g.lagRight dyLag) := by rfl

/-! ### 2. Exact Self-Cell Evaluations (`dxLag = 0`, `dyLag = 0`) -/

/-- The zeroth-moment $x$-force kernel vanishes on the self-cell $(\Delta i, \Delta j) = (0, 0)$. -/
theorem cartesianKernelX0_zero (g : CartesianGrid) : cartesianKernelX0 g 0 0 = 0 := by
  rw [cartesianKernelX0_apply, g.lagLeft_zero, g.lagRight_zero, rectEval_antiX0_symm]

/-- The zeroth-moment $y$-force kernel vanishes on the self-cell $(\Delta i, \Delta j) = (0, 0)$. -/
theorem cartesianKernelY0_zero (g : CartesianGrid) : cartesianKernelY0 g 0 0 = 0 := by
  rw [cartesianKernelY0_apply, g.lagLeft_zero, g.lagRight_zero, rectEval_antiY0_symm]

/-- The cross-moment $x$-force kernel vanishes on the self-cell $(\Delta i, \Delta j) = (0, 0)$. -/
theorem cartesianKernelXY_zero (g : CartesianGrid) : cartesianKernelXY g 0 0 = 0 := by
  rw [cartesianKernelXY_apply, Int.cast_zero, zero_mul, zero_mul, zero_add,
    g.lagLeft_zero, g.lagRight_zero, rectEval_antiXY_symm]

/-- The cross-moment $y$-force kernel vanishes on the self-cell $(\Delta i, \Delta j) = (0, 0)$. -/
theorem cartesianKernelYX_zero (g : CartesianGrid) : cartesianKernelYX g 0 0 = 0 := by
  rw [cartesianKernelYX_apply, Int.cast_zero, zero_mul, zero_mul, zero_add,
    g.lagLeft_zero, g.lagRight_zero, rectEval_antiXY_symm]

/-- Exact self-cell evaluation $\mathcal{K}^{x,x}_{0,0} = 2 \Delta x \ln(1 + \sqrt{2})$. -/
theorem cartesianKernelXX_zero (g : CartesianGrid) :
    cartesianKernelXX g 0 0 = 2 * g.dx * Real.log (1 + Real.sqrt 2) := by
  rw [cartesianKernelXX_apply, Int.cast_zero, zero_mul, zero_mul, zero_add,
    g.lagLeft_zero, g.lagRight_zero, rectEval_antiXX_symm (half_pos g.dx_pos)]; ring

/-- Exact self-cell evaluation $\mathcal{K}^{y,y}_{0,0} = 2 \Delta x \ln(1 + \sqrt{2})$. -/
theorem cartesianKernelYY_zero (g : CartesianGrid) :
    cartesianKernelYY g 0 0 = 2 * g.dx * Real.log (1 + Real.sqrt 2) := by
  rw [cartesianKernelYY_apply, Int.cast_zero, zero_mul, zero_mul, zero_add,
    g.lagLeft_zero, g.lagRight_zero, rectEval_antiYY_symm (half_pos g.dx_pos)]; ring

/-! ### 3. Exact Lebesgue Cell-Box Integral Theorems and Appendix A Counterexamples -/

private noncomputable def lagBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) : Set (ℝ × ℝ) :=
  Icc (g.lagLeft ((i.val : ℤ) - i'.val)) (g.lagRight ((i.val : ℤ) - i'.val)) ×ˢ
    Icc (g.lagLeft ((j.val : ℤ) - j'.val)) (g.lagRight ((j.val : ℤ) - j'.val))

private lemma preimage_addRight_cellBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) :
    MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (g.centerX i))
        (MeasurableEquiv.addRight (g.centerY j)) ⁻¹' g.cellBox i' j' =
      lagBox g i j i' j' := by
  have he : ∀ u v : ℝ, MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (g.centerX i))
      (MeasurableEquiv.addRight (g.centerY j)) (u, v) =
      (u + g.centerX i, v + g.centerY j) := fun _ _ ↦ rfl
  ext ⟨u, v⟩
  rw [mem_preimage, he]
  simp only [CartesianGrid.cellBox_apply, CartesianGrid.edgeY_apply,
    CartesianGrid.centerY_apply, lagBox, mem_prod, mem_Icc, ← g.edgeX_sub_centerX_eq_lagLeft,
    ← g.edgeX_succ_sub_centerX_eq_lagRight]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma integrableOn_cellBox_iff_lagBox (g : CartesianGrid) (i j i' j' : Fin g.numZones)
    (F : ℝ → ℝ → ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F (p.1 - g.centerX i) (p.2 - g.centerY j))
        (g.cellBox i' j') volume ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (lagBox g i j i' j') volume := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (g.centerX i))
      (MeasurableEquiv.addRight (g.centerY j))
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume (g.centerX i)).prod
      (measurePreserving_add_right volume (g.centerY j))
  have hcomp : ((fun p : ℝ × ℝ ↦ F (p.1 - g.centerX i) (p.2 - g.centerY j)) ∘ e) =
      fun q : ℝ × ℝ ↦ F q.1 q.2 := by
    ext ⟨u, v⟩; change F (u + g.centerX i - g.centerX i) (v + g.centerY j - g.centerY j) = F u v
    ring_nf
  have hiff := (hmp.integrableOn_comp_preimage e.measurableEmbedding
    (f := fun p : ℝ × ℝ ↦ F (p.1 - g.centerX i) (p.2 - g.centerY j))
    (s := g.cellBox i' j')).symm
  rwa [hcomp, preimage_addRight_cellBox] at hiff

private lemma setIntegral_cellBox_eq_lagBox (g : CartesianGrid) (i j i' j' : Fin g.numZones)
    (F : ℝ → ℝ → ℝ) :
    ∫ p in g.cellBox i' j', F (p.1 - g.centerX i) (p.2 - g.centerY j) =
      ∫ q in lagBox g i j i' j', F q.1 q.2 := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.addRight (g.centerX i))
      (MeasurableEquiv.addRight (g.centerY j))
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume (g.centerX i)).prod
      (measurePreserving_add_right volume (g.centerY j))
  have hchange := (hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × ℝ ↦ F (p.1 - g.centerX i) (p.2 - g.centerY j)) (g.cellBox i' j')).symm
  rw [hchange, preimage_addRight_cellBox]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ⟨u, v⟩ _ ↦ ?_
  change F (u + g.centerX i - g.centerX i) (v + g.centerY j - g.centerY j) = F u v
  ring_nf

private lemma zero_notMem_lagBox_of_ne (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) : ((0 : ℝ), (0 : ℝ)) ∉ lagBox g i j i' j' := by
  rintro ⟨hx, hy⟩
  by_cases hi : i' = i
  · refine g.zero_notMem_Icc_lag (fun h0 ↦ ?_) hy
    have hjv : j'.val = j.val := by omega
    exact hne (Prod.ext hi (Fin.ext hjv))
  · refine g.zero_notMem_Icc_lag (fun h0 ↦ ?_) hx
    have hiv : i'.val = i.val := by omega
    exact hi (Fin.ext hiv)

/-- Integrability of `forceXKernel (g.centerX i) (g.centerY j)` on any off-diagonal cell
$(i', j') \neq (i, j)$. -/
theorem integrableOn_forceXKernel_cellBox (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ forceXKernel (g.centerX i) (g.centerY j) p.1 p.2)
      (g.cellBox i' j') volume := by
  have hfeq : (fun p : ℝ × ℝ ↦ forceXKernel (g.centerX i) (g.centerY j) p.1 p.2) =
      fun p : ℝ × ℝ ↦ kernelX0 (p.1 - g.centerX i) (p.2 - g.centerY j) := by
    ext p; rw [forceXKernel_apply, kernelX0_apply]
  rw [hfeq, integrableOn_cellBox_iff_lagBox]
  exact integrableOn_kernelX0_box (zero_notMem_lagBox_of_ne g hne)

/-- Exact cell-box integral of `forceXKernel` on any off-diagonal cell $(i', j') \neq (i, j)$
equals `cartesianKernelX0 g (i - i') (j - j')`. -/
theorem integral_forceXKernel_cellBox (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) :
    ∫ p in g.cellBox i' j', forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 =
      cartesianKernelX0 g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  have hfeq : ∀ p : ℝ × ℝ, forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 =
      kernelX0 (p.1 - g.centerX i) (p.2 - g.centerY j) := fun _ ↦ by
    rw [forceXKernel_apply, kernelX0_apply]
  simp_rw [hfeq]
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelX0_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)
      (g.lagLeft_ne_zero _) (g.lagRight_ne_zero _) (zero_notMem_lagBox_of_ne g hne),
    cartesianKernelX0_apply]

/-- Integrability of `forceYKernel (g.centerX i) (g.centerY j)` on any off-diagonal cell
$(i', j') \neq (i, j)$. -/
theorem integrableOn_forceYKernel_cellBox (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ forceYKernel (g.centerX i) (g.centerY j) p.1 p.2)
      (g.cellBox i' j') volume := by
  have hfeq : (fun p : ℝ × ℝ ↦ forceYKernel (g.centerX i) (g.centerY j) p.1 p.2) =
      fun p : ℝ × ℝ ↦ kernelY0 (p.1 - g.centerX i) (p.2 - g.centerY j) := by
    ext p; rw [forceYKernel_apply, kernelY0_apply]
  rw [hfeq, integrableOn_cellBox_iff_lagBox]
  exact integrableOn_kernelY0_box (zero_notMem_lagBox_of_ne g hne)

/-- Exact cell-box integral of `forceYKernel` on any off-diagonal cell $(i', j') \neq (i, j)$
equals `cartesianKernelY0 g (i - i') (j - j')`. -/
theorem integral_forceYKernel_cellBox (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) :
    ∫ p in g.cellBox i' j', forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 =
      cartesianKernelY0 g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  have hfeq : ∀ p : ℝ × ℝ, forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 =
      kernelY0 (p.1 - g.centerX i) (p.2 - g.centerY j) := fun _ ↦ by
    rw [forceYKernel_apply, kernelY0_apply]
  simp_rw [hfeq]
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelY0_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)
      (g.lagLeft_ne_zero _) (g.lagRight_ne_zero _) (zero_notMem_lagBox_of_ne g hne),
    cartesianKernelY0_apply]

private lemma integrableOn_moment_aux (g : CartesianGrid) (i j i' j' : Fin g.numZones)
    {f K0 K2 : ℝ × ℝ → ℝ} {c : ℝ} (hc0 : (i', j') = (i, j) → c = 0)
    (hsplit : ∀ p : ℝ × ℝ, f p = c * K0 p + K2 p)
    (hK0 : (i', j') ≠ (i, j) → IntegrableOn K0 (g.cellBox i' j') volume)
    (hK2 : IntegrableOn K2 (g.cellBox i' j') volume) :
    IntegrableOn f (g.cellBox i' j') volume := by
  rw [funext hsplit]
  by_cases hne : (i', j') = (i, j)
  · simp only [hc0 hne, zero_mul, zero_add]; exact hK2
  · exact ((hK0 hne).const_mul c).add hK2

private lemma integral_moment_aux (g : CartesianGrid) (i j i' j' : Fin g.numZones)
    {f K0 K2 : ℝ × ℝ → ℝ} {c v0 v2 : ℝ} (hc0 : (i', j') = (i, j) → c = 0)
    (hsplit : ∀ p : ℝ × ℝ, f p = c * K0 p + K2 p)
    (hK0_int : (i', j') ≠ (i, j) → IntegrableOn K0 (g.cellBox i' j') volume)
    (hK0_val : (i', j') ≠ (i, j) → ∫ p in g.cellBox i' j', K0 p = v0)
    (hK2_int : IntegrableOn K2 (g.cellBox i' j') volume)
    (hK2_val : ∫ p in g.cellBox i' j', K2 p = v2) :
    ∫ p in g.cellBox i' j', f p = c * v0 + v2 := by
  rw [funext hsplit]
  by_cases hne : (i', j') = (i, j)
  · simp only [hc0 hne, zero_mul, zero_add, hK2_val]
  · rw [integral_add ((hK0_int hne).const_mul c) hK2_int, integral_const_mul,
      hK0_val hne, hK2_val]

private lemma split_fx_sub_x (g : CartesianGrid) (i j i' : Fin g.numZones) (p : ℝ × ℝ) :
    forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i') =
      (((i.val : ℤ) - i'.val : ℤ) : ℝ) * g.dx *
        forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 +
      kernelXX (p.1 - g.centerX i) (p.2 - g.centerY j) := by
  have hsub : p.1 - g.centerX i' = (p.1 - g.centerX i) + (g.centerX i - g.centerX i') := by ring
  rw [hsub, g.centerX_sub_centerX i i', forceXKernel_apply, kernelXX_apply]; push_cast; ring

private lemma split_fx_sub_y (g : CartesianGrid) (i j j' : Fin g.numZones) (p : ℝ × ℝ) :
    forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j') =
      (((j.val : ℤ) - j'.val : ℤ) : ℝ) * g.dx *
        forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 +
      kernelXY (p.1 - g.centerX i) (p.2 - g.centerY j) := by
  have hsub : p.2 - g.centerY j' = (p.2 - g.centerY j) + (g.centerY j - g.centerY j') := by ring
  rw [hsub, CartesianGrid.centerY_apply, CartesianGrid.centerY_apply,
    g.centerX_sub_centerX j j', forceXKernel_apply, kernelXY_apply]; push_cast; ring

private lemma split_fy_sub_x (g : CartesianGrid) (i j i' : Fin g.numZones) (p : ℝ × ℝ) :
    forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i') =
      (((i.val : ℤ) - i'.val : ℤ) : ℝ) * g.dx *
        forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 +
      kernelXY (p.1 - g.centerX i) (p.2 - g.centerY j) := by
  have hsub : p.1 - g.centerX i' = (p.1 - g.centerX i) + (g.centerX i - g.centerX i') := by ring
  rw [hsub, g.centerX_sub_centerX i i', forceYKernel_apply, kernelXY_apply]; push_cast; ring

private lemma split_fy_sub_y (g : CartesianGrid) (i j j' : Fin g.numZones) (p : ℝ × ℝ) :
    forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j') =
      (((j.val : ℤ) - j'.val : ℤ) : ℝ) * g.dx *
        forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 +
      kernelYY (p.1 - g.centerX i) (p.2 - g.centerY j) := by
  have hsub : p.2 - g.centerY j' = (p.2 - g.centerY j) + (g.centerY j - g.centerY j') := by ring
  rw [hsub, CartesianGrid.centerY_apply, CartesianGrid.centerY_apply,
    g.centerX_sub_centerX j j', forceYKernel_apply, kernelYY_apply]; push_cast; ring

/-- Integrability of `forceXKernel * (p.1 - g.centerX i')` on every cell $D_{i',j'}$, including
the self-cell $(i', j') = (i, j)$. -/
theorem integrableOn_forceXKernel_mul_sub_x_cellBox (g : CartesianGrid)
    (i j i' j' : Fin g.numZones) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i'))
      (g.cellBox i' j') volume :=
  integrableOn_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, _⟩; simp) (split_fx_sub_x g i j i')
    (integrableOn_forceXKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXX).mpr
      (integrableOn_kernelXX_box _ _ _ _))

/-- Exact cell-box integral of `forceXKernel * (p.1 - g.centerX i')` on every cell $D_{i',j'}$
equals `cartesianKernelXX g (i - i') (j - j')`. -/
theorem integral_forceXKernel_mul_sub_x_cellBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) :
    ∫ p in g.cellBox i' j',
        forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i') =
      cartesianKernelXX g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rw [cartesianKernelXX_apply]
  refine integral_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, _⟩; simp) (split_fx_sub_x g i j i')
    (integrableOn_forceXKernel_cellBox g) (integral_forceXKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXX).mpr
      (integrableOn_kernelXX_box _ _ _ _)) ?_
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelXX_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)
      (g.lagLeft_ne_zero _) (g.lagRight_ne_zero _)]

/-- Integrability of `forceXKernel * (p.2 - g.centerY j')` on every cell $D_{i',j'}$, including
the self-cell $(i', j') = (i, j)$. -/
theorem integrableOn_forceXKernel_mul_sub_y_cellBox (g : CartesianGrid)
    (i j i' j' : Fin g.numZones) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j'))
      (g.cellBox i' j') volume :=
  integrableOn_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨_, rfl⟩; simp) (split_fx_sub_y g i j j')
    (integrableOn_forceXKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXY).mpr
      (integrableOn_kernelXY_box _ _ _ _))

/-- Exact cell-box integral of `forceXKernel * (p.2 - g.centerY j')` on every cell $D_{i',j'}$
equals `cartesianKernelXY g (i - i') (j - j')`. -/
theorem integral_forceXKernel_mul_sub_y_cellBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) :
    ∫ p in g.cellBox i' j',
        forceXKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j') =
      cartesianKernelXY g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rw [cartesianKernelXY_apply]
  refine integral_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨_, rfl⟩; simp) (split_fx_sub_y g i j j')
    (integrableOn_forceXKernel_cellBox g) (integral_forceXKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXY).mpr
      (integrableOn_kernelXY_box _ _ _ _)) ?_
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelXY_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)]

/-- Integrability of `forceYKernel * (p.1 - g.centerX i')` on every cell $D_{i',j'}$, including
the self-cell $(i', j') = (i, j)$. -/
theorem integrableOn_forceYKernel_mul_sub_x_cellBox (g : CartesianGrid)
    (i j i' j' : Fin g.numZones) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i'))
      (g.cellBox i' j') volume :=
  integrableOn_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, _⟩; simp) (split_fy_sub_x g i j i')
    (integrableOn_forceYKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXY).mpr
      (integrableOn_kernelXY_box _ _ _ _))

/-- Exact cell-box integral of `forceYKernel * (p.1 - g.centerX i')` on every cell $D_{i',j'}$
equals `cartesianKernelYX g (i - i') (j - j')`. -/
theorem integral_forceYKernel_mul_sub_x_cellBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) :
    ∫ p in g.cellBox i' j',
        forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.1 - g.centerX i') =
      cartesianKernelYX g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rw [cartesianKernelYX_apply]
  refine integral_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, _⟩; simp) (split_fy_sub_x g i j i')
    (integrableOn_forceYKernel_cellBox g) (integral_forceYKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelXY).mpr
      (integrableOn_kernelXY_box _ _ _ _)) ?_
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelXY_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)]

/-- Integrability of `forceYKernel * (p.2 - g.centerY j')` on every cell $D_{i',j'}$, including
the self-cell $(i', j') = (i, j)$. -/
theorem integrableOn_forceYKernel_mul_sub_y_cellBox (g : CartesianGrid)
    (i j i' j' : Fin g.numZones) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j'))
      (g.cellBox i' j') volume :=
  integrableOn_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨_, rfl⟩; simp) (split_fy_sub_y g i j j')
    (integrableOn_forceYKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelYY).mpr
      (integrableOn_kernelYY_box _ _ _ _))

/-- Exact cell-box integral of `forceYKernel * (p.2 - g.centerY j')` on every cell $D_{i',j'}$
equals `cartesianKernelYY g (i - i') (j - j')`. -/
theorem integral_forceYKernel_mul_sub_y_cellBox (g : CartesianGrid) (i j i' j' : Fin g.numZones) :
    ∫ p in g.cellBox i' j',
        forceYKernel (g.centerX i) (g.centerY j) p.1 p.2 * (p.2 - g.centerY j') =
      cartesianKernelYY g ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rw [cartesianKernelYY_apply]
  refine integral_moment_aux g i j i' j'
    (fun h ↦ by rcases Prod.mk.inj h with ⟨_, rfl⟩; simp) (split_fy_sub_y g i j j')
    (integrableOn_forceYKernel_cellBox g) (integral_forceYKernel_cellBox g)
    ((integrableOn_cellBox_iff_lagBox g i j i' j' kernelYY).mpr
      (integrableOn_kernelYY_box _ _ _ _)) ?_
  rw [setIntegral_cellBox_eq_lagBox, lagBox,
    integral_kernelYY_box (g.lagLeft_lt_lagRight _) (g.lagLeft_lt_lagRight _)
      (g.lagLeft_ne_zero _) (g.lagRight_ne_zero _)]

private lemma two_mul_dx_log_one_add_sqrt_two_pos (g : CartesianGrid) :
    0 < 2 * g.dx * Real.log (1 + Real.sqrt 2) := by
  have hlog : 0 < Real.log (1 + Real.sqrt 2) :=
    Real.log_pos (by linarith [Real.sqrt_pos.mpr (zero_lt_two' ℝ)])
  have hdx : 0 < g.dx := g.dx_pos
  positivity

/-- Concrete witness on `CartesianGrid.example1 5` at cell `(0, 0)` disproving the swapped
printed formula `cartesianKernelYXPrinted`. -/
theorem appendixA_cartesianKernelYXPrinted_ne_integral :
    let g := CartesianGrid.example1 5
    let i : Fin g.numZones := ⟨0, g.numZones_pos⟩
    cartesianKernelYXPrinted g 0 0 ≠
      ∫ p in g.cellBox i i, forceYKernel (g.centerX i) (g.centerY i) p.1 p.2 *
        (p.1 - g.centerX i) := by
  intro g i
  rw [integral_forceYKernel_mul_sub_x_cellBox, sub_self, cartesianKernelYX_zero]
  have heq : cartesianKernelYXPrinted g 0 0 = 2 * g.dx * Real.log (1 + Real.sqrt 2) := by
    rw [cartesianKernelYXPrinted_apply, ← cartesianKernelYY_apply, cartesianKernelYY_zero]
  rw [heq]; exact (two_mul_dx_log_one_add_sqrt_two_pos g).ne'

/-- Concrete witness on `CartesianGrid.example1 5` at cell `(0, 0)` disproving the swapped
printed formula `cartesianKernelYYPrinted`. -/
theorem appendixA_cartesianKernelYYPrinted_ne_integral :
    let g := CartesianGrid.example1 5
    let i : Fin g.numZones := ⟨0, g.numZones_pos⟩
    cartesianKernelYYPrinted g 0 0 ≠
      ∫ p in g.cellBox i i, forceYKernel (g.centerX i) (g.centerY i) p.1 p.2 *
        (p.2 - g.centerY i) := by
  intro g i
  rw [integral_forceYKernel_mul_sub_y_cellBox, sub_self, cartesianKernelYY_zero]
  have heq : cartesianKernelYYPrinted g 0 0 = 0 := by
    rw [cartesianKernelYYPrinted_apply, ← cartesianKernelYX_apply, cartesianKernelYX_zero]
  rw [heq]; exact (two_mul_dx_log_one_add_sqrt_two_pos g).ne

/-! ### 4. Discrete Force Convolutions and 2D Unitary-DFT Recovery -/

/-- Zeroth-moment discrete $x$-force component $F^{x,0}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceX0 (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones σGrid (cartesianKernelX0 g) i j
theorem cartesianForceX0_def (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceX0 g σGrid = linearConv2D g.numZones σGrid (cartesianKernelX0 g) := by rfl
@[simp, grind =] theorem cartesianForceX0_apply (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceX0 g σGrid i j =
      linearConv2D g.numZones σGrid (cartesianKernelX0 g) i j := by rfl

/-- $x$-slope discrete $x$-force component $F^{x,x}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceXX (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones δxGrid (cartesianKernelXX g) i j
theorem cartesianForceXX_def (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceXX g δxGrid = linearConv2D g.numZones δxGrid (cartesianKernelXX g) := by rfl
@[simp, grind =] theorem cartesianForceXX_apply (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceXX g δxGrid i j =
      linearConv2D g.numZones δxGrid (cartesianKernelXX g) i j := by rfl

/-- $y$-slope discrete $x$-force component $F^{x,y}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceXY (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones δyGrid (cartesianKernelXY g) i j
theorem cartesianForceXY_def (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceXY g δyGrid = linearConv2D g.numZones δyGrid (cartesianKernelXY g) := by rfl
@[simp, grind =] theorem cartesianForceXY_apply (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceXY g δyGrid i j =
      linearConv2D g.numZones δyGrid (cartesianKernelXY g) i j := by rfl

/-- Total discrete Cartesian $x$-force $F^x_{i,j} = F^{x,0}_{i,j} + F^{x,x}_{i,j} + F^{x,y}_{i,j}$
for prescribed cell-center density and gradient arrays. -/
noncomputable def cartesianForceX (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  cartesianForceX0 g σGrid i j + cartesianForceXX g δxGrid i j + cartesianForceXY g δyGrid i j
theorem cartesianForceX_def (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceX g σGrid δxGrid δyGrid = fun i j ↦
      cartesianForceX0 g σGrid i j + cartesianForceXX g δxGrid i j +
        cartesianForceXY g δyGrid i j := by rfl
@[simp, grind =] theorem cartesianForceX_apply (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceX g σGrid δxGrid δyGrid i j =
      cartesianForceX0 g σGrid i j + cartesianForceXX g δxGrid i j +
        cartesianForceXY g δyGrid i j := by rfl

/-- Zeroth-moment discrete $y$-force component $F^{y,0}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceY0 (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones σGrid (cartesianKernelY0 g) i j
theorem cartesianForceY0_def (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceY0 g σGrid = linearConv2D g.numZones σGrid (cartesianKernelY0 g) := by rfl
@[simp, grind =] theorem cartesianForceY0_apply (g : CartesianGrid)
    (σGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceY0 g σGrid i j =
      linearConv2D g.numZones σGrid (cartesianKernelY0 g) i j := by rfl

/-- $x$-slope discrete $y$-force component $F^{y,x}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceYX (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones δxGrid (cartesianKernelYX g) i j
theorem cartesianForceYX_def (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceYX g δxGrid = linearConv2D g.numZones δxGrid (cartesianKernelYX g) := by rfl
@[simp, grind =] theorem cartesianForceYX_apply (g : CartesianGrid)
    (δxGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceYX g δxGrid i j =
      linearConv2D g.numZones δxGrid (cartesianKernelYX g) i j := by rfl

/-- $y$-slope discrete $y$-force component $F^{y,y}_{i,j}$ as a 2D linear convolution. -/
noncomputable def cartesianForceYY (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  linearConv2D g.numZones δyGrid (cartesianKernelYY g) i j
theorem cartesianForceYY_def (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceYY g δyGrid = linearConv2D g.numZones δyGrid (cartesianKernelYY g) := by rfl
@[simp, grind =] theorem cartesianForceYY_apply (g : CartesianGrid)
    (δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceYY g δyGrid i j =
      linearConv2D g.numZones δyGrid (cartesianKernelYY g) i j := by rfl

/-- Total discrete Cartesian $y$-force $F^y_{i,j} = F^{y,0}_{i,j} + F^{y,x}_{i,j} + F^{y,y}_{i,j}$
for prescribed cell-center density and gradient arrays. -/
noncomputable def cartesianForceY (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  cartesianForceY0 g σGrid i j + cartesianForceYX g δxGrid i j + cartesianForceYY g δyGrid i j
theorem cartesianForceY_def (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    cartesianForceY g σGrid δxGrid δyGrid = fun i j ↦
      cartesianForceY0 g σGrid i j + cartesianForceYX g δxGrid i j +
        cartesianForceYY g δyGrid i j := by rfl
@[simp, grind =] theorem cartesianForceY_apply (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    cartesianForceY g σGrid δxGrid δyGrid i j =
      cartesianForceY0 g σGrid i j + cartesianForceYX g δxGrid i j +
        cartesianForceYY g δyGrid i j := by rfl

/-- Proposed Cartesian numerical $x$-force for a continuous surface density $\sigma$, sampling
$\sigma$, $\partial_x \sigma$, and $\partial_y \sigma$ at cell centers $(x_{i'}, y_{j'})$. -/
noncomputable def cartesianMethodForceX (g : CartesianGrid) (σ : ℝ × ℝ → ℝ)
    (i j : Fin g.numZones) : ℝ :=
  cartesianForceX g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
theorem cartesianMethodForceX_def (g : CartesianGrid) (σ : ℝ × ℝ → ℝ) :
    cartesianMethodForceX g σ =
      cartesianForceX g
        (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
        (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
        (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) := by rfl
@[simp, grind =] theorem cartesianMethodForceX_apply (g : CartesianGrid) (σ : ℝ × ℝ → ℝ)
    (i j : Fin g.numZones) :
    cartesianMethodForceX g σ i j =
      cartesianForceX g
        (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
        (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
        (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j := by rfl

/-- Proposed Cartesian numerical $y$-force for a continuous surface density $\sigma$, sampling
$\sigma$, $\partial_x \sigma$, and $\partial_y \sigma$ at cell centers $(x_{i'}, y_{j'})$. -/
noncomputable def cartesianMethodForceY (g : CartesianGrid) (σ : ℝ × ℝ → ℝ)
    (i j : Fin g.numZones) : ℝ :=
  cartesianForceY g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
theorem cartesianMethodForceY_def (g : CartesianGrid) (σ : ℝ × ℝ → ℝ) :
    cartesianMethodForceY g σ =
      cartesianForceY g
        (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
        (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
        (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) := by rfl
@[simp, grind =] theorem cartesianMethodForceY_apply (g : CartesianGrid) (σ : ℝ × ℝ → ℝ)
    (i j : Fin g.numZones) :
    cartesianMethodForceY g σ i j =
      cartesianForceY g
        (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
        (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
        (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j := by rfl

private lemma unitaryDFT2D_recover_sum3 {N : ℕ}
    (u₀ u₁ u₂ : Fin N → Fin N → ℝ) (K₀ K₁ K₂ : ℤ → ℤ → ℝ) (i j : Fin N) :
    ((Matrix.unitaryDFT2D (2 * N) (2 * N))ᴴ *ᵥ
      fun k ↦ (2 * (N : ℂ)) *
        ((Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ zeroPad2D N u₀) k *
          (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ periodicKernel2D N K₀) k +
         (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ zeroPad2D N u₁) k *
          (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ periodicKernel2D N K₁) k +
         (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ zeroPad2D N u₂) k *
          (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ periodicKernel2D N K₂) k))
      (Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) i,
       Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) j) =
      ((linearConv2D N u₀ K₀ i j + linearConv2D N u₁ K₁ i j +
        linearConv2D N u₂ K₂ i j : ℝ) : ℂ) := by
  let U := Matrix.unitaryDFT2D (2 * N) (2 * N)
  let c : ℂ := 2 * (N : ℂ)
  let f₀ := fun k ↦ c * ((U *ᵥ zeroPad2D N u₀) k * (U *ᵥ periodicKernel2D N K₀) k)
  let f₁ := fun k ↦ c * ((U *ᵥ zeroPad2D N u₁) k * (U *ᵥ periodicKernel2D N K₁) k)
  let f₂ := fun k ↦ c * ((U *ᵥ zeroPad2D N u₂) k * (U *ᵥ periodicKernel2D N K₂) k)
  have hsum : (fun k ↦ c *
      ((U *ᵥ zeroPad2D N u₀) k * (U *ᵥ periodicKernel2D N K₀) k +
       (U *ᵥ zeroPad2D N u₁) k * (U *ᵥ periodicKernel2D N K₁) k +
       (U *ᵥ zeroPad2D N u₂) k * (U *ᵥ periodicKernel2D N K₂) k)) = f₀ + f₁ + f₂ := by
    ext k; dsimp only [Pi.add_apply, f₀, f₁, f₂]; ring
  change (Uᴴ *ᵥ _) _ = _
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply,
    unitaryDFT2D_recover_linearConv2D, unitaryDFT2D_recover_linearConv2D,
    unitaryDFT2D_recover_linearConv2D]
  push_cast; rfl

/-- Exact 2D unitary-DFT recovery of `cartesianForceX` on the zero-padded `2N × 2N` complex grid. -/
theorem unitaryDFT2D_recover_cartesianForceX (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    ((Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones))ᴴ *ᵥ
      fun k ↦ (2 * (g.numZones : ℂ)) *
        ((Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones σGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelX0 g)) k +
         (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones δxGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelXX g)) k +
         (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones δyGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelXY g)) k))
      (Fin.castLE (Nat.le_mul_of_pos_left g.numZones Nat.zero_lt_two) i,
       Fin.castLE (Nat.le_mul_of_pos_left g.numZones Nat.zero_lt_two) j) =
      (cartesianForceX g σGrid δxGrid δyGrid i j : ℂ) := by
  rw [cartesianForceX_apply, cartesianForceX0_apply, cartesianForceXX_apply, cartesianForceXY_apply]
  exact unitaryDFT2D_recover_sum3 σGrid δxGrid δyGrid _ _ _ i j

/-- Exact 2D unitary-DFT recovery of `cartesianForceY` on the zero-padded `2N × 2N` complex grid. -/
theorem unitaryDFT2D_recover_cartesianForceY (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    ((Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones))ᴴ *ᵥ
      fun k ↦ (2 * (g.numZones : ℂ)) *
        ((Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones σGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelY0 g)) k +
         (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones δxGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelYX g)) k +
         (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            zeroPad2D g.numZones δyGrid) k *
          (Matrix.unitaryDFT2D (2 * g.numZones) (2 * g.numZones) *ᵥ
            periodicKernel2D g.numZones (cartesianKernelYY g)) k))
      (Fin.castLE (Nat.le_mul_of_pos_left g.numZones Nat.zero_lt_two) i,
       Fin.castLE (Nat.le_mul_of_pos_left g.numZones Nat.zero_lt_two) j) =
      (cartesianForceY g σGrid δxGrid δyGrid i j : ℂ) := by
  rw [cartesianForceY_apply, cartesianForceY0_apply, cartesianForceYX_apply, cartesianForceYY_apply]
  exact unitaryDFT2D_recover_sum3 σGrid δxGrid δyGrid _ _ _ i j

/-! ### 5. Piecewise-Linear Surface Density and Exact Cauchy Principal-Value Recovery -/

/-- Cellwise-linear surface density reconstructed on `ℝ × ℝ` by summing `linearDensityApprox`
indicators over the pairwise-disjoint half-open cells `g.cellBoxHalfOpen i' j'`. -/
noncomputable def piecewiseLinearDensity (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
    (g.cellBoxHalfOpen i' j').indicator
      (fun q : ℝ × ℝ ↦
        linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
          (g.centerX i') (g.centerY j') q.1 q.2) p
theorem piecewiseLinearDensity_def (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) :
    piecewiseLinearDensity g σGrid δxGrid δyGrid = fun p ↦
      ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
        (g.cellBoxHalfOpen i' j').indicator
          (fun q : ℝ × ℝ ↦
            linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
              (g.centerX i') (g.centerY j') q.1 q.2) p := by rfl
@[simp, grind =] theorem piecewiseLinearDensity_apply (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (p : ℝ × ℝ) :
    piecewiseLinearDensity g σGrid δxGrid δyGrid p =
      ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
        (g.cellBoxHalfOpen i' j').indicator
          (fun q : ℝ × ℝ ↦
            linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
              (g.centerX i') (g.centerY j') q.1 q.2) p := by rfl

private lemma cellBoxHalfOpen_subset_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBoxHalfOpen i j ⊆ g.cellBox i j := by
  rw [CartesianGrid.cellBoxHalfOpen_apply, CartesianGrid.cellBox_apply]
  exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

private lemma piecewiseLinearDensity_eq_of_mem_halfOpen (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) {i' j' : Fin g.numZones}
    {p : ℝ × ℝ} (hp : p ∈ g.cellBoxHalfOpen i' j') :
    piecewiseLinearDensity g σGrid δxGrid δyGrid p =
      linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
        (g.centerX i') (g.centerY j') p.1 p.2 := by
  rw [piecewiseLinearDensity_apply, ← Fintype.sum_prod_type', Finset.sum_eq_single (i', j')]
  · exact indicator_of_mem hp _
  · intro ⟨i₂, j₂⟩ _ hne
    have hdisj := @CartesianGrid.pairwiseDisjoint_cellBoxHalfOpen g (i', j') (i₂, j₂) hne.symm
    exact indicator_of_notMem (Set.disjoint_left.mp hdisj hp) _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `piecewiseLinearDensity` vanishes identically outside the computational domain `g.domain`. -/
theorem piecewiseLinearDensity_eq_zero_of_notMem_domain (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) {p : ℝ × ℝ}
    (hp : p ∉ g.domain) :
    piecewiseLinearDensity g σGrid δxGrid δyGrid p = 0 := by
  rw [piecewiseLinearDensity_apply]
  refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  refine indicator_of_notMem (fun hmem ↦ hp ?_) _
  exact g.cellBox_subset_domain i' j' (cellBoxHalfOpen_subset_cellBox g i' j' hmem)

private lemma ae_notMem_cellBox_diff_halfOpen (g : CartesianGrid) (i' j' : Fin g.numZones) :
    ∀ᵐ p ∂volume, p ∉ g.cellBox i' j' \ g.cellBoxHalfOpen i' j' := by
  rw [ae_iff, show {p : ℝ × ℝ | ¬ p ∉ g.cellBox i' j' \ g.cellBoxHalfOpen i' j'} =
    g.cellBox i' j' \ g.cellBoxHalfOpen i' j' by ext p; exact not_not]
  exact g.measure_cellBox_diff_cellBoxHalfOpen_eq_zero i' j'

/-- On every closed cell `g.cellBox i' j'`, `piecewiseLinearDensity` agrees almost everywhere
with the cell's affine expansion `linearDensityApprox`. -/
theorem piecewiseLinearDensity_ae_eq_on_cellBox (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i' j' : Fin g.numZones) :
    ∀ᵐ p ∂(volume.restrict (g.cellBox i' j')),
      piecewiseLinearDensity g σGrid δxGrid δyGrid p =
        linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
          (g.centerX i') (g.centerY j') p.1 p.2 := by
  filter_upwards [ae_restrict_of_ae (ae_notMem_cellBox_diff_halfOpen g i' j'),
    ae_restrict_mem (g.measurableSet_cellBox i' j')] with p hnot hp
  have hmem : p ∈ g.cellBoxHalfOpen i' j' := by by_contra h; exact hnot ⟨hp, h⟩
  exact piecewiseLinearDensity_eq_of_mem_halfOpen g σGrid δxGrid δyGrid hmem

private lemma measurableSet_excised (x y ε : ℝ) :
    MeasurableSet {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} :=
  measurableSet_le measurable_const
    (((measurable_fst.sub_const x).pow_const 2).add ((measurable_snd.sub_const y).pow_const 2))

/-- Dominated-convergence theorem for excised-disk integrals: if `h` is Lebesgue integrable on a
measurable set `s ⊆ ℝ × ℝ`, then the integral of `h` over `{r ≥ ε} ∩ s` converges to
`∫ p in s, h p` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_excised_of_integrableOn {s : Set (ℝ × ℝ)}
    (_hs : MeasurableSet s) (x y : ℝ) {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h s volume) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩ s, h p)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ p in s, h p)) := by
  let E : ℝ → Set (ℝ × ℝ) := fun ε ↦ {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2}
  have hind : ∀ ε : ℝ,
      ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩ s, h p =
        ∫ p, (E ε).indicator h p ∂(volume.restrict s) := by
    intro ε
    rw [integral_indicator (measurableSet_excised x y ε),
      Measure.restrict_restrict (measurableSet_excised x y ε)]
  simp_rw [hind]
  have hsingle : volume ({(x, y)} : Set (ℝ × ℝ)) = 0 := by
    rw [show ({(x, y)} : Set (ℝ × ℝ)) = ({x} : Set ℝ) ×ˢ ({y} : Set ℝ) by ext ⟨u, v⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict s), p ≠ (x, y) := by
    refine ae_restrict_of_ae ?_
    rwa [ae_iff, show {p : ℝ × ℝ | ¬ p ≠ (x, y)} = {(x, y)} by ext p; simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖h p‖)
    (Filter.Eventually.of_forall fun ε ↦
      hh.aestronglyMeasurable.indicator (measurableSet_excised x y ε))
    (Filter.Eventually.of_forall fun _ ↦
      Filter.Eventually.of_forall fun p ↦ norm_indicator_le_norm_self h p) hh.norm ?_
  filter_upwards [hae_ne] with p hp
  have hpos : 0 < (p.1 - x) ^ 2 + (p.2 - y) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : (p.1 - x) ^ 2 + (p.2 - y) ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hp (Prod.ext (by nlinarith [sq_nonneg (p.1 - x), sq_nonneg (p.2 - y)])
      (by nlinarith [sq_nonneg (p.1 - x), sq_nonneg (p.2 - y)]))
  set r : ℝ := Real.sqrt ((p.1 - x) ^ 2 + (p.2 - y) ^ 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hpos)] with ε ⟨hε0, hεr⟩
  have hmem : p ∈ E ε := by
    change ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2
    nlinarith [Real.sq_sqrt hpos.le]
  exact (indicator_of_mem hmem h).symm

private lemma exists_other_cellBox_of_mem_domain_diff (g : CartesianGrid) (i j : Fin g.numZones)
    {p : ℝ × ℝ} (hp : p ∈ g.domain \ g.cellBox i j) :
    ∃ i' j' : Fin g.numZones, (i', j') ≠ (i, j) ∧ p ∈ g.cellBox i' j' := by
  rcases hp with ⟨hpD, hnot⟩
  rw [← g.iUnion_cellBox_eq_domain] at hpD
  obtain ⟨i', hi'⟩ := mem_iUnion.mp hpD
  obtain ⟨j', hj'⟩ := mem_iUnion.mp hi'
  refine ⟨i', j', fun heq ↦ ?_, hj'⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hnot hj'

private lemma cellBox_eq_centered_square (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBox i j =
      Icc (g.centerX i - g.dx / 2) (g.centerX i + g.dx / 2) ×ˢ
        Icc (g.centerY j - g.dx / 2) (g.centerY j + g.dx / 2) := by
  rw [CartesianGrid.cellBox_apply, CartesianGrid.edgeY_apply, CartesianGrid.edgeY_apply,
    CartesianGrid.centerY_apply]
  congr 1 <;> congr 1
  · linarith [g.centerX_sub_edgeX i]
  · linarith [g.edgeX_succ_sub_centerX i]
  · linarith [g.centerX_sub_edgeX j]
  · linarith [g.edgeX_succ_sub_centerX j]

/-- For any function vanishing outside `g.domain`, its integral over the excised plane `{r ≥ ε}`
equals its integral over `{r ≥ ε} ∩ g.domain`. -/
theorem setIntegral_excised_eq_inter_domain (g : CartesianGrid) {x y ε : ℝ}
    {F : ℝ × ℝ → ℝ} (hzero : ∀ p ∉ g.domain, F p = 0)
    (hint : IntegrableOn F
      ({p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩ g.domain) volume) :
    ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2}, F p =
      ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩ g.domain, F p := by
  have hdom : MeasurableSet g.domain := by
    rw [CartesianGrid.domain_apply]; exact measurableSet_Icc.prod measurableSet_Icc
  let B := {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} \ g.domain
  have hB_meas : MeasurableSet B := (measurableSet_excised x y ε).diff hdom
  have hB_zero : ∀ p ∈ B, F p = 0 := fun p hp ↦ hzero p hp.2
  have hB_int : IntegrableOn F B volume :=
    integrableOn_zero.congr_fun (fun p hp ↦ (hB_zero p hp).symm) hB_meas
  have hunion : {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} =
      ({p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩ g.domain) ∪ B :=
    (inter_union_sdiff _ g.domain).symm
  conv_lhs => rw [hunion]
  rw [setIntegral_union disjoint_inf_sdiff hB_meas hint hB_int,
    setIntegral_eq_zero_of_forall_eq_zero hB_zero, add_zero]

private lemma excised_inter_domain_eq_union (g : CartesianGrid) (i j : Fin g.numZones)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ g.dx / 2) :
    {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩ g.domain =
      (g.domain \ g.cellBox i j) ∪
        ({p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩
          g.cellBox i j) := by
  ext p; constructor
  · rintro ⟨hpE, hpD⟩
    by_cases hcell : p ∈ g.cellBox i j
    · exact Or.inr ⟨hpE, hcell⟩
    · exact Or.inl ⟨hpD, hcell⟩
  · rintro (hp | ⟨hpE, hcell⟩)
    · obtain ⟨i', j', hne, hj'⟩ := exists_other_cellBox_of_mem_domain_diff g i j hp
      exact ⟨(sq_le_sq' (by linarith) hε).trans (g.dist_ge_half_dx_of_mem_cellBox_ne hne hj'),
        hp.1⟩
    · exact ⟨hpE, g.cellBox_subset_domain i j hcell⟩

private lemma integrableOn_biUnion_of_finset {α : Type*} (s : Finset α)
    {t : α → Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hf : ∀ a ∈ s, IntegrableOn f (t a) volume) :
    IntegrableOn f (⋃ a ∈ s, t a) volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma abs_kernelX0_le_inv_sq (u v : ℝ) : |kernelX0 u v| ≤ (u ^ 2 + v ^ 2)⁻¹ := by
  rw [kernelX0_apply]
  by_cases h0 : u ^ 2 + v ^ 2 = 0
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    rw [h0, hu]; simp
  · have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hrpow : (u ^ 2 + v ^ 2) ^ ((3 : ℝ) / 2) = (u ^ 2 + v ^ 2) * Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (Real.sqrt_pos.mpr hpos)]
    have hle : |u| ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v))
    calc |u| / ((u ^ 2 + v ^ 2) * Real.sqrt (u ^ 2 + v ^ 2))
        ≤ Real.sqrt (u ^ 2 + v ^ 2) / ((u ^ 2 + v ^ 2) * Real.sqrt (u ^ 2 + v ^ 2)) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = (u ^ 2 + v ^ 2)⁻¹ := by
          have hsne : Real.sqrt (u ^ 2 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp

private lemma abs_kernelY0_le_inv_sq (u v : ℝ) : |kernelY0 u v| ≤ (u ^ 2 + v ^ 2)⁻¹ := by
  simpa only [kernelY0_apply, kernelX0_apply, add_comm (u ^ 2)] using abs_kernelX0_le_inv_sq v u

/-- Pointwise inverse-square upper bound on `|forceXKernel x y x' y'|`. -/
theorem abs_forceXKernel_le_inv_sq (x y x' y' : ℝ) :
    |forceXKernel x y x' y'| ≤ ((x' - x) ^ 2 + (y' - y) ^ 2)⁻¹ := by
  rw [forceXKernel_apply, ← kernelX0_apply]; exact abs_kernelX0_le_inv_sq _ _

/-- Pointwise inverse-square upper bound on `|forceYKernel x y x' y'|`. -/
theorem abs_forceYKernel_le_inv_sq (x y x' y' : ℝ) :
    |forceYKernel x y x' y'| ≤ ((x' - x) ^ 2 + (y' - y) ^ 2)⁻¹ := by
  rw [forceYKernel_apply, ← kernelY0_apply]; exact abs_kernelY0_le_inv_sq _ _

private lemma tendsto_pv_piecewiseLinear_aux (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones)
    (K : ℝ × ℝ → ℝ) (K0 Kx Ky : ℤ → ℤ → ℝ)
    (hK_meas : Measurable K)
    (hK_bound : ∀ p : ℝ × ℝ, |K p| ≤ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹)
    (hK0_zero : K0 0 0 = 0)
    (hodd : ∀ ε : ℝ, ∫ p in
      {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩ g.cellBox i j,
      K p = 0)
    (h0_int : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      IntegrableOn K (g.cellBox i' j') volume)
    (h0_val : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      ∫ p in g.cellBox i' j', K p = K0 ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val))
    (hx_int : ∀ i' j' : Fin g.numZones,
      IntegrableOn (fun p ↦ K p * (p.1 - g.centerX i')) (g.cellBox i' j') volume)
    (hx_val : ∀ i' j' : Fin g.numZones,
      ∫ p in g.cellBox i' j', K p * (p.1 - g.centerX i') =
        Kx ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val))
    (hy_int : ∀ i' j' : Fin g.numZones,
      IntegrableOn (fun p ↦ K p * (p.2 - g.centerY j')) (g.cellBox i' j') volume)
    (hy_val : ∀ i' j' : Fin g.numZones,
      ∫ p in g.cellBox i' j', K p * (p.2 - g.centerY j') =
        Ky ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2},
        K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p)
      (nhdsWithin 0 (Ioi 0))
      (nhds (linearConv2D g.numZones σGrid K0 i j + linearConv2D g.numZones δxGrid Kx i j +
        linearConv2D g.numZones δyGrid Ky i j)) := by
  have hcell_ae : ∀ i' j' : Fin g.numZones,
      (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p) =ᵐ[
        volume.restrict (g.cellBox i' j')]
        fun p ↦ (σGrid i' j' * K p + δxGrid i' j' * (K p * (p.1 - g.centerX i'))) +
          δyGrid i' j' * (K p * (p.2 - g.centerY j')) := by
    intro i' j'
    filter_upwards [piecewiseLinearDensity_ae_eq_on_cellBox g σGrid δxGrid δyGrid i' j'] with p hp
    rw [hp, linearDensityApprox_apply]; ring
  have hcell_int : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      IntegrableOn (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p)
        (g.cellBox i' j') volume := by
    intro i' j' hne
    have hsum_int : Integrable
        (fun p ↦ (σGrid i' j' * K p + δxGrid i' j' * (K p * (p.1 - g.centerX i'))) +
          δyGrid i' j' * (K p * (p.2 - g.centerY j')))
        (volume.restrict (g.cellBox i' j')) :=
      (((h0_int hne).const_mul _).add ((hx_int i' j').const_mul _)).add
        ((hy_int i' j').const_mul _)
    exact hsum_int.congr (hcell_ae i' j').symm
  have hcell_val : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      ∫ p in g.cellBox i' j', K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p =
        σGrid i' j' * K0 ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
        δxGrid i' j' * Kx ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
        δyGrid i' j' * Ky ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
    intro i' j' hne
    have hi0 := (h0_int hne).const_mul (σGrid i' j')
    have hix := (hx_int i' j').const_mul (δxGrid i' j')
    have hi0x : Integrable
        (fun p ↦ σGrid i' j' * K p + δxGrid i' j' * (K p * (p.1 - g.centerX i')))
        (volume.restrict (g.cellBox i' j')) := hi0.add hix
    have hiy := (hy_int i' j').const_mul (δyGrid i' j')
    rw [integral_congr_ae (hcell_ae i' j'), integral_add hi0x hiy, integral_add hi0 hix,
      integral_const_mul, integral_const_mul, integral_const_mul, h0_val hne, hx_val, hy_val]
  have hoff_int : IntegrableOn (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p)
      (g.domain \ g.cellBox i j) volume := by
    let S : Finset (Fin g.numZones × Fin g.numZones) := Finset.univ.erase (i, j)
    have hsub : g.domain \ g.cellBox i j ⊆ ⋃ q ∈ S, g.cellBox q.1 q.2 := fun p hp ↦ by
      obtain ⟨i', j', hne, hj'⟩ := exists_other_cellBox_of_mem_domain_diff g i j hp
      exact mem_iUnion₂.mpr ⟨(i', j'), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hj'⟩
    exact (integrableOn_biUnion_of_finset S fun q hq ↦
      hcell_int (Finset.mem_erase.mp hq).1).mono_set hsub
  have hev : ∀ ε ∈ Ioo 0 (g.dx / 2),
      ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2},
          K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p =
        (∫ p in g.domain \ g.cellBox i j,
            K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p) +
          δxGrid i j * (∫ p in
            {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩
              g.cellBox i j, K p * (p.1 - g.centerX i)) +
          δyGrid i j * (∫ p in
            {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩
              g.cellBox i j, K p * (p.2 - g.centerY j)) := by
    rintro ε ⟨hε0, hε⟩
    let S := {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩
      g.cellBox i j
    have hS_meas : MeasurableSet S :=
      (measurableSet_excised _ _ ε).inter (g.measurableSet_cellBox i j)
    have hK_self : IntegrableOn K S volume := by
      have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_right)
        (by
          rw [CartesianGrid.cellBox_apply]
          exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top)
      refine (integrableOn_const (C := (ε ^ 2)⁻¹) hS_fin.ne).mono' hK_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas] with p ⟨hpE, _⟩
      rw [Real.norm_eq_abs]; exact (hK_bound p).trans (inv_anti₀ (sq_pos_of_pos hε0) hpE)
    have hhx_self : IntegrableOn (fun p ↦ K p * (p.1 - g.centerX i)) S volume :=
      (hx_int i j).mono_set inter_subset_right
    have hhy_self : IntegrableOn (fun p ↦ K p * (p.2 - g.centerY j)) S volume :=
      (hy_int i j).mono_set inter_subset_right
    have hae_self :
        (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p) =ᵐ[volume.restrict S]
          fun p ↦ (σGrid i j * K p + δxGrid i j * (K p * (p.1 - g.centerX i))) +
            δyGrid i j * (K p * (p.2 - g.centerY j)) := by
      filter_upwards [ae_restrict_of_ae (ae_notMem_cellBox_diff_halfOpen g i j),
        ae_restrict_mem hS_meas] with p hnot ⟨_, hpC⟩
      have hmem : p ∈ g.cellBoxHalfOpen i j := by by_contra h; exact hnot ⟨hpC, h⟩
      rw [piecewiseLinearDensity_eq_of_mem_halfOpen g σGrid δxGrid δyGrid hmem,
        linearDensityApprox_apply]; ring
    have hK0x_self : Integrable
        (fun p ↦ σGrid i j * K p + δxGrid i j * (K p * (p.1 - g.centerX i)))
        (volume.restrict S) := (hK_self.const_mul _).add (hhx_self.const_mul _)
    have hself_sum : Integrable
        (fun p ↦ (σGrid i j * K p + δxGrid i j * (K p * (p.1 - g.centerX i))) +
          δyGrid i j * (K p * (p.2 - g.centerY j))) (volume.restrict S) :=
      hK0x_self.add (hhy_self.const_mul _)
    have hself_int : IntegrableOn (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p)
        S volume := hself_sum.congr hae_self.symm
    have hdisj : Disjoint (g.domain \ g.cellBox i j) S :=
      disjoint_sdiff_left.mono_right inter_subset_right
    have hunion := excised_inter_domain_eq_union g i j hε0.le hε.le
    have hdom_int : IntegrableOn (fun p ↦ K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p)
        ({p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2} ∩ g.domain)
        volume := by rw [hunion]; exact hoff_int.union hself_int
    rw [setIntegral_excised_eq_inter_domain g
        (fun p hp ↦ by rw [piecewiseLinearDensity_eq_zero_of_notMem_domain g _ _ _ hp, mul_zero])
        hdom_int,
      hunion, setIntegral_union hdisj hS_meas hoff_int hself_int, integral_congr_ae hae_self,
      integral_add hK0x_self (hhy_self.const_mul _),
      integral_add (hK_self.const_mul _) (hhx_self.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hodd ε, mul_zero, zero_add]
    ring
  have hlim_x := tendsto_setIntegral_excised_of_integrableOn (g.measurableSet_cellBox i j)
    (g.centerX i) (g.centerY j) (hx_int i j)
  have hlim_y := tendsto_setIntegral_excised_of_integrableOn (g.measurableSet_cellBox i j)
    (g.centerX i) (g.centerY j) (hy_int i j)
  have htarget : (∫ p in g.domain \ g.cellBox i j,
        K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p) +
      δxGrid i j * (∫ p in g.cellBox i j, K p * (p.1 - g.centerX i)) +
      δyGrid i j * (∫ p in g.cellBox i j, K p * (p.2 - g.centerY j)) =
      linearConv2D g.numZones σGrid K0 i j + linearConv2D g.numZones δxGrid Kx i j +
        linearConv2D g.numZones δyGrid Ky i j := by
    rw [g.integral_domain_diff_self_eq_sum i j hoff_int, hx_val i j, hy_val i j,
      sub_self, sub_self, linearConv2D_apply, linearConv2D_apply, linearConv2D_apply]
    have hoff_sum : (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          if (i', j') = (i, j) then 0 else
            ∫ p in g.cellBox i' j', K p * piecewiseLinearDensity g σGrid δxGrid δyGrid p) =
        ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          if (i', j') = (i, j) then 0 else
            (σGrid i' j' * K0 ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
             δxGrid i' j' * Kx ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
             δyGrid i' j' * Ky ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val)) :=
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by
        split_ifs with h
        · rfl
        · exact hcell_val h
    rw [hoff_sum]
    let term := fun i' j' : Fin g.numZones ↦
      σGrid i' j' * K0 ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
      δxGrid i' j' * Kx ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) +
      δyGrid i' j' * Ky ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val)
    have hcomb : (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
        if (i', j') = (i, j) then 0 else term i' j') + term i j =
        ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones, term i' j' := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' term]
      have h1 := Finset.add_sum_erase Finset.univ (fun q : Fin g.numZones × Fin g.numZones ↦
        term q.1 q.2) (Finset.mem_univ (i, j))
      have h2 := Finset.add_sum_erase Finset.univ (fun q : Fin g.numZones × Fin g.numZones ↦
        if q = (i, j) then 0 else term q.1 q.2) (Finset.mem_univ (i, j))
      simp only [↓reduceIte, zero_add] at h2
      rw [← h1, ← h2, add_comm]
      congr 1; refine Finset.sum_congr rfl fun q hq ↦ by simp [(Finset.mem_erase.mp hq).1]
    dsimp only [term] at hcomb
    simp only [sub_self, hK0_zero, mul_zero, zero_add, Finset.sum_add_distrib] at hcomb
    linarith
  rw [← htarget]
  refine ((tendsto_const_nhds.add (hlim_x.const_mul _)).add (hlim_y.const_mul _)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos g.dx_pos)] with ε hε
  exact (hev ε hε).symm

/-- **Exact Cauchy Principal-Value Theorem ($x$-component)**: for any grid arrays `σGrid`,
`δxGrid`, `δyGrid`, the Cauchy principal-value $x$-force of `piecewiseLinearDensity` at every
cell center `(g.centerX i, g.centerY j)` converges to `cartesianForceX g σGrid δxGrid δyGrid i j`.
-/
theorem hasThinDiskForceXPV_piecewiseLinearDensity (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    HasThinDiskForceXPV (piecewiseLinearDensity g σGrid δxGrid δyGrid)
      (g.centerX i) (g.centerY j) (cartesianForceX g σGrid δxGrid δyGrid i j) := by
  rw [hasThinDiskForceXPV_iff, thinDiskForceXExcised_def, cartesianForceX_apply,
    cartesianForceX0_apply, cartesianForceXX_apply, cartesianForceXY_apply]
  have hm : Measurable (fun p : ℝ × ℝ ↦ forceXKernel (g.centerX i) (g.centerY j) p.1 p.2) := by
    have h : (fun p : ℝ × ℝ ↦ forceXKernel (g.centerX i) (g.centerY j) p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 - g.centerX i) /
          ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2) ^ ((3 : ℝ) / 2) := by
      ext p; rw [forceXKernel_apply]
    rw [h]; exact (measurable_fst.sub_const _).div
      ((((measurable_fst.sub_const _).pow_const 2).add
        ((measurable_snd.sub_const _).pow_const 2)).pow_const _)
  refine tendsto_pv_piecewiseLinear_aux g σGrid δxGrid δyGrid i j _ _ _ _ hm
    (fun p ↦ by rw [forceXKernel_apply, ← kernelX0_apply]; exact abs_kernelX0_le_inv_sq _ _)
    (cartesianKernelX0_zero g)
    (fun ε ↦ by
      rw [cellBox_eq_centered_square]
      exact integral_forceXKernel_excised_square_eq_zero _ _ ε _)
    (integrableOn_forceXKernel_cellBox g) (integral_forceXKernel_cellBox g)
    (integrableOn_forceXKernel_mul_sub_x_cellBox g i j)
    (integral_forceXKernel_mul_sub_x_cellBox g i j)
    (integrableOn_forceXKernel_mul_sub_y_cellBox g i j)
    (integral_forceXKernel_mul_sub_y_cellBox g i j)

/-- Exact identity `thinDiskForceXPV = cartesianForceX` for `piecewiseLinearDensity`. -/
theorem thinDiskForceXPV_piecewiseLinearDensity (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    thinDiskForceXPV (piecewiseLinearDensity g σGrid δxGrid δyGrid) (g.centerX i) (g.centerY j) =
      cartesianForceX g σGrid δxGrid δyGrid i j :=
  (hasThinDiskForceXPV_piecewiseLinearDensity g σGrid δxGrid δyGrid i j).eq_thinDiskForceXPV

/-- **Exact Cauchy Principal-Value Theorem ($y$-component)**: for any grid arrays `σGrid`,
`δxGrid`, `δyGrid`, the Cauchy principal-value $y$-force of `piecewiseLinearDensity` at every
cell center `(g.centerX i, g.centerY j)` converges to `cartesianForceY g σGrid δxGrid δyGrid i j`.
-/
theorem hasThinDiskForceYPV_piecewiseLinearDensity (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    HasThinDiskForceYPV (piecewiseLinearDensity g σGrid δxGrid δyGrid)
      (g.centerX i) (g.centerY j) (cartesianForceY g σGrid δxGrid δyGrid i j) := by
  rw [hasThinDiskForceYPV_iff, thinDiskForceYExcised_def, cartesianForceY_apply,
    cartesianForceY0_apply, cartesianForceYX_apply, cartesianForceYY_apply]
  have hm : Measurable (fun p : ℝ × ℝ ↦ forceYKernel (g.centerX i) (g.centerY j) p.1 p.2) := by
    have h : (fun p : ℝ × ℝ ↦ forceYKernel (g.centerX i) (g.centerY j) p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.2 - g.centerY j) /
          ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2) ^ ((3 : ℝ) / 2) := by
      ext p; rw [forceYKernel_apply]
    rw [h]; exact (measurable_snd.sub_const _).div
      ((((measurable_fst.sub_const _).pow_const 2).add
        ((measurable_snd.sub_const _).pow_const 2)).pow_const _)
  refine tendsto_pv_piecewiseLinear_aux g σGrid δxGrid δyGrid i j _ _ _ _ hm
    (fun p ↦ by rw [forceYKernel_apply, ← kernelY0_apply]; exact abs_kernelY0_le_inv_sq _ _)
    (cartesianKernelY0_zero g)
    (fun ε ↦ by
      rw [cellBox_eq_centered_square]
      exact integral_forceYKernel_excised_square_eq_zero _ _ ε _)
    (integrableOn_forceYKernel_cellBox g) (integral_forceYKernel_cellBox g)
    (integrableOn_forceYKernel_mul_sub_x_cellBox g i j)
    (integral_forceYKernel_mul_sub_x_cellBox g i j)
    (integrableOn_forceYKernel_mul_sub_y_cellBox g i j)
    (integral_forceYKernel_mul_sub_y_cellBox g i j)

/-- Exact identity `thinDiskForceYPV = cartesianForceY` for `piecewiseLinearDensity`. -/
theorem thinDiskForceYPV_piecewiseLinearDensity (g : CartesianGrid)
    (σGrid δxGrid δyGrid : Fin g.numZones → Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    thinDiskForceYPV (piecewiseLinearDensity g σGrid δxGrid δyGrid) (g.centerX i) (g.centerY j) =
      cartesianForceY g σGrid δxGrid δyGrid i j :=
  (hasThinDiskForceYPV_piecewiseLinearDensity g σGrid δxGrid δyGrid i j).eq_thinDiskForceYPV

end Papers.arxiv_1210_1912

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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1210_1912.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Comparison of Poisson Stencils, Kalnajs Spectral Transform, and Softened Kernels

Formalization under standard Lean axioms of the three thin-disk self-gravity comparison methods in
C. C. Yen, R. E. Taam, K. H. C. Yeh, and K. C. Jea, "Self-gravitational force calculation of
infinitesimally thin gaseous disks" (`arXiv:1210.1912v1`).

## Main declarations

* **Poisson stencils**: `fdNegLaplacian3D`, `fdNegLaplacian2D`,
  `fdNegLaplacian3D_zero_sub_fdNegLaplacian2D`, `fdNegLaplacian3D_unitBallPotential`,
  `fdNegLaplacian2D_unitBallPotential_ne`, `laplacian3D_neg_newtonianKernel3D`,
  `planarLaplacian_neg_newtonianKernel3D_axis`, `fdNegLaplacian3D_neg_newtonianKernel3D_ne_2D`,
  `CartesianGrid.unknowns2D_lt_unknowns3D`.
* **Kalnajs method**: `kalnajsRadialEquiv`, `bijOn_kalnajsDiskTransform`, `kalnajsKernel`,
  `kalnajsKernel_im_eq_zero`, `kalnajsKernel_re_pos`, `kalnajsSpectralPotential`,
  `kalnajsA0`, `kalnajsA0Trunc`, `kalnajsHoleError`, `kalnajsA0_eq_add_holeError`,
  `kalnajsHoleError_const_zero_re_pos`, `exists_kalnajsHoleError_zero_re_pos_of_continuous`.
* **Softened & Binney–Tremaine kernels**: `softenedKernel2D`, `contDiff_softenedKernel2D`,
  `softenedKernel2D_center_congr`, `abs_softenedKernel2D_sub_exact_bounds`,
  `softenedDiskCenterBias_eq`, `tendsto_softenedDiskCenterBias_div`,
  `softenedDiskCenterBias_dx_bounds`, `binneyTremaineKernel`,
  `reducedPotential_polarNewtonianKernel_eq_binneyTremaine`, `cosh_sub_cos_eq_zero_iff`.

## Source correspondence

* `manuscriptR2T2.tex`, Section 5.2 (lines 1056–1219,
  `\label{uPotentials}`, `\label{Amalpha}`).

-/

public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_1210_1912

/-! ### 3D 7-Point vs 2D 5-Point Finite-Difference Poisson Stencils -/

section FiniteDifferencePoisson

/-- Three-dimensional 7-point negative finite-difference Laplacian stencil. -/
noncomputable def fdNegLaplacian3D (Φ : ℝ → ℝ → ℝ → ℝ) (dx dy dz x y z : ℝ) : ℝ :=
  (-Φ (x + dx) y z + 2 * Φ x y z - Φ (x - dx) y z) / dx ^ 2 +
    (-Φ x (y + dy) z + 2 * Φ x y z - Φ x (y - dy) z) / dy ^ 2 +
    (-Φ x y (z + dz) + 2 * Φ x y z - Φ x y (z - dz)) / dz ^ 2
theorem fdNegLaplacian3D_def (Φ : ℝ → ℝ → ℝ → ℝ) : fdNegLaplacian3D Φ = fun dx dy dz x y z ↦
    (-Φ (x + dx) y z + 2 * Φ x y z - Φ (x - dx) y z) / dx ^ 2 +
      (-Φ x (y + dy) z + 2 * Φ x y z - Φ x (y - dy) z) / dy ^ 2 +
      (-Φ x y (z + dz) + 2 * Φ x y z - Φ x y (z - dz)) / dz ^ 2 := by rfl
@[simp, grind =] theorem fdNegLaplacian3D_apply (Φ : ℝ → ℝ → ℝ → ℝ) (dx dy dz x y z : ℝ) :
    fdNegLaplacian3D Φ dx dy dz x y z = (-Φ (x + dx) y z + 2 * Φ x y z - Φ (x - dx) y z) / dx ^ 2 +
      (-Φ x (y + dy) z + 2 * Φ x y z - Φ x (y - dy) z) / dy ^ 2 +
      (-Φ x y (z + dz) + 2 * Φ x y z - Φ x y (z - dz)) / dz ^ 2 := by rfl
/-- Reduced 2D 5-point negative finite-difference Laplacian stencil on the disk plane $z = 0$. -/
noncomputable def fdNegLaplacian2D (Φ : ℝ → ℝ → ℝ → ℝ) (dx dy x y : ℝ) : ℝ :=
  (-Φ (x + dx) y 0 + 2 * Φ x y 0 - Φ (x - dx) y 0) / dx ^ 2 +
    (-Φ x (y + dy) 0 + 2 * Φ x y 0 - Φ x (y - dy) 0) / dy ^ 2
theorem fdNegLaplacian2D_def (Φ : ℝ → ℝ → ℝ → ℝ) : fdNegLaplacian2D Φ = fun dx dy x y ↦
    (-Φ (x + dx) y 0 + 2 * Φ x y 0 - Φ (x - dx) y 0) / dx ^ 2 +
      (-Φ x (y + dy) 0 + 2 * Φ x y 0 - Φ x (y - dy) 0) / dy ^ 2 := by rfl
@[simp, grind =] theorem fdNegLaplacian2D_apply (Φ : ℝ → ℝ → ℝ → ℝ) (dx dy x y : ℝ) :
    fdNegLaplacian2D Φ dx dy x y = (-Φ (x + dx) y 0 + 2 * Φ x y 0 - Φ (x - dx) y 0) / dx ^ 2 +
      (-Φ x (y + dy) 0 + 2 * Φ x y 0 - Φ x (y - dy) 0) / dy ^ 2 := by rfl
/-- On $z = 0$, `fdNegLaplacian3D - fdNegLaplacian2D` equals the transverse $z$-difference. -/
theorem fdNegLaplacian3D_zero_sub_fdNegLaplacian2D (Φ : ℝ → ℝ → ℝ → ℝ) (dx dy dz x y : ℝ) :
    fdNegLaplacian3D Φ dx dy dz x y 0 - fdNegLaplacian2D Φ dx dy x y =
      (-Φ x y dz + 2 * Φ x y 0 - Φ x y (-dz)) / dz ^ 2 := by
  simp only [fdNegLaplacian3D_apply, fdNegLaplacian2D_apply, zero_add, zero_sub]; ring
/-- For `unitBallPotential`, `fdNegLaplacian3D` equals $-4\pi$ for any nonzero mesh spacings. -/
theorem fdNegLaplacian3D_unitBallPotential {dx dy dz : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hdz : dz ≠ 0) (x y z : ℝ) :
    fdNegLaplacian3D unitBallPotential dx dy dz x y z = -4 * Real.pi := by
  simp only [fdNegLaplacian3D_apply, unitBallPotential_apply]; field_simp; ring
/-- For `unitBallPotential`, `fdNegLaplacian2D` on $z = 0$ evaluates to $-8\pi/3$. -/
theorem fdNegLaplacian2D_unitBallPotential {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (x y : ℝ) :
    fdNegLaplacian2D unitBallPotential dx dy x y = -(8 * Real.pi / 3) := by
  simp only [fdNegLaplacian2D_apply, unitBallPotential_apply]; field_simp; ring
/-- On $z = 0$, `fdNegLaplacian2D` on `unitBallPotential` differs from $-4\pi$ and from 3D. -/
theorem fdNegLaplacian2D_unitBallPotential_ne {dx dy dz : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hdz : dz ≠ 0) (x y : ℝ) :
    fdNegLaplacian2D unitBallPotential dx dy x y ≠ -4 * Real.pi ∧
      fdNegLaplacian3D unitBallPotential dx dy dz x y 0 ≠
        fdNegLaplacian2D unitBallPotential dx dy x y := by
  rw [fdNegLaplacian2D_unitBallPotential hdx hdy, fdNegLaplacian3D_unitBallPotential hdx hdy hdz]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
private lemma hasDerivAt_neg_inv_sqrt_sq_add {t C : ℝ} (hpos : 0 < t ^ 2 + C) :
    HasDerivAt (fun s : ℝ ↦ -(Real.sqrt (s ^ 2 + C))⁻¹) (t * (t ^ 2 + C) ^ (-(3 : ℝ) / 2)) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + C) (2 * t) t := by
    convert ((hasDerivAt_id' t).pow 2).add_const C using 1; ring
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + C)) (t / Real.sqrt (t ^ 2 + C)) t := by
    convert hsq.sqrt hpos.ne' using 1; ring
  have hspos : 0 < Real.sqrt (t ^ 2 + C) := Real.sqrt_pos.mpr hpos
  convert (hsqrt.inv hspos.ne').neg using 1
  rw [show (t ^ 2 + C) ^ (-(3 : ℝ) / 2) = ((t ^ 2 + C) * Real.sqrt (t ^ 2 + C))⁻¹ by
    rw [show (-(3 : ℝ) / 2) = -((1 : ℝ) + (1 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow], Real.sq_sqrt hpos.le]
  have h1 : t ^ 2 + C ≠ 0 := hpos.ne'; have h2 : Real.sqrt (t ^ 2 + C) ≠ 0 := hspos.ne'; field_simp
private lemma deriv_deriv_neg_inv_sqrt_sq_add {t₀ C : ℝ} (hpos : 0 < t₀ ^ 2 + C) :
    deriv (deriv (fun s : ℝ ↦ -(Real.sqrt (s ^ 2 + C))⁻¹)) t₀ =
      (C - 2 * t₀ ^ 2) / (t₀ ^ 2 + C) ^ ((5 : ℝ) / 2) := by
  have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + C} :=
    isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
  have hev : deriv (fun s : ℝ ↦ -(Real.sqrt (s ^ 2 + C))⁻¹) =ᶠ[𝓝 t₀]
      fun s : ℝ ↦ s * (s ^ 2 + C) ^ (-(3 : ℝ) / 2) := by
    filter_upwards [hopen.mem_nhds hpos] with s hs; exact (hasDerivAt_neg_inv_sqrt_sq_add hs).deriv
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + C) (2 * t₀) t₀ := by
    convert ((hasDerivAt_id' t₀).pow 2).add_const C using 1; ring
  have hprod : HasDerivAt (fun s : ℝ ↦ s * (s ^ 2 + C) ^ (-(3 : ℝ) / 2))
      (1 * (t₀ ^ 2 + C) ^ (-(3 : ℝ) / 2) +
        t₀ * (2 * t₀ * (-(3 : ℝ) / 2) * (t₀ ^ 2 + C) ^ (-(3 : ℝ) / 2 - 1))) t₀ :=
    (hasDerivAt_id' t₀).mul (HasDerivAt.rpow_const hsq (Or.inl hpos.ne'))
  rw [hev.deriv_eq, hprod.deriv,
    show (t₀ ^ 2 + C) ^ (-(3 : ℝ) / 2) = (t₀ ^ 2 + C) / (t₀ ^ 2 + C) ^ ((5 : ℝ) / 2) by
      rw [eq_div_iff (Real.rpow_pos_of_pos hpos _).ne', ← Real.rpow_add hpos,
        show -(3 : ℝ) / 2 + 5 / 2 = 1 by norm_num, Real.rpow_one],
    show (t₀ ^ 2 + C) ^ (-(3 : ℝ) / 2 - 1) = ((t₀ ^ 2 + C) ^ ((5 : ℝ) / 2))⁻¹ by
      rw [show (-(3 : ℝ) / 2 - 1) = -((5 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le]]
  have hd : (t₀ ^ 2 + C) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'; field_simp; ring

/-- Off $(0, 0, 0)$ ($x^2 + y^2 + z^2 > 0$), $-\mathcal{K}$ satisfies $\Delta(-\mathcal{K}) = 0$. -/
theorem laplacian3D_neg_newtonianKernel3D {x y z : ℝ} (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    laplacian3D (fun a b c ↦ -newtonianKernel3D a b c) x y z = 0 := by
  rw [laplacian3D_apply,
    show (fun s ↦ -newtonianKernel3D s y z) = fun s ↦ -(Real.sqrt (s ^ 2 + (y ^ 2 + z ^ 2)))⁻¹ by
      ext s; simp only [newtonianKernel3D_apply, add_assoc],
    show (fun s ↦ -newtonianKernel3D x s z) = fun s ↦ -(Real.sqrt (s ^ 2 + (x ^ 2 + z ^ 2)))⁻¹ by
      ext s; simp only [newtonianKernel3D_apply]; ring_nf,
    show (fun s ↦ -newtonianKernel3D x y s) = fun s ↦ -(Real.sqrt (s ^ 2 + (x ^ 2 + y ^ 2)))⁻¹ by
      ext s; simp only [newtonianKernel3D_apply]; ring_nf,
    deriv_deriv_neg_inv_sqrt_sq_add (by linarith : 0 < x ^ 2 + (y ^ 2 + z ^ 2)),
    deriv_deriv_neg_inv_sqrt_sq_add (by linarith : 0 < y ^ 2 + (x ^ 2 + z ^ 2)),
    deriv_deriv_neg_inv_sqrt_sq_add (by linarith : 0 < z ^ 2 + (x ^ 2 + y ^ 2)),
    show y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + (y ^ 2 + z ^ 2) by ring,
    show z ^ 2 + (x ^ 2 + y ^ 2) = x ^ 2 + (y ^ 2 + z ^ 2) by ring]; ring

/-- Off $(0, 0)$ in $z = 0$, $(\partial_x^2 + \partial_y^2)(-\mathcal{K}) = -(x^2 + y^2)^{-3/2}$. -/
theorem planarLaplacian_neg_newtonianKernel3D {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    deriv (deriv (fun s ↦ -newtonianKernel3D s y 0)) x +
      deriv (deriv (fun s ↦ -newtonianKernel3D x s 0)) y =
        -1 / (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [show (fun s ↦ -newtonianKernel3D s y 0) = fun s ↦ -(Real.sqrt (s ^ 2 + y ^ 2))⁻¹ by
      ext s; simp only [newtonianKernel3D_zero, newtonianKernel2D_apply],
    show (fun s ↦ -newtonianKernel3D x s 0) = fun s ↦ -(Real.sqrt (s ^ 2 + x ^ 2))⁻¹ by
      ext s; simp only [newtonianKernel3D_zero, newtonianKernel2D_apply, add_comm],
    deriv_deriv_neg_inv_sqrt_sq_add hpos,
    deriv_deriv_neg_inv_sqrt_sq_add (by linarith : 0 < y ^ 2 + x ^ 2),
    show y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 by ring,
    show (x ^ 2 + y ^ 2) ^ ((5 : ℝ) / 2) = (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) ^ ((3 : ℝ) / 2) by
      rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]]
  have h1 := hpos.ne'; have h2 := (Real.rpow_pos_of_pos hpos ((3 : ℝ) / 2)).ne'; field_simp; ring

/-- At $(x, 0, 0)$ with $x > 0$, $\Delta(-\mathcal{K}) = 0$, while the 2D Laplacian is $-1/x^3$. -/
theorem planarLaplacian_neg_newtonianKernel3D_axis {x : ℝ} (hx : 0 < x) :
    laplacian3D (fun a b c ↦ -newtonianKernel3D a b c) x 0 0 = 0 ∧
      deriv (deriv (fun s ↦ -newtonianKernel3D s 0 0)) x +
        deriv (deriv (fun s ↦ -newtonianKernel3D x s 0)) 0 = -1 / x ^ 3 ∧
      deriv (deriv (fun s ↦ -newtonianKernel3D s 0 0)) x +
        deriv (deriv (fun s ↦ -newtonianKernel3D x s 0)) 0 ≠ 0 := by
  have hp : deriv (deriv (fun s ↦ -newtonianKernel3D s 0 0)) x +
      deriv (deriv (fun s ↦ -newtonianKernel3D x s 0)) 0 = -1 / x ^ 3 := by
    rw [planarLaplacian_neg_newtonianKernel3D (by positivity : 0 < x ^ 2 + 0 ^ 2),
      zero_pow (by norm_num), add_zero, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; norm_num
  exact ⟨laplacian3D_neg_newtonianKernel3D (by positivity), hp,
    hp.symm ▸ div_ne_zero (by norm_num) (pow_pos hx 3).ne'⟩

/-- Off $(0, 0)$ on $z = 0$, the $z$-stencil difference of $-\mathcal{K}$ is `< 0` ($dz \neq 0$). -/
theorem transverseFD_neg_newtonianKernel3D_neg {x y dz : ℝ} (hpos : 0 < x ^ 2 + y ^ 2)
    (hdz : dz ≠ 0) :
    (-(-newtonianKernel3D x y dz) + 2 * (-newtonianKernel3D x y 0) -
      (-newtonianKernel3D x y (-dz))) / dz ^ 2 < 0 := by
  simp only [newtonianKernel3D_apply, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hinv := inv_strictAnti₀ (Real.sqrt_pos.mpr hpos)
    (Real.sqrt_lt_sqrt hpos.le (by linarith [sq_pos_of_ne_zero hdz] :
      x ^ 2 + y ^ 2 < x ^ 2 + y ^ 2 + dz ^ 2))
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hdz)

/-- Off $(0, 0)$ on $z = 0$, `fdNegLaplacian3D` of $-\mathcal{K}$ is `< fdNegLaplacian2D`. -/
theorem fdNegLaplacian3D_neg_newtonianKernel3D_lt_2D {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2)
    (dx dy : ℝ) {dz : ℝ} (hdz : dz ≠ 0) :
    fdNegLaplacian3D (fun a b c ↦ -newtonianKernel3D a b c) dx dy dz x y 0 <
      fdNegLaplacian2D (fun a b c ↦ -newtonianKernel3D a b c) dx dy x y := by
  linarith [fdNegLaplacian3D_zero_sub_fdNegLaplacian2D
    (fun a b c ↦ -newtonianKernel3D a b c) dx dy dz x y,
    transverseFD_neg_newtonianKernel3D_neg hpos hdz]

/-- At $(x, 0, 0)$ with $0 < dx < x$ and $dz \neq 0$, `fdNegLaplacian3D ≠ fdNegLaplacian2D`. -/
theorem fdNegLaplacian3D_neg_newtonianKernel3D_ne_2D {x dx : ℝ} (hdx : 0 < dx) (hdxx : dx < x)
    (dy : ℝ) {dz : ℝ} (hdz : dz ≠ 0) :
    0 < (x - dx) ^ 2 ∧ fdNegLaplacian3D (fun a b c ↦ -newtonianKernel3D a b c) dx dy dz x 0 0 ≠
      fdNegLaplacian2D (fun a b c ↦ -newtonianKernel3D a b c) dx dy x 0 :=
  ⟨sq_pos_of_pos (sub_pos.mpr hdxx), (fdNegLaplacian3D_neg_newtonianKernel3D_lt_2D
    (by have hx := lt_trans hdx hdxx; positivity : 0 < x ^ 2 + (0 : ℝ) ^ 2) dx dy hdz).ne⟩

/-- For $N = g.\mathrm{numZones} \ge 2$, the 2D mesh has $N^2 < N^3$ unknowns vs 3D. -/
theorem CartesianGrid.unknowns2D_lt_unknowns3D (g : CartesianGrid) (hN : 2 ≤ g.numZones) :
    Fintype.card (Fin g.numZones × Fin g.numZones) = g.numZones ^ 2 ∧
      Fintype.card (Fin g.numZones × Fin g.numZones × Fin g.numZones) = g.numZones ^ 3 ∧
      g.numZones ^ 2 < g.numZones ^ 3 :=
  ⟨by simp [sq], by simp [pow_three], Nat.pow_lt_pow_right (by omega) (by norm_num)⟩

end FiniteDifferencePoisson

/-! ### Kalnajs Logarithmic-Polar Spectral Method and Inner-Hole Truncation Error -/

section KalnajsMethod

/-- Bijection between $u \in (-\infty, 0]$ and $r = e^u \in (0, 1]$, with inverse $u = \ln r$. -/
noncomputable def kalnajsRadialEquiv : Set.Iic (0 : ℝ) ≃ Set.Ioc (0 : ℝ) 1 where
  toFun u := ⟨Real.exp u.1, Real.exp_pos u.1, Real.exp_le_one_iff.mpr u.2⟩
  invFun r := ⟨Real.log r.1, Real.log_nonpos r.2.1.le r.2.2⟩
  left_inv u := Subtype.ext (Real.log_exp u.1)
  right_inv r := Subtype.ext (Real.exp_log r.2.1)
@[simp, grind =] theorem kalnajsRadialEquiv_coe_apply (u : Set.Iic (0 : ℝ)) :
    (kalnajsRadialEquiv u : ℝ) = Real.exp u.1 := by rfl
@[simp, grind =] theorem kalnajsRadialEquiv_symm_coe_apply (r : Set.Ioc (0 : ℝ) 1) :
    (kalnajsRadialEquiv.symm r : ℝ) = Real.log r.1 := by rfl

/-- `Real.exp` and `Real.log` give inverse bijections between $(-\infty, 0]$ and $(0, 1]$. -/
theorem bijOn_kalnajsRadialEquiv :
    Set.BijOn Real.exp (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) 1) ∧
      Set.BijOn Real.log (Set.Ioc (0 : ℝ) 1) (Set.Iic (0 : ℝ)) ∧
      ∀ u : Set.Iic (0 : ℝ), (kalnajsRadialEquiv u : ℝ) = Real.exp u.1 := by
  have hinv : Set.InvOn Real.log Real.exp (Set.Iic (0 : ℝ)) (Set.Ioc (0 : ℝ) 1) :=
    ⟨fun u _ ↦ Real.log_exp u, fun _ hr ↦ Real.exp_log hr.1⟩
  exact ⟨hinv.bijOn (fun u hu ↦ ⟨Real.exp_pos u, Real.exp_le_one_iff.mpr hu⟩)
      (fun _ hr ↦ Real.log_nonpos hr.1.le hr.2),
    hinv.symm.bijOn (fun _ hr ↦ Real.log_nonpos hr.1.le hr.2)
      (fun u hu ↦ ⟨Real.exp_pos u, Real.exp_le_one_iff.mpr hu⟩), kalnajsRadialEquiv_coe_apply⟩

/-- `(u, θ) ↦ (e^u, θ)` maps $(-\infty, 0] \times [0, 2\pi]$ bijectively onto
$(0, 1] \times [0, 2\pi]$, excluding $r = 0$. -/
theorem bijOn_kalnajsDiskTransform :
    Set.BijOn (fun p : ℝ × ℝ ↦ (Real.exp p.1, p.2))
        (Set.Iic (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      Set.BijOn (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2))
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
        (Set.Iic (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ θ : ℝ, ((0 : ℝ), θ) ∉ Set.range (fun p : ℝ × ℝ ↦ (Real.exp p.1, p.2))) ∧
      ∀ u : Set.Iic (0 : ℝ), (kalnajsRadialEquiv u : ℝ) = Real.exp u.1 := by
  have hinv : Set.InvOn (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2)) (fun p : ℝ × ℝ ↦ (Real.exp p.1, p.2))
      (Set.Iic (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    ⟨fun ⟨u, _⟩ _ ↦ by simp [Real.log_exp], fun ⟨_, _⟩ ⟨hr, _⟩ ↦ by simp [Real.exp_log hr.1]⟩
  refine ⟨hinv.bijOn (fun ⟨u, _⟩ ⟨hu, hθ⟩ ↦ ⟨⟨Real.exp_pos u, Real.exp_le_one_iff.mpr hu⟩, hθ⟩)
      (fun ⟨_, _⟩ ⟨hr, hθ⟩ ↦ ⟨Real.log_nonpos hr.1.le hr.2, hθ⟩),
    hinv.symm.bijOn (fun ⟨_, _⟩ ⟨hr, hθ⟩ ↦ ⟨Real.log_nonpos hr.1.le hr.2, hθ⟩)
      (fun ⟨u, _⟩ ⟨hu, hθ⟩ ↦ ⟨⟨Real.exp_pos u, Real.exp_le_one_iff.mpr hu⟩, hθ⟩),
    fun _ ⟨⟨u, _⟩, h⟩ ↦ (Real.exp_pos u).ne' (Prod.mk.inj h).1, kalnajsRadialEquiv_coe_apply⟩

/-- Kalnajs logarithmic-polar spectral kernel $K(\alpha, m)$ built from `Complex.Gamma`. -/
noncomputable def kalnajsKernel (α : ℝ) (m : ℤ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.Gamma (((m : ℂ) + 1 / 2 + Complex.I * α) / 2) *
    Complex.Gamma (((m : ℂ) + 1 / 2 - Complex.I * α) / 2)) /
    (Complex.Gamma (((m : ℂ) + 3 / 2 + Complex.I * α) / 2) *
      Complex.Gamma (((m : ℂ) + 3 / 2 - Complex.I * α) / 2))
theorem kalnajsKernel_def : kalnajsKernel = fun (α : ℝ) (m : ℤ) ↦
    (1 / 2 : ℂ) * (Complex.Gamma (((m : ℂ) + 1 / 2 + Complex.I * α) / 2) *
      Complex.Gamma (((m : ℂ) + 1 / 2 - Complex.I * α) / 2)) /
      (Complex.Gamma (((m : ℂ) + 3 / 2 + Complex.I * α) / 2) *
        Complex.Gamma (((m : ℂ) + 3 / 2 - Complex.I * α) / 2)) := by rfl
@[simp, grind =] theorem kalnajsKernel_apply (α : ℝ) (m : ℤ) : kalnajsKernel α m =
    (1 / 2 : ℂ) * (Complex.Gamma (((m : ℂ) + 1 / 2 + Complex.I * α) / 2) *
      Complex.Gamma (((m : ℂ) + 1 / 2 - Complex.I * α) / 2)) /
      (Complex.Gamma (((m : ℂ) + 3 / 2 + Complex.I * α) / 2) *
        Complex.Gamma (((m : ℂ) + 3 / 2 - Complex.I * α) / 2)) := by rfl

private lemma conj_kalnajs_arg (m : ℤ) (k α : ℝ) :
    ((m : ℂ) + (k : ℂ) - Complex.I * α) / 2 =
      starRingEnd ℂ (((m : ℂ) + (k : ℂ) + Complex.I * α) / 2) := by
  simp only [map_div₀, map_add, map_intCast, Complex.conj_ofReal, map_mul, Complex.conj_I,
    map_ofNat]; ring
private lemma gamma_half_odd_ne_zero (m : ℤ) (α : ℝ) {k : ℤ} (hk : Odd k) :
    Complex.Gamma (((m : ℂ) + (k : ℂ) / 2 + Complex.I * α) / 2) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun n hn ↦ ?_
  have hre := congr_arg Complex.re hn
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_zero, add_zero, Complex.neg_re, Complex.natCast_re] at hre
  have hint : (2 * m + k : ℤ) = -4 * (n : ℤ) := by
    exact_mod_cast (by linarith : (2 * (m : ℝ) + (k : ℝ)) = -4 * (n : ℝ))
  rcases hk with ⟨j, rfl⟩; omega

/-- `kalnajsKernel` equals the real ratio of squared Gamma moduli. -/
theorem kalnajsKernel_eq_ofReal (α : ℝ) (m : ℤ) :
    kalnajsKernel α m = (((1 / 2 : ℝ) *
      Complex.normSq (Complex.Gamma (((m : ℂ) + 1 / 2 + Complex.I * α) / 2)) /
      Complex.normSq (Complex.Gamma (((m : ℂ) + 3 / 2 + Complex.I * α) / 2)) : ℝ) : ℂ) := by
  have hc1 := conj_kalnajs_arg m (1 / 2) α; have hc2 := conj_kalnajs_arg m (3 / 2) α
  push_cast at hc1 hc2; rw [kalnajsKernel_apply, hc1, hc2, Complex.Gamma_conj, Complex.Gamma_conj,
    Complex.mul_conj, Complex.mul_conj]; push_cast; rfl

/-- For every $\alpha \in \mathbb{R}$ and $m \in \mathbb{Z}$, `kalnajsKernel α m` is real. -/
theorem kalnajsKernel_im_eq_zero (α : ℝ) (m : ℤ) : (kalnajsKernel α m).im = 0 := by
  rw [kalnajsKernel_eq_ofReal, Complex.ofReal_im]

/-- For every $\alpha \in \mathbb{R}$ and $m \in \mathbb{Z}$, `(kalnajsKernel α m).re > 0`. -/
theorem kalnajsKernel_re_pos (α : ℝ) (m : ℤ) : 0 < (kalnajsKernel α m).re := by
  rw [kalnajsKernel_eq_ofReal, Complex.ofReal_re]
  have h1 := gamma_half_odd_ne_zero m α (k := 1) ⟨0, by ring⟩
  have h2 := gamma_half_odd_ne_zero m α (k := 3) ⟨1, by ring⟩; push_cast at h1 h2
  have hn1 := Complex.normSq_pos.mpr h1; have hn2 := Complex.normSq_pos.mpr h2; positivity

/-- `kalnajsKernel` is an even function of the radial frequency $\alpha$. -/
theorem kalnajsKernel_neg (α : ℝ) (m : ℤ) : kalnajsKernel (-α) m = kalnajsKernel α m := by
  simp only [kalnajsKernel_apply, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]; ring_nf

/-- Kalnajs reduced surface density $e^{3u/2} \sigma(e^u, \theta)$. -/
noncomputable def kalnajsReducedDensity (σ : ℝ → ℝ → ℝ) (u θ : ℝ) : ℝ :=
  Real.exp (3 * u / 2) * σ (Real.exp u) θ
theorem kalnajsReducedDensity_def (σ : ℝ → ℝ → ℝ) :
    kalnajsReducedDensity σ = fun u θ ↦ Real.exp (3 * u / 2) * σ (Real.exp u) θ := by rfl
@[simp, grind =] theorem kalnajsReducedDensity_apply (σ : ℝ → ℝ → ℝ) (u θ : ℝ) :
    kalnajsReducedDensity σ u θ = Real.exp (3 * u / 2) * σ (Real.exp u) θ := by rfl

/-- Kalnajs reduced gravitational potential $e^{u/2} \Phi(e^u, \theta)$. -/
noncomputable def kalnajsReducedPotential (Φ : ℝ → ℝ → ℝ) (u θ : ℝ) : ℝ :=
  Real.exp (u / 2) * Φ (Real.exp u) θ
theorem kalnajsReducedPotential_def (Φ : ℝ → ℝ → ℝ) :
    kalnajsReducedPotential Φ = fun u θ ↦ Real.exp (u / 2) * Φ (Real.exp u) θ := by rfl
@[simp, grind =] theorem kalnajsReducedPotential_apply (Φ : ℝ → ℝ → ℝ) (u θ : ℝ) :
    kalnajsReducedPotential Φ u θ = Real.exp (u / 2) * Φ (Real.exp u) θ := by rfl

/-- Kalnajs spectral reduced potential
$-(G / (2\pi)) \sum_m \int_{\mathbb{R}} K(\alpha, m) A_m(\alpha) e^{i(m\theta + \alpha u)}$. -/
noncomputable def kalnajsSpectralPotential (G : ℝ) (A : ℤ → ℝ → ℂ) (u θ : ℝ) : ℂ :=
  -((G / (2 * Real.pi) : ℝ) : ℂ) * ∑' m : ℤ,
    ∫ α : ℝ, kalnajsKernel α m * A m α * Complex.exp (Complex.I * ((m : ℂ) * θ + α * u))
theorem kalnajsSpectralPotential_def (G : ℝ) (A : ℤ → ℝ → ℂ) :
    kalnajsSpectralPotential G A = fun (u : ℝ) (θ : ℝ) ↦ -((G / (2 * Real.pi) : ℝ) : ℂ) * ∑' m : ℤ,
      ∫ α : ℝ, kalnajsKernel α m * A m α * Complex.exp (Complex.I * ((m : ℂ) * θ + α * u)) := by rfl
@[simp, grind =] theorem kalnajsSpectralPotential_apply (G : ℝ) (A : ℤ → ℝ → ℂ) (u θ : ℝ) :
    kalnajsSpectralPotential G A u θ = -((G / (2 * Real.pi) : ℝ) : ℂ) * ∑' m : ℤ,
      ∫ α : ℝ, kalnajsKernel α m * A m α * Complex.exp (Complex.I * ((m : ℂ) * θ + α * u)) := by rfl

/-- Axisymmetric ($m = 0$) reduction of `kalnajsSpectralPotential`. -/
theorem kalnajsSpectralPotential_axisymmetric (G : ℝ) (A₀ : ℝ → ℂ) (u θ : ℝ) :
    kalnajsSpectralPotential G (fun m ↦ if m = 0 then A₀ else 0) u θ =
      -((G / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ α : ℝ, kalnajsKernel α 0 * A₀ α * Complex.exp (Complex.I * α * u) := by
  rw [kalnajsSpectralPotential_apply, tsum_eq_single 0 fun m hm ↦ by simp [hm]]; simp [mul_assoc]

/-- Exact axisymmetric ($m = 0$) Kalnajs spectral transform on $(-\infty, 0]$. -/
noncomputable def kalnajsA0 (σ : ℝ → ℝ) (α : ℝ) : ℂ := ∫ u in Set.Iic (0 : ℝ),
    (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u)
theorem kalnajsA0_def (σ : ℝ → ℝ) : kalnajsA0 σ = fun (α : ℝ) ↦ ∫ u in Set.Iic (0 : ℝ),
    (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u) := by rfl
@[simp, grind =] theorem kalnajsA0_apply (σ : ℝ → ℝ) (α : ℝ) : kalnajsA0 σ α = ∫ u in Set.Iic 0,
    (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u) := by rfl

/-- Truncated axisymmetric Kalnajs transform on $[u_{\min}, 0]$. -/
noncomputable def kalnajsA0Trunc (σ : ℝ → ℝ) (uMin α : ℝ) : ℂ := ∫ u in uMin..(0 : ℝ),
    (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u)
theorem kalnajsA0Trunc_def (σ : ℝ → ℝ) (uMin : ℝ) : kalnajsA0Trunc σ uMin = fun (α : ℝ) ↦
    ∫ u in uMin..0, (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) *
      Complex.exp (-Complex.I * α * u) := by rfl
@[simp, grind =] theorem kalnajsA0Trunc_apply (σ : ℝ → ℝ) (uMin α : ℝ) : kalnajsA0Trunc σ uMin α =
    ∫ u in uMin..0, (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) *
      Complex.exp (-Complex.I * α * u) := by rfl

/-- Inner-hole truncation error on $(-\infty, u_{\min}]$ (excising $r \in (0, e^{u_{\min}}]$). -/
noncomputable def kalnajsHoleError (σ : ℝ → ℝ) (uMin α : ℝ) : ℂ := ∫ u in Set.Iic uMin,
    (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u)
theorem kalnajsHoleError_def (σ : ℝ → ℝ) (uMin : ℝ) : kalnajsHoleError σ uMin =
    fun (α : ℝ) ↦ ∫ u in Set.Iic uMin,
      (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u) := by rfl
@[simp, grind =] theorem kalnajsHoleError_apply (σ : ℝ → ℝ) (uMin α : ℝ) :
    kalnajsHoleError σ uMin α = ∫ u in Set.Iic uMin,
      (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u) := by rfl
private lemma integrableOn_exp_three_halves_Iic (b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (3 * u / 2)) (Set.Iic b) := by
  convert integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 3 / 2) b using 2 with u; ring_nf
private lemma integral_exp_three_halves_Iic (b : ℝ) :
    ∫ u : ℝ in Set.Iic b, Real.exp (3 * u / 2) = (2 / 3 : ℝ) * Real.exp (3 * b / 2) := by
  rw [show (fun u : ℝ ↦ Real.exp (3 * u / 2)) = fun u ↦ Real.exp ((3 / 2 : ℝ) * u) by
    ext u; ring_nf, integral_exp_mul_Iic (by norm_num) b]; ring_nf
private lemma integrableOn_kalnajs_Iic {σ : ℝ → ℝ} (hmeas : Measurable σ) {b M : ℝ}
    (hbdd : ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp b), |σ r| ≤ M) (α : ℝ) :
    IntegrableOn (fun u : ℝ ↦
      (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * α * u))
      (Set.Iic b) := by
  refine Integrable.mono' ((integrableOn_exp_three_halves_Iic b).const_mul (max M 0))
    ((((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul measurable_id).div_const 2))).mul
      (Complex.measurable_ofReal.comp (hmeas.comp Real.measurable_exp))).mul
      (Complex.measurable_exp.comp
        (measurable_const.mul Complex.measurable_ofReal))).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Iic]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
  have hnorm : ‖Complex.exp (-Complex.I * (α : ℂ) * (u : ℂ))‖ = 1 := by
    rw [show -Complex.I * (α : ℂ) * (u : ℂ) = ((-(α * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hnorm, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hbdd _ ⟨Real.exp_pos u, Real.exp_le_exp.mpr hu⟩).trans (le_max_left M 0)) (Real.exp_pos _).le

/-- Decomposition `kalnajsA0 σ α = kalnajsA0Trunc σ uMin α + kalnajsHoleError σ uMin α`. -/
theorem kalnajsA0_eq_add_holeError {σ : ℝ → ℝ} (hmeas : Measurable σ)
    (hbdd : ∃ M : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, |σ r| ≤ M) {uMin : ℝ} (hu : uMin ≤ 0) (α : ℝ) :
    kalnajsA0 σ α = kalnajsA0Trunc σ uMin α + kalnajsHoleError σ uMin α := by
  obtain ⟨M, hM⟩ := hbdd
  have hint := integrableOn_kalnajs_Iic hmeas (b := 0) (fun r hr ↦ hM r (by simpa using hr)) α
  rw [kalnajsA0_apply, kalnajsA0Trunc_apply, kalnajsHoleError_apply,
    intervalIntegral.integral_of_le hu, ← Set.Iic_union_Ioc_eq_Iic hu,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (hint.mono_set (Set.Iic_subset_Iic.mpr hu)) (hint.mono_set Set.Ioc_subset_Iic_self), add_comm]

private lemma kalnajsHoleError_zero_eq {σ : ℝ → ℝ} {uMin : ℝ}
    (hint : IntegrableOn (fun u : ℝ ↦ Real.exp (3 * u / 2) * σ (Real.exp u)) (Set.Iic uMin)) :
    kalnajsHoleError σ uMin 0 =
      (((∫ u in Set.Iic uMin, Real.exp (3 * u / 2) * σ (Real.exp u)) : ℝ) : ℂ) := by
  rw [kalnajsHoleError_apply, show (fun u : ℝ ↦
      (Real.exp (3 * u / 2) * σ (Real.exp u) : ℂ) * Complex.exp (-Complex.I * (0 : ℝ) * u)) =
      fun u : ℝ ↦ Complex.ofRealCLM (Real.exp (3 * u / 2) * σ (Real.exp u)) by
        ext u; simp [Complex.ofRealCLM_apply],
    Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply]

/-- Exact $\alpha = 0$ inner-hole truncation error for constant density $\sigma = c$. -/
theorem kalnajsHoleError_const_zero (c uMin : ℝ) :
    kalnajsHoleError (fun _ ↦ c) uMin 0 =
      (((2 / 3 : ℝ) * c * Real.exp (3 * uMin / 2) : ℝ) : ℂ) ∧
      (kalnajsHoleError (fun _ ↦ c) uMin 0).re = (2 / 3 : ℝ) * c * Real.exp (3 * uMin / 2) := by
  have heq : kalnajsHoleError (fun _ ↦ c) uMin 0 =
      (((2 / 3 : ℝ) * c * Real.exp (3 * uMin / 2) : ℝ) : ℂ) := by
    rw [kalnajsHoleError_zero_eq (σ := fun _ ↦ c)
      ((integrableOn_exp_three_halves_Iic uMin).mul_const c),
      integral_mul_const, integral_exp_three_halves_Iic]; push_cast; ring
  exact ⟨heq, by rw [heq, Complex.ofReal_re]⟩

/-- For $c > 0$, `(kalnajsHoleError (fun _ ↦ c) uMin 0).re` is strictly positive. -/
theorem kalnajsHoleError_const_zero_re_pos {c : ℝ} (hc : 0 < c) (uMin : ℝ) :
    0 < (kalnajsHoleError (fun _ ↦ c) uMin 0).re := by
  rw [(kalnajsHoleError_const_zero c uMin).2]; positivity

/-- Lower bound on `(kalnajsHoleError σ uMin 0).re` if $\sigma \ge c$ on $(0, e^{u_{\min}}]$. -/
theorem le_kalnajsHoleError_zero_re {σ : ℝ → ℝ} (hmeas : Measurable σ) {uMin c M : ℝ}
    (hbdd : ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp uMin), |σ r| ≤ M)
    (hlow : ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp uMin), c ≤ σ r) :
    (2 / 3 : ℝ) * c * Real.exp (3 * uMin / 2) ≤ (kalnajsHoleError σ uMin 0).re := by
  have hint_c := (integrableOn_exp_three_halves_Iic uMin).const_mul c
  have hint_σ : IntegrableOn (fun u : ℝ ↦ Real.exp (3 * u / 2) * σ (Real.exp u))
      (Set.Iic uMin) := by
    convert (integrableOn_kalnajs_Iic hmeas hbdd 0).re using 1; ext u
    simp only [RCLike.re_to_complex, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [kalnajsHoleError_zero_eq hint_σ, Complex.ofReal_re]
  have hle := setIntegral_mono_on hint_c hint_σ measurableSet_Iic fun u hu ↦ by
    linarith [mul_le_mul_of_nonneg_left
      (hlow _ ⟨Real.exp_pos u, Real.exp_le_exp.mpr hu⟩) (Real.exp_pos (3 * u / 2)).le]
  rw [integral_const_mul, integral_exp_three_halves_Iic] at hle; linarith

/-- For continuous $\sigma$ with $\sigma(0) > 0$, sufficiently negative $u_{\min}$ give positive
inner-hole truncation error at $\alpha = 0$. -/
theorem exists_kalnajsHoleError_zero_re_pos_of_continuous {σ : ℝ → ℝ} (hcont : Continuous σ)
    (h0 : 0 < σ 0) :
    ∃ u₀ ≤ (0 : ℝ), ∀ uMin ≤ u₀,
      (1 / 3 : ℝ) * σ 0 * Real.exp (3 * uMin / 2) ≤ (kalnajsHoleError σ uMin 0).re ∧
        0 < (kalnajsHoleError σ uMin 0).re := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (Ici_mem_nhds (half_lt_self h0)))
  have hr₀ : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) one_pos
  refine ⟨Real.log (min (δ / 2) 1), Real.log_nonpos hr₀.le (min_le_right _ _), fun uMin hu ↦ ?_⟩
  have hexp : Real.exp uMin ≤ min (δ / 2) 1 := Real.exp_log hr₀ ▸ Real.exp_le_exp.mpr hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := σ) (s := Set.Icc (0 : ℝ) (Real.exp uMin)) hcont.continuousOn
  have hbdd : ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp uMin), |σ r| ≤ M := fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using hM r ⟨hr.1.le, hr.2⟩
  have hlow : ∀ r ∈ Set.Ioc (0 : ℝ) (Real.exp uMin), σ 0 / 2 ≤ σ r := fun r hr ↦
    hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
           linarith [hr.2.trans hexp, min_le_left (δ / 2) 1])
  have hle' : (1 / 3 : ℝ) * σ 0 * Real.exp (3 * uMin / 2) ≤ (kalnajsHoleError σ uMin 0).re := by
    linarith [le_kalnajsHoleError_zero_re hcont.measurable hbdd hlow]
  exact ⟨hle', lt_of_lt_of_le (by positivity) hle'⟩

end KalnajsMethod

/-! ### Softening-Parameter Direct/FFT Method and Binney–Tremaine Log-Polar Kernel -/

section SofteningAndBinneyTremaine

/-- Plummer-softened 2D gravitational potential kernel $-G / \sqrt{\varepsilon^2 + dx^2 + dy^2}$. -/
noncomputable def softenedKernel2D (G ε dx dy : ℝ) : ℝ := -G / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2)
theorem softenedKernel2D_def :
    softenedKernel2D = fun G ε dx dy ↦ -G / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) := by rfl
@[simp, grind =] theorem softenedKernel2D_apply (G ε dx dy : ℝ) :
    softenedKernel2D G ε dx dy = -G / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) := by rfl

/-- Whenever $\varepsilon \neq 0$, `softenedKernel2D` is $C^\infty$ smooth on $\mathbb{R}^2$. -/
theorem contDiff_softenedKernel2D (G : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ softenedKernel2D G ε p.1 p.2) := by
  have hpos : ∀ p : ℝ × ℝ, 0 < ε ^ 2 + p.1 ^ 2 + p.2 ^ 2 := fun p ↦ by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε; positivity
  exact contDiff_const.div
    (((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).sqrt fun p ↦ (hpos p).ne')
    fun p ↦ (Real.sqrt_pos.mpr (hpos p)).ne'

/-- Cell-center evaluation of `softenedKernel2D` depends only on the lag $(i - i', j - j')$. -/
theorem softenedKernel2D_center_eq_lag (g : CartesianGrid) (G ε : ℝ) (i j i' j' : Fin g.numZones) :
    softenedKernel2D G ε (g.centerX i' - g.centerX i) (g.centerY j' - g.centerY j) =
      softenedKernel2D G ε ((((i.val : ℤ) - i'.val : ℤ) : ℝ) * g.dx)
        ((((j.val : ℤ) - j'.val : ℤ) : ℝ) * g.dx) := by
  rw [CartesianGrid.centerY_apply, CartesianGrid.centerY_apply, g.centerX_sub_centerX i' i,
    g.centerX_sub_centerX j' j, softenedKernel2D_apply, softenedKernel2D_apply]
  congr 2; push_cast; ring

/-- Cell pairs with equal integer index lags share identical softened kernel values. -/
theorem softenedKernel2D_center_congr (g : CartesianGrid) (G ε : ℝ)
    {i₁ j₁ i₁' j₁' i₂ j₂ i₂' j₂' : Fin g.numZones}
    (hi : (i₁.val : ℤ) - i₁'.val = (i₂.val : ℤ) - i₂'.val)
    (hj : (j₁.val : ℤ) - j₁'.val = (j₂.val : ℤ) - j₂'.val) :
    softenedKernel2D G ε (g.centerX i₁' - g.centerX i₁) (g.centerY j₁' - g.centerY j₁) =
      softenedKernel2D G ε (g.centerX i₂' - g.centerX i₂) (g.centerY j₂' - g.centerY j₂) := by
  rw [softenedKernel2D_center_eq_lag, softenedKernel2D_center_eq_lag, hi, hj]

private lemma inv_sqrt_sub_inv_sqrt_softened {ε dx dy : ℝ} (hpos : 0 < dx ^ 2 + dy ^ 2) :
    1 / Real.sqrt (dx ^ 2 + dy ^ 2) - 1 / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) =
      ε ^ 2 / (Real.sqrt (dx ^ 2 + dy ^ 2) * Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) *
        (Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) + Real.sqrt (dx ^ 2 + dy ^ 2))) := by
  set r := Real.sqrt (dx ^ 2 + dy ^ 2); set S := Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith [sq_nonneg ε])
  have hr2 := Real.sq_sqrt hpos.le; have hS2 : S ^ 2 = _ := Real.sq_sqrt (by positivity)
  have h1 : r ≠ 0 := hr.ne'; have h2 : S ≠ 0 := hS.ne'; have h3 : S + r ≠ 0 := by linarith
  field_simp; nlinarith

/-- Normalized pointwise softening discrepancy is strictly positive for $\varepsilon > 0$. -/
theorem softenedKernel2D_sub_exact_div_pos {G ε dx dy : ℝ} (hG : G ≠ 0) (hε : 0 < ε)
    (hpos : 0 < dx ^ 2 + dy ^ 2) :
    0 < (softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy)) / G := by
  have heq : (softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy)) / G =
      1 / Real.sqrt (dx ^ 2 + dy ^ 2) - 1 / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) := by
    rw [softenedKernel2D_apply, newtonianKernel2D_apply]; field_simp [hG]; ring
  rw [heq, inv_sqrt_sub_inv_sqrt_softened hpos]
  have hr := Real.sqrt_pos.mpr hpos
  have hS : 0 < Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity

/-- Exact modulus of the pointwise softening discrepancy at nonzero separation. -/
theorem abs_softenedKernel2D_sub_exact (G ε : ℝ) {dx dy : ℝ} (hpos : 0 < dx ^ 2 + dy ^ 2) :
    |softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy)| =
      |G| * (1 / Real.sqrt (dx ^ 2 + dy ^ 2) - 1 / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2)) := by
  have hsub : softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy) =
      G * (1 / Real.sqrt (dx ^ 2 + dy ^ 2) - 1 / Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2)) := by
    rw [softenedKernel2D_apply, newtonianKernel2D_apply]; ring
  rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))))]

/-- Off $(0, 0)$ for $G \neq 0$, $\varepsilon > 0$: `softenedKernel2D ≠ -G * newtonianKernel2D`. -/
theorem softenedKernel2D_ne_exact {G ε dx dy : ℝ} (hG : G ≠ 0) (hε : 0 < ε)
    (hpos : 0 < dx ^ 2 + dy ^ 2) : softenedKernel2D G ε dx dy ≠ -G * newtonianKernel2D dx dy := by
  intro heq; have h := softenedKernel2D_sub_exact_div_pos hG hε hpos
  rw [heq, sub_self, zero_div] at h; exact lt_irrefl 0 h

/-- Two-sided rationalized bounds on the pointwise softening discrepancy off $(0, 0)$. -/
theorem abs_softenedKernel2D_sub_exact_bounds (G ε : ℝ) {dx dy : ℝ} (hpos : 0 < dx ^ 2 + dy ^ 2) :
    |G| * ε ^ 2 / (2 * Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2) ^ 3) ≤
        |softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy)| ∧
      |softenedKernel2D G ε dx dy - (-G * newtonianKernel2D dx dy)| ≤
        |G| * ε ^ 2 / (2 * Real.sqrt (dx ^ 2 + dy ^ 2) ^ 3) := by
  rw [abs_softenedKernel2D_sub_exact G ε hpos, inv_sqrt_sub_inv_sqrt_softened hpos, mul_div_assoc']
  set r := Real.sqrt (dx ^ 2 + dy ^ 2); set S := Real.sqrt (ε ^ 2 + dx ^ 2 + dy ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrS : r ≤ S := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hS : 0 < S := lt_of_lt_of_le hr hrS
  constructor <;> refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  · linarith [mul_le_mul_of_nonneg_right (by nlinarith : r * (S + r) ≤ 2 * S ^ 2) hS.le]
  · linarith [mul_le_mul_of_nonneg_left (by nlinarith : 2 * r ^ 2 ≤ S * (S + r)) hr.le]

/-- Integrated center potential bias of `softenedKernel2D` on a uniform disk of radius $R$. -/
noncomputable def softenedDiskCenterBias (G σ₀ R ε : ℝ) : ℝ := ∫ r in (0 : ℝ)..R,
    2 * Real.pi * σ₀ * r * (softenedKernel2D G ε r 0 - (-G * newtonianKernel2D r 0))
theorem softenedDiskCenterBias_def (G σ₀ R : ℝ) : softenedDiskCenterBias G σ₀ R =
    fun ε ↦ ∫ r in 0..R,
      2 * Real.pi * σ₀ * r * (softenedKernel2D G ε r 0 - (-G * newtonianKernel2D r 0)) := by rfl
@[simp, grind =] theorem softenedDiskCenterBias_apply (G σ₀ R ε : ℝ) :
    softenedDiskCenterBias G σ₀ R ε = ∫ r in 0..R,
      2 * Real.pi * σ₀ * r * (softenedKernel2D G ε r 0 - (-G * newtonianKernel2D r 0)) := by rfl

/-- Exact radial softening integral $\int_0^R 2\pi r (1/r - 1/\sqrt{\varepsilon^2 + r^2})\,dr$. -/
theorem integral_radial_softening_diff {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 / r - 1 / Real.sqrt (ε ^ 2 + r ^ 2)) =
      2 * Real.pi * (R + ε - Real.sqrt (R ^ 2 + ε ^ 2)) := by
  have hcongr : ∫ r in (0 : ℝ)..R, 2 * Real.pi * r * (1 / r - 1 / Real.sqrt (ε ^ 2 + r ^ 2)) =
      ∫ r in (0 : ℝ)..R, 2 * Real.pi * (1 - r / Real.sqrt (ε ^ 2 + r ^ 2)) := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by have := hr.1.ne'; field_simp
  let F : ℝ → ℝ := fun r ↦ 2 * Real.pi * (r - Real.sqrt (ε ^ 2 + r ^ 2))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (2 * Real.pi * (1 - r / Real.sqrt (ε ^ 2 + r ^ 2))) r := fun r _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t ^ 2) (2 * r) r := by
      convert (hasDerivAt_const r (ε ^ 2)).add ((hasDerivAt_id' r).pow 2) using 1; ring
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (ε ^ 2 + t ^ 2))
        (r / Real.sqrt (ε ^ 2 + r ^ 2)) r := by
      convert hsq.sqrt (by positivity : (ε ^ 2 + r ^ 2) ≠ 0) using 1; ring
    exact ((hasDerivAt_id' r).sub hsqrt).const_mul (2 * Real.pi)
  have hcont : Continuous (fun r : ℝ ↦ 2 * Real.pi * (1 - r / Real.sqrt (ε ^ 2 + r ^ 2))) :=
    continuous_const.mul (continuous_const.sub (continuous_id.div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      fun r ↦ (Real.sqrt_pos.mpr (by positivity)).ne'))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hε.le,
    show ε ^ 2 + R ^ 2 = R ^ 2 + ε ^ 2 by ring]; ring

/-- Closed-form `softenedDiskCenterBias` for $R \ge 0$ and $\varepsilon > 0$. -/
theorem softenedDiskCenterBias_eq (G σ₀ : ℝ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    softenedDiskCenterBias G σ₀ R ε =
      2 * Real.pi * σ₀ * G * (R + ε - Real.sqrt (R ^ 2 + ε ^ 2)) := by
  rw [softenedDiskCenterBias_apply, intervalIntegral.integral_of_le hR]
  have hcongr : ∫ r in Set.Ioc (0 : ℝ) R,
      2 * Real.pi * σ₀ * r * (softenedKernel2D G ε r 0 - (-G * newtonianKernel2D r 0)) =
      ∫ r in Set.Ioc (0 : ℝ) R,
        (σ₀ * G) * (2 * Real.pi * r * (1 / r - 1 / Real.sqrt (ε ^ 2 + r ^ 2))) :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      rw [softenedKernel2D_apply, newtonianKernel2D_apply, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, add_zero, Real.sqrt_sq hr.1.le]; ring
  rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hR,
    integral_radial_softening_diff hR hε]; ring

private lemma add_sub_sqrt_sq_add_sq {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    R + ε - Real.sqrt (R ^ 2 + ε ^ 2) = 2 * R * ε / (R + ε + Real.sqrt (R ^ 2 + ε ^ 2)) := by
  have hden : 0 < R + ε + Real.sqrt (R ^ 2 + ε ^ 2) := by positivity
  have hsq : Real.sqrt (R ^ 2 + ε ^ 2) ^ 2 = R ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hne : R + ε + Real.sqrt (R ^ 2 + ε ^ 2) ≠ 0 := hden.ne'
  field_simp [hne]; nlinarith

/-- As $\varepsilon \to 0^+$ ($R > 0$), `softenedDiskCenterBias / ε` tends to $2\pi \sigma_0 G$. -/
theorem tendsto_softenedDiskCenterBias_div (G σ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun ε ↦ softenedDiskCenterBias G σ₀ R ε / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * Real.pi * σ₀ * G)) := by
  let g : ℝ → ℝ := fun ε ↦ 2 * Real.pi * σ₀ * G * (2 * R / (R + ε + Real.sqrt (R ^ 2 + ε ^ 2)))
  have hg_cont : ContinuousAt g 0 := continuousAt_const.mul <| continuousAt_const.div
    ((continuousAt_const.add continuousAt_id).add
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.pow 2))))
    (by simp only [add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_sq hR.le]; linarith)
  have hg0 : g 0 = 2 * Real.pi * σ₀ * G := by
    simp only [g, add_zero, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_sq hR.le]
    rw [show R + R = 2 * R by ring, div_self (by linarith : 2 * R ≠ 0), mul_one]
  refine (hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [softenedDiskCenterBias_eq G σ₀ hR.le hε, add_sub_sqrt_sq_add_sq hR hε.le]
  simp only [g]; field_simp [hε.ne']

/-- Choosing $\varepsilon = \Delta x$ (`g.dx ≤ R`) yields an explicit $\Theta(\Delta x)$ bias. -/
theorem softenedDiskCenterBias_dx_bounds (g : CartesianGrid) {G σ₀ R : ℝ}
    (hG : 0 < G) (hσ : 0 < σ₀) (hR : g.dx ≤ R) :
    Real.pi * σ₀ * G * g.dx ≤ softenedDiskCenterBias G σ₀ R g.dx ∧
      softenedDiskCenterBias G σ₀ R g.dx ≤ 2 * Real.pi * σ₀ * G * g.dx := by
  have hdx : 0 < g.dx := g.dx_pos; have hR_pos : 0 < R := lt_of_lt_of_le hdx hR
  rw [softenedDiskCenterBias_eq G σ₀ hR_pos.le hdx, add_sub_sqrt_sq_add_sq hR_pos hdx.le]
  have hle : Real.sqrt (R ^ 2 + g.dx ^ 2) ≤ R + g.dx := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ R + g.dx)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hge : R ≤ Real.sqrt (R ^ 2 + g.dx ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg g.dx])
  have hden : 0 < R + g.dx + Real.sqrt (R ^ 2 + g.dx ^ 2) := by positivity
  have hfac : 0 < 2 * Real.pi * σ₀ * G := by positivity
  have h1 : g.dx / 2 ≤ 2 * R * g.dx / (R + g.dx + Real.sqrt (R ^ 2 + g.dx ^ 2)) := by
    rw [le_div_iff₀ hden]; nlinarith
  have h2 : 2 * R * g.dx / (R + g.dx + Real.sqrt (R ^ 2 + g.dx ^ 2)) ≤ g.dx := by
    rw [div_le_iff₀ hden]; nlinarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 hfac.le],
    by nlinarith [mul_le_mul_of_nonneg_left h2 hfac.le]⟩

/-- Binney–Tremaine log-polar kernel $-G / \sqrt{2(\cosh(u' - u) - \cos(\theta' - \theta))}$. -/
noncomputable def binneyTremaineKernel (G u' u θ' θ : ℝ) : ℝ :=
  -G / Real.sqrt (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ)))
theorem binneyTremaineKernel_def : binneyTremaineKernel = fun G u' u θ' θ ↦
    -G / Real.sqrt (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ))) := by rfl
@[simp, grind =] theorem binneyTremaineKernel_apply (G u' u θ' θ : ℝ) :
    binneyTremaineKernel G u' u θ' θ =
      -G / Real.sqrt (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ))) := by rfl

/-- Nonnegativity of $\cosh(u' - u) - \cos(\theta' - \theta)$ and sign of `binneyTremaineKernel`. -/
theorem cosh_sub_cos_nonneg (u' u θ' θ : ℝ) :
    0 ≤ Real.cosh (u' - u) - Real.cos (θ' - θ) ∧
      (∀ G : ℝ, 0 ≤ G → binneyTremaineKernel G u' u θ' θ ≤ 0) :=
  ⟨by linarith [Real.one_le_cosh (u' - u), Real.cos_le_one (θ' - θ)], fun G hG ↦ by
    rw [binneyTremaineKernel_apply]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hG) (Real.sqrt_nonneg _)⟩

/-- Exact logarithmic-polar distance identity for $r' = e^{u'}$ and $r = e^u$. -/
theorem sqrt_polar_dist_exp_eq_cosh_sub_cos (u' u θ' θ : ℝ) :
    Real.sqrt (Real.exp (2 * u') - 2 * Real.exp u' * Real.exp u * Real.cos (θ' - θ) +
      Real.exp (2 * u)) =
      Real.exp ((u' + u) / 2) * Real.sqrt (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ))) := by
  have hsq : Real.exp ((u' + u) / 2) ^ 2 = Real.exp (u' + u) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h1 : Real.exp (u' + u) * Real.exp (u' - u) = Real.exp (2 * u') := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (u' + u) * Real.exp (-(u' - u)) = Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (u' + u) = Real.exp u' * Real.exp u := Real.exp_add u' u
  have hrad : Real.exp (2 * u') - 2 * Real.exp u' * Real.exp u * Real.cos (θ' - θ) +
      Real.exp (2 * u) =
      Real.exp ((u' + u) / 2) ^ 2 * (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ))) := by
    rw [hsq, Real.cosh_eq, ← h1, ← h2, mul_assoc 2 (Real.exp u') (Real.exp u), ← h3]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Reduced logarithmic-polar potential identity relating `polarNewtonianKernel` and
`binneyTremaineKernel`. -/
theorem reducedPotential_polarNewtonianKernel_eq_binneyTremaine (G u' u θ' θ : ℝ) :
    Real.exp (u / 2) *
      (-G * polarNewtonianKernel (Real.exp u') (Real.exp u) θ' θ 0 * Real.exp (2 * u')) =
      binneyTremaineKernel G u' u θ' θ * Real.exp (3 * u' / 2) := by
  rw [polarNewtonianKernel_apply, binneyTremaineKernel_apply, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, show Real.exp u' ^ 2 = Real.exp (2 * u') by rw [sq, ← Real.exp_add]; ring_nf,
    show Real.exp u ^ 2 = Real.exp (2 * u) by rw [sq, ← Real.exp_add]; ring_nf,
    sqrt_polar_dist_exp_eq_cosh_sub_cos, mul_inv, ← Real.exp_neg]
  have hexp : Real.exp (u / 2) * (Real.exp (-((u' + u) / 2)) * Real.exp (2 * u')) =
      Real.exp (3 * u' / 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [← hexp, div_eq_mul_inv]; ring

/-- Diagonal singularity: $\cosh(u' - u) - \cos(\theta' - \theta) = 0$ iff $u' = u$ and
$\theta' - \theta \in 2\pi \mathbb{Z}$. -/
theorem cosh_sub_cos_eq_zero_iff (u' u θ' θ : ℝ) :
    Real.cosh (u' - u) - Real.cos (θ' - θ) = 0 ↔
      u' = u ∧ ∃ k : ℤ, θ' - θ = 2 * Real.pi * k := by
  have hboth : Real.cosh (u' - u) - Real.cos (θ' - θ) = 0 ↔
      Real.cosh (u' - u) = 1 ∧ Real.cos (θ' - θ) = 1 :=
    ⟨fun h ↦ ⟨by linarith [Real.one_le_cosh (u' - u), Real.cos_le_one (θ' - θ)],
      by linarith [Real.one_le_cosh (u' - u), Real.cos_le_one (θ' - θ)]⟩, fun ⟨a, b⟩ ↦ by linarith⟩
  have hcosh1 : Real.cosh (u' - u) = 1 ↔ u' = u :=
    ⟨fun hc ↦ by by_contra hne; linarith [Real.one_lt_cosh.mpr (sub_ne_zero.mpr hne)],
      by rintro rfl; simp⟩
  rw [hboth, hcosh1, Real.cos_eq_one_iff]
  exact and_congr_right' ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- On $\theta', \theta \in [0, 2\pi)$, the denominator of `binneyTremaineKernel` vanishes iff
$(u', \theta') = (u, \theta)$. -/
theorem binneyTremaine_denom_eq_zero_iff_on_Ico (u' u : ℝ) {θ' θ : ℝ}
    (hθ' : θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hθ : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Real.sqrt (2 * (Real.cosh (u' - u) - Real.cos (θ' - θ))) = 0 ↔ u' = u ∧ θ' = θ := by
  rw [Real.sqrt_eq_zero (by linarith [(cosh_sub_cos_nonneg u' u θ' θ).1]),
    mul_eq_zero_iff_left (by norm_num : (2 : ℝ) ≠ 0), cosh_sub_cos_eq_zero_iff]
  refine and_congr_right' ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [Real.pi_pos, hθ'.1, hθ.2] : (-1 : ℝ) < k)
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast (by nlinarith [Real.pi_pos, hθ'.2, hθ.1] : (k : ℝ) < 1)
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using hk

end SofteningAndBinneyTremaine

end Papers.arxiv_1210_1912

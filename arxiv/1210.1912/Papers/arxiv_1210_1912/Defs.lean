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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Newtonian Kernels, Principal-Value Thin-Disk Forces, and Uniform Cartesian Grids

Core analytical definitions, kernel derivatives, Cauchy principal-value thin-disk forces,
Poisson normalization witness, and uniform Cartesian grid geometry for C. C. Yen, R. E. Taam,
K. H. C. Yeh, and K. C. Jea, "Self-gravitational force calculation of infinitesimally thin gaseous
disks" (`arXiv:1210.1912v1`).

## Main declarations & source correspondence

* **Section 1 (`\label{DPG}`, `\label{IPG}`, lines 110–144)**: `newtonianKernel3D`,
  `laplacian3D`, `unitBallPotential`, `laplacian3D_unitBallPotential`,
  `laplacian3D_four_pi_mul_unitBallPotential`, `laplacian3D_four_pi_mul_unitBallPotential_ne`.
* **Section 3 (`\label{xforce}`, `\label{yforce}`, lines 259–279)**:
  `newtonianKernel2D`, `newtonianKernel3D_zero`, `thinDiskPotential`,
  `hasDerivAt_newtonianKernel3D_sub_x`, `hasDerivAt_newtonianKernel3D_sub_y`,
  `hasDerivAt_neg_newtonianKernel3D_sub_x`, `hasDerivAt_neg_newtonianKernel3D_sub_y`,
  `neg_deriv_neg_newtonianKernel3D_sub_x`, `neg_deriv_neg_newtonianKernel3D_sub_y`, `forceXKernel`,
  `forceYKernel`, `thinDiskForceXExcised`, `thinDiskForceYExcised`, `HasThinDiskForceXPV`,
  `HasThinDiskForceYPV`, `thinDiskForceXPV`, `thinDiskForceYPV`,
  `integral_forceXKernel_excised_square_eq_zero`, `integral_forceYKernel_excised_square_eq_zero`.
* **Section 3 (`\label{sigmaapro}`, lines 284–314)**: `CartesianGrid`, `CartesianGrid.dx`,
  `CartesianGrid.edgeX`, `CartesianGrid.edgeY`, `CartesianGrid.centerX`, `CartesianGrid.centerY`,
  `CartesianGrid.domain`, `CartesianGrid.cellBox`, `CartesianGrid.cellBoxHalfOpen`,
  `CartesianGrid.iUnion_cellBox_eq_domain`, `CartesianGrid.pairwiseDisjoint_cellBoxHalfOpen`,
  `CartesianGrid.integral_domain_eq_sum_cellBox`,
  `CartesianGrid.integral_domain_diff_self_eq_sum`, `CartesianGrid.sq_dist_le_of_mem_cellBox`,
  `CartesianGrid.dist_ge_half_dx_of_mem_cellBox_ne`, `CartesianGrid.sq_dist_le_of_mem_domain`,
  `linearDensityApprox`, `CartesianGrid.example1`.
* **Section 4 (`\label{rforce}`, `\label{thetaforce}`, lines 435–458)**:
  `polarNewtonianKernel`, `newtonianKernel3D_polar`, `hasDerivAt_polarNewtonianKernel_r`,
  `hasDerivAt_polarNewtonianKernel_theta`, `neg_deriv_neg_polarNewtonianKernel_r`,
  `neg_deriv_neg_polarNewtonianKernel_theta`.

## Formalization notes

* Section 1 (`\label{IPG}`, line 142): $\Phi = -\iiint \mathcal{K}\, f$ omits $1/(4\pi)$ when
  $f = 4\pi G \rho$ (unlike line 135); Section 3 (line 260) uses $\Phi = -\iiint \mathcal{K}\, \rho$
  for $G = 1$. Exact `unitBallPotential` has $\Delta \Phi = 4\pi$ (`laplacian3D_unitBallPotential`),
  whereas scaling by $4\pi$ yields $\Delta(4\pi\Phi) = 16\pi^2 \neq 4\pi$
  (`laplacian3D_four_pi_mul_unitBallPotential_ne`).
* Section 3 (`\label{xforce}`–`\label{yforce}`, lines 269–278) & Section 4 (`\label{rforce}`,
  `\label{thetaforce}`, lines 447–458): $\partial_x (-\mathcal{K}) = -(\bar x - x)/r^3$
  (`hasDerivAt_neg_newtonianKernel3D_sub_x`), while the force $-\partial_x \Phi$ uses
  $-\partial_x(-\mathcal{K}) = +(\bar x - x)/r^3$ (`neg_deriv_neg_newtonianKernel3D_sub_x`,
  `forceXKernel`, `forceYKernel`). Identically in polar coordinates, lines 447–458 equate
  $\partial_r \Phi$ and $\frac{1}{r}\partial_\theta \Phi$ to integrals of $+\partial_r\mathcal{K}$
  and $+\frac{1}{r}\partial_\theta\mathcal{K}$ (dropping $-$ from $\Phi = -\iiint \mathcal{K}\rho$),
  whereas the attractive forces $-\partial_r \Phi$ and $-\frac{1}{r}\partial_\theta \Phi$ use
  $-\partial_r(-\mathcal{K}) = -(r - \bar r\cos(\bar\theta-\theta))/\mathrm{dist}^3$
  (`neg_deriv_neg_polarNewtonianKernel_r`) and $-\frac{1}{r}\partial_\theta(-\mathcal{K}) =
  \bar r\sin(\bar\theta-\theta)/\mathrm{dist}^3$ (`neg_deriv_neg_polarNewtonianKernel_theta`).
-/

public section

open scoped BigOperators
open MeasureTheory

namespace Papers.arxiv_1210_1912

/-! ### Newtonian Fundamental Kernels and Exact Derivatives -/

section NewtonianKernels

/-- Three-dimensional Newtonian kernel $\mathcal{K}(x, y, z) = (x^2 + y^2 + z^2)^{-1/2}$. -/
noncomputable def newtonianKernel3D (x y z : ℝ) : ℝ := (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹
theorem newtonianKernel3D_def :
    newtonianKernel3D = fun x y z ↦ (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem newtonianKernel3D_apply (x y z : ℝ) :
    newtonianKernel3D x y z = (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2))⁻¹ := by rfl

/-- Two-dimensional Newtonian kernel $\mathcal{K}(x, y, 0) = (x^2 + y^2)^{-1/2}$. -/
noncomputable def newtonianKernel2D (x y : ℝ) : ℝ := (Real.sqrt (x ^ 2 + y ^ 2))⁻¹
theorem newtonianKernel2D_def :
    newtonianKernel2D = fun x y ↦ (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem newtonianKernel2D_apply (x y : ℝ) :
    newtonianKernel2D x y = (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ := by rfl

/-- Restricting `newtonianKernel3D` to $z = 0$ yields
`newtonianKernel2D`. -/
theorem newtonianKernel3D_zero (x y : ℝ) :
    newtonianKernel3D x y 0 = newtonianKernel2D x y := by
  simp only [newtonianKernel3D_apply, newtonianKernel2D_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]

/-- Gravitational potential of an infinitesimally thin disk with surface density $\sigma$ and
constant $G$: $\Phi(x,y,0) = -G \iint \mathcal{K}(\bar x - x, \bar y - y, 0)\sigma$. -/
noncomputable def thinDiskPotential (G : ℝ) (σ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  -G * ∫ p : ℝ × ℝ, newtonianKernel2D (p.1 - x) (p.2 - y) * σ p
theorem thinDiskPotential_def (G : ℝ) (σ : ℝ × ℝ → ℝ) : thinDiskPotential G σ =
    fun x y ↦ -G * ∫ p : ℝ × ℝ, newtonianKernel2D (p.1 - x) (p.2 - y) * σ p := by rfl
@[simp, grind =] theorem thinDiskPotential_apply (G : ℝ) (σ : ℝ × ℝ → ℝ) (x y : ℝ) :
    thinDiskPotential G σ x y =
      -G * ∫ p : ℝ × ℝ, newtonianKernel2D (p.1 - x) (p.2 - y) * σ p := by rfl

private lemma hasDerivAt_inv_sqrt {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hpos : 0 < g x) :
    HasDerivAt (fun t ↦ (Real.sqrt (g t))⁻¹) (-(g' / 2) / (g x) ^ ((3 : ℝ) / 2)) x := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (g t)) (g' / (2 * Real.sqrt (g x))) x := by
    convert (Real.hasDerivAt_sqrt hpos.ne').comp x hg using 1
    · ext t; rfl
    · ring
  have hsqrt_pos : 0 < Real.sqrt (g x) := Real.sqrt_pos.mpr hpos
  convert hsqrt.inv hsqrt_pos.ne' using 1
  have hrpow : (g x) ^ ((3 : ℝ) / 2) = g x * Real.sqrt (g x) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow, Real.sq_sqrt hpos.le]
  have hne : g x ≠ 0 := hpos.ne'; have hne2 : Real.sqrt (g x) ≠ 0 := hsqrt_pos.ne'; field_simp

private lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
  convert (hasDerivAt_const x c).sub (hasDerivAt_id' x) using 1; ring

/-- Exact $x$-derivative of the shifted 2D Newtonian kernel: for $(x'-x)^2+(y'-y)^2 \neq 0$,
$\partial_x \mathcal{K}(x'-x, y'-y, 0) = (x'-x) / ((x'-x)^2 + (y'-y)^2)^{3/2}$. -/
theorem hasDerivAt_newtonianKernel3D_sub_x {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ newtonianKernel3D (x' - t) (y' - y) 0)
      ((x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2)) x := by
  have hpos : 0 < (x' - x) ^ 2 + (y' - y) ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  have hg : HasDerivAt (fun t ↦ (x' - t) ^ 2 + (y' - y) ^ 2) (-2 * (x' - x)) x := by
    convert ((hasDerivAt_const_sub_id x' x).pow 2).add_const ((y' - y) ^ 2) using 1; ring
  convert hasDerivAt_inv_sqrt hg hpos using 1
  · ext t; simp only [newtonianKernel3D_zero, newtonianKernel2D_apply]
  · ring

/-- Exact $y$-derivative of the shifted 2D Newtonian kernel: for $(x'-x)^2+(y'-y)^2 \neq 0$,
$\partial_y \mathcal{K}(x'-x, y'-y, 0) = (y'-y) / ((x'-x)^2 + (y'-y)^2)^{3/2}$. -/
theorem hasDerivAt_newtonianKernel3D_sub_y {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ newtonianKernel3D (x' - x) (y' - t) 0)
      ((y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2)) y := by
  have hpos : 0 < (x' - x) ^ 2 + (y' - y) ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  have hg : HasDerivAt (fun t ↦ (x' - x) ^ 2 + (y' - t) ^ 2) (-2 * (y' - y)) y := by
    convert (hasDerivAt_const y ((x' - x) ^ 2)).add ((hasDerivAt_const_sub_id y' y).pow 2) using 1
    ring
  convert hasDerivAt_inv_sqrt hg hpos using 1
  · ext t; simp only [newtonianKernel3D_zero, newtonianKernel2D_apply]
  · ring

/-- Exact $x$-derivative of $-\mathcal{K}(x'-x, y'-y, 0)$ equals $-(x'-x)/r^3$. -/
theorem hasDerivAt_neg_newtonianKernel3D_sub_x {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ -newtonianKernel3D (x' - t) (y' - y) 0)
      (-((x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2))) x :=
  (hasDerivAt_newtonianKernel3D_sub_x h).neg

/-- Exact $y$-derivative of $-\mathcal{K}(x'-x, y'-y, 0)$ equals $-(y'-y)/r^3$. -/
theorem hasDerivAt_neg_newtonianKernel3D_sub_y {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ -newtonianKernel3D (x' - x) (y' - t) 0)
      (-((y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2))) y :=
  (hasDerivAt_newtonianKernel3D_sub_y h).neg

/-- Negated $x$-derivative $-\partial_x(-\mathcal{K}(x'-x, y'-y, 0)) = +(x'-x)/r^3$. -/
theorem neg_deriv_neg_newtonianKernel3D_sub_x {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    -deriv (fun t ↦ -newtonianKernel3D (x' - t) (y' - y) 0) x =
      (x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [(hasDerivAt_neg_newtonianKernel3D_sub_x h).deriv, neg_neg]

/-- Negated $y$-derivative $-\partial_y(-\mathcal{K}(x'-x, y'-y, 0)) = +(y'-y)/r^3$. -/
theorem neg_deriv_neg_newtonianKernel3D_sub_y {x y x' y' : ℝ}
    (h : (x' - x) ^ 2 + (y' - y) ^ 2 ≠ 0) :
    -deriv (fun t ↦ -newtonianKernel3D (x' - x) (y' - t) 0) y =
      (y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [(hasDerivAt_neg_newtonianKernel3D_sub_y h).deriv, neg_neg]

/-- Newtonian kernel in cylindrical/polar coordinates:
$\mathcal{K}(r', r, \theta', \theta, z) =
(r'^2 - 2 r' r \cos(\theta' - \theta) + r^2 + z^2)^{-1/2}$. -/
noncomputable def polarNewtonianKernel (r' r θ' θ z : ℝ) : ℝ :=
  (Real.sqrt (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2))⁻¹
theorem polarNewtonianKernel_def : polarNewtonianKernel = fun r' r θ' θ z ↦
    (Real.sqrt (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem polarNewtonianKernel_apply (r' r θ' θ z : ℝ) :
    polarNewtonianKernel r' r θ' θ z =
      (Real.sqrt (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2))⁻¹ := by rfl

private lemma polar_dist_sq_eq (r' r θ' θ z : ℝ) :
    (r' * Real.cos θ' - r * Real.cos θ) ^ 2 + (r' * Real.sin θ' - r * Real.sin θ) ^ 2 + z ^ 2 =
      r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 := by
  rw [Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq θ'; have h2 := Real.cos_sq_add_sin_sq θ; nlinarith

/-- Polar-coordinate evaluation of `newtonianKernel3D` equals
`polarNewtonianKernel`. -/
theorem newtonianKernel3D_polar (r' r θ' θ z : ℝ) :
    newtonianKernel3D (r' * Real.cos θ' - r * Real.cos θ)
      (r' * Real.sin θ' - r * Real.sin θ) z = polarNewtonianKernel r' r θ' θ z := by
  simp only [newtonianKernel3D_apply, polarNewtonianKernel_apply, polar_dist_sq_eq]

/-- Exact radial derivative of `polarNewtonianKernel` with respect to $r$. -/
theorem hasDerivAt_polarNewtonianKernel_r {r' r θ' θ z : ℝ}
    (h : r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 ≠ 0) :
    HasDerivAt (fun s ↦ polarNewtonianKernel r' s θ' θ z)
      (-(r - r' * Real.cos (θ' - θ)) /
        (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2)) r := by
  have hpos : 0 < r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 :=
    lt_of_le_of_ne (by rw [← polar_dist_sq_eq]; positivity) h.symm
  have hg : HasDerivAt (fun s ↦ r' ^ 2 - 2 * r' * s * Real.cos (θ' - θ) + s ^ 2 + z ^ 2)
      (2 * (r - r' * Real.cos (θ' - θ))) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * r' * s * Real.cos (θ' - θ))
        (2 * r' * Real.cos (θ' - θ)) r := by
      convert (hasDerivAt_id' r).const_mul (2 * r' * Real.cos (θ' - θ)) using 1
      · ext s; ring
      · ring
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      convert (hasDerivAt_id' r).pow 2 using 1; ring
    convert (((hasDerivAt_const r (r' ^ 2)).sub hlin).add hsq).add_const (z ^ 2) using 1; ring
  convert hasDerivAt_inv_sqrt hg hpos using 1
  · ext s; simp only [polarNewtonianKernel_apply]
  · ring

/-- Exact azimuthal derivative of `polarNewtonianKernel` with respect to
$\theta$. -/
theorem hasDerivAt_polarNewtonianKernel_theta {r' r θ' θ z : ℝ}
    (h : r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ polarNewtonianKernel r' r θ' t z)
      ((r' * r * Real.sin (θ' - θ)) /
        (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2)) θ := by
  have hpos : 0 < r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 :=
    lt_of_le_of_ne (by rw [← polar_dist_sq_eq]; positivity) h.symm
  have hg : HasDerivAt (fun t ↦ r' ^ 2 - 2 * r' * r * Real.cos (θ' - t) + r ^ 2 + z ^ 2)
      (-2 * r' * r * Real.sin (θ' - θ)) θ := by
    have hcos : HasDerivAt (fun t ↦ Real.cos (θ' - t)) (Real.sin (θ' - θ)) θ := by
      convert (Real.hasDerivAt_cos (θ' - θ)).comp θ (hasDerivAt_const_sub_id θ' θ) using 1
      · ext t; rfl
      · ring
    convert (((hasDerivAt_const θ (r' ^ 2)).sub (hcos.const_mul (2 * r' * r))).add_const
      (r ^ 2)).add_const (z ^ 2) using 1
    ring
  convert hasDerivAt_inv_sqrt hg hpos using 1
  · ext t; simp only [polarNewtonianKernel_apply]
  · ring

/-- Negated radial derivative $-\partial_r(-\mathcal{K}) = -(r - r'\cos(\theta' - \theta))/\dots$,
giving the radial force integrand. -/
theorem neg_deriv_neg_polarNewtonianKernel_r {r' r θ' θ z : ℝ}
    (h : r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 ≠ 0) :
    -deriv (fun s ↦ -polarNewtonianKernel r' s θ' θ z) r =
      -(r - r' * Real.cos (θ' - θ)) /
        (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [(hasDerivAt_polarNewtonianKernel_r h).fun_neg.deriv, neg_neg]

/-- Negated azimuthal derivative $-\partial_\theta(-\mathcal{K}) =
r' r \sin(\theta' - \theta)/\dots$, giving the azimuthal force integrand. -/
theorem neg_deriv_neg_polarNewtonianKernel_theta {r' r θ' θ z : ℝ}
    (h : r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2 ≠ 0) :
    -deriv (fun t ↦ -polarNewtonianKernel r' r θ' t z) θ =
      (r' * r * Real.sin (θ' - θ)) /
        (r' ^ 2 - 2 * r' * r * Real.cos (θ' - θ) + r ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [(hasDerivAt_polarNewtonianKernel_theta h).fun_neg.deriv, neg_neg]

end NewtonianKernels

/-! ### Cauchy Principal-Value Thin-Disk Force and Oddness Cancellation -/

section ThinDiskForce

/-- $x$-component thin-disk force kernel $(x'-x) / ((x'-x)^2 + (y'-y)^2)^{3/2}$. -/
noncomputable def forceXKernel (x y x' y' : ℝ) : ℝ :=
  (x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2)
theorem forceXKernel_def : forceXKernel =
    fun x y x' y' ↦ (x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =] theorem forceXKernel_apply (x y x' y' : ℝ) : forceXKernel x y x' y' =
    (x' - x) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- $y$-component thin-disk force kernel $(y'-y) / ((x'-x)^2 + (y'-y)^2)^{3/2}$. -/
noncomputable def forceYKernel (x y x' y' : ℝ) : ℝ :=
  (y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2)
theorem forceYKernel_def : forceYKernel =
    fun x y x' y' ↦ (y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =] theorem forceYKernel_apply (x y x' y' : ℝ) : forceYKernel x y x' y' =
    (y' - y) / ((x' - x) ^ 2 + (y' - y) ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Excised-ball integral for the $x$-component thin-disk force outside radius $\varepsilon$. -/
noncomputable def thinDiskForceXExcised (σ : ℝ × ℝ → ℝ) (x y ε : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
    forceXKernel x y p.1 p.2 * σ p
theorem thinDiskForceXExcised_def (σ : ℝ × ℝ → ℝ) (x y : ℝ) : thinDiskForceXExcised σ x y =
    fun ε ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
      forceXKernel x y p.1 p.2 * σ p := by rfl
@[simp, grind =] theorem thinDiskForceXExcised_apply (σ : ℝ × ℝ → ℝ) (x y ε : ℝ) :
    thinDiskForceXExcised σ x y ε =
      ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
        forceXKernel x y p.1 p.2 * σ p := by rfl

/-- Excised-ball integral for the $y$-component thin-disk force outside radius $\varepsilon$. -/
noncomputable def thinDiskForceYExcised (σ : ℝ × ℝ → ℝ) (x y ε : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
    forceYKernel x y p.1 p.2 * σ p
theorem thinDiskForceYExcised_def (σ : ℝ × ℝ → ℝ) (x y : ℝ) : thinDiskForceYExcised σ x y =
    fun ε ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
      forceYKernel x y p.1 p.2 * σ p := by rfl
@[simp, grind =] theorem thinDiskForceYExcised_apply (σ : ℝ × ℝ → ℝ) (x y ε : ℝ) :
    thinDiskForceYExcised σ x y ε =
      ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2},
        forceYKernel x y p.1 p.2 * σ p := by rfl

/-- Predicate stating that the $x$-component Cauchy principal-value thin-disk force at $(x, y)$
converges to `val`. -/
def HasThinDiskForceXPV (σ : ℝ × ℝ → ℝ) (x y val : ℝ) : Prop :=
  Filter.Tendsto (thinDiskForceXExcised σ x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds val)

@[simp, grind =] theorem hasThinDiskForceXPV_iff (σ : ℝ × ℝ → ℝ) (x y val : ℝ) :
    HasThinDiskForceXPV σ x y val ↔
      Filter.Tendsto (thinDiskForceXExcised σ x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds val) :=
  Iff.rfl

/-- Predicate stating that the $y$-component Cauchy principal-value thin-disk force at $(x, y)$
converges to `val`. -/
def HasThinDiskForceYPV (σ : ℝ × ℝ → ℝ) (x y val : ℝ) : Prop :=
  Filter.Tendsto (thinDiskForceYExcised σ x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds val)

@[simp, grind =] theorem hasThinDiskForceYPV_iff (σ : ℝ × ℝ → ℝ) (x y val : ℝ) :
    HasThinDiskForceYPV σ x y val ↔
      Filter.Tendsto (thinDiskForceYExcised σ x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds val) :=
  Iff.rfl

/-- Cauchy principal-value $x$-component thin-disk force at $(x, y)$. -/
noncomputable def thinDiskForceXPV (σ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceXExcised σ x y)
theorem thinDiskForceXPV_def (σ : ℝ × ℝ → ℝ) : thinDiskForceXPV σ =
    fun x y ↦ Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceXExcised σ x y) := by rfl
@[simp, grind =] theorem thinDiskForceXPV_apply (σ : ℝ × ℝ → ℝ) (x y : ℝ) :
    thinDiskForceXPV σ x y =
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceXExcised σ x y) := by rfl

/-- Cauchy principal-value $y$-component thin-disk force at $(x, y)$. -/
noncomputable def thinDiskForceYPV (σ : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceYExcised σ x y)
theorem thinDiskForceYPV_def (σ : ℝ × ℝ → ℝ) : thinDiskForceYPV σ =
    fun x y ↦ Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceYExcised σ x y) := by rfl
@[simp, grind =] theorem thinDiskForceYPV_apply (σ : ℝ × ℝ → ℝ) (x y : ℝ) :
    thinDiskForceYPV σ x y =
      Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (thinDiskForceYExcised σ x y) := by rfl

/-- Convergence of the $x$-component principal value identifies `thinDiskForceXPV`. -/
theorem HasThinDiskForceXPV.eq_thinDiskForceXPV {σ : ℝ × ℝ → ℝ} {x y val : ℝ}
    (h : HasThinDiskForceXPV σ x y val) : thinDiskForceXPV σ x y = val := h.limUnder_eq

/-- Convergence of the $y$-component principal value identifies `thinDiskForceYPV`. -/
theorem HasThinDiskForceYPV.eq_thinDiskForceYPV {σ : ℝ × ℝ → ℝ} {x y val : ℝ}
    (h : HasThinDiskForceYPV σ x y val) : thinDiskForceYPV σ x y = val := h.limUnder_eq

private lemma setIntegral_excised_square_eq_zero_of_odd {f : ℝ × ℝ → ℝ} (x y ε R : ℝ)
    (hodd : ∀ p : ℝ × ℝ, f (2 * x - p.1, 2 * y - p.2) = -f p) :
    ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩
      (Set.Icc (x - R) (x + R) ×ˢ Set.Icc (y - R) (y + R)), f p = 0 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩
    (Set.Icc (x - R) (x + R) ×ˢ Set.Icc (y - R) (y + R))
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.subLeft (2 * x)) (MeasurableEquiv.subLeft (2 * y))
  have he_apply : ∀ p : ℝ × ℝ, e p = (2 * x - p.1, 2 * y - p.2) := fun _ ↦ rfl
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_sub_left volume (2 * x)).prod
      (Measure.measurePreserving_sub_left volume (2 * y))
  have hpre : e ⁻¹' S = S := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, he_apply, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Icc]
    rw [show (2 * x - u - x) ^ 2 + (2 * y - v - y) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 by ring]
    constructor <;> rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ <;> refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hchange := hmp.setIntegral_preimage_emb e.measurableEmbedding f S
  rw [hpre] at hchange
  have hneg : ∫ p in S, f (e p) = -(∫ p in S, f p) := by
    rw [show (fun p ↦ f (e p)) = fun p ↦ -f p from funext fun ⟨u, v⟩ ↦ hodd (u, v), integral_neg]
  linarith

/-- Oddness cancellation of `forceXKernel` on any centered excised square. -/
theorem integral_forceXKernel_excised_square_eq_zero (x y ε R : ℝ) :
    ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩
      (Set.Icc (x - R) (x + R) ×ˢ Set.Icc (y - R) (y + R)),
      forceXKernel x y p.1 p.2 = 0 := by
  refine setIntegral_excised_square_eq_zero_of_odd x y ε R fun ⟨u, v⟩ ↦ ?_
  simp only [forceXKernel_apply]
  rw [show (2 * x - u - x) ^ 2 + (2 * y - v - y) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 by ring,
    show 2 * x - u - x = -(u - x) by ring, neg_div]

/-- Oddness cancellation of `forceYKernel` on any centered excised square. -/
theorem integral_forceYKernel_excised_square_eq_zero (x y ε R : ℝ) :
    ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2} ∩
      (Set.Icc (x - R) (x + R) ×ˢ Set.Icc (y - R) (y + R)),
      forceYKernel x y p.1 p.2 = 0 := by
  refine setIntegral_excised_square_eq_zero_of_odd x y ε R fun ⟨u, v⟩ ↦ ?_
  simp only [forceYKernel_apply]
  rw [show (2 * x - u - x) ^ 2 + (2 * y - v - y) ^ 2 = (u - x) ^ 2 + (v - y) ^ 2 by ring,
    show 2 * y - v - y = -(v - y) by ring, neg_div]

end ThinDiskForce

/-! ### Section 1 Poisson Integral Discrepancy Counterexample -/

section PoissonNormalization

/-- Three-dimensional Cartesian Laplacian $\Delta u = \partial_x^2 u + \partial_y^2 u +
\partial_z^2 u$. -/
noncomputable def laplacian3D (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ u s y z)) x + deriv (deriv (fun s ↦ u x s z)) y +
    deriv (deriv (fun s ↦ u x y s)) z
theorem laplacian3D_def (u : ℝ → ℝ → ℝ → ℝ) : laplacian3D u = fun x y z ↦
    deriv (deriv (fun s ↦ u s y z)) x + deriv (deriv (fun s ↦ u x s z)) y +
      deriv (deriv (fun s ↦ u x y s)) z := by rfl
@[simp, grind =] theorem laplacian3D_apply (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :
    laplacian3D u x y z = deriv (deriv (fun s ↦ u s y z)) x +
      deriv (deriv (fun s ↦ u x s z)) y + deriv (deriv (fun s ↦ u x y s)) z := by rfl

/-- Exact interior gravitational potential of the uniform unit ball ($G = 1$, $\rho = 1$):
$\Phi(x, y, z) = -\frac{2\pi}{3}(3 - (x^2 + y^2 + z^2))$. -/
noncomputable def unitBallPotential (x y z : ℝ) : ℝ :=
  -(2 * Real.pi / 3) * (3 - (x ^ 2 + y ^ 2 + z ^ 2))
theorem unitBallPotential_def :
    unitBallPotential = fun x y z ↦ -(2 * Real.pi / 3) * (3 - (x ^ 2 + y ^ 2 + z ^ 2)) := by rfl
@[simp, grind =] theorem unitBallPotential_apply (x y z : ℝ) :
    unitBallPotential x y z = -(2 * Real.pi / 3) * (3 - (x ^ 2 + y ^ 2 + z ^ 2)) := by rfl

private lemma deriv_deriv_quad (a c x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + c)) x = 2 * a := by
  have h1 : deriv (fun t : ℝ ↦ a * t ^ 2 + c) = fun t ↦ 2 * a * t := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + c) (a * (2 * t)) t := by
      simpa using (((hasDerivAt_id t).pow 2).const_mul a).add_const c
    rw [hd.deriv]; ring
  rw [h1]
  exact (by simpa using (hasDerivAt_id x).const_mul (2 * a) :
    HasDerivAt (fun t : ℝ ↦ 2 * a * t) (2 * a) x).deriv

private lemma laplacian3D_scale_unitBallPotential (α x y z : ℝ) :
    laplacian3D (fun a b c ↦ α * unitBallPotential a b c) x y z = α * (4 * Real.pi) := by
  rw [laplacian3D_apply]
  have hx : (fun s ↦ α * unitBallPotential s y z) =
      fun s ↦ (α * (2 * Real.pi / 3)) * s ^ 2 + α * (2 * Real.pi / 3) * (y ^ 2 + z ^ 2 - 3) := by
    ext s; simp only [unitBallPotential_apply]; ring
  have hy : (fun s ↦ α * unitBallPotential x s z) =
      fun s ↦ (α * (2 * Real.pi / 3)) * s ^ 2 + α * (2 * Real.pi / 3) * (x ^ 2 + z ^ 2 - 3) := by
    ext s; simp only [unitBallPotential_apply]; ring
  have hz : (fun s ↦ α * unitBallPotential x y s) =
      fun s ↦ (α * (2 * Real.pi / 3)) * s ^ 2 + α * (2 * Real.pi / 3) * (x ^ 2 + y ^ 2 - 3) := by
    ext s; simp only [unitBallPotential_apply]; ring
  rw [hx, hy, hz, deriv_deriv_quad, deriv_deriv_quad, deriv_deriv_quad]; ring

/-- `unitBallPotential` satisfies $\Delta \Phi = 4\pi$ everywhere. -/
theorem laplacian3D_unitBallPotential (x y z : ℝ) :
    laplacian3D unitBallPotential x y z = 4 * Real.pi := by
  simpa only [one_mul] using laplacian3D_scale_unitBallPotential 1 x y z

/-- Omitting the $1/(4\pi)$ factor rescales `unitBallPotential` by $4\pi$, yielding Laplacian
$16\pi^2$ everywhere. -/
theorem laplacian3D_four_pi_mul_unitBallPotential (x y z : ℝ) :
    laplacian3D (fun a b c ↦ 4 * Real.pi * unitBallPotential a b c) x y z = 16 * Real.pi ^ 2 := by
  rw [laplacian3D_scale_unitBallPotential]; ring

/-- The $4\pi$-rescaled potential violates $\Delta \Phi = 4\pi$ everywhere since
$16\pi^2 \neq 4\pi$. -/
theorem laplacian3D_four_pi_mul_unitBallPotential_ne (x y z : ℝ) :
    laplacian3D (fun a b c ↦ 4 * Real.pi * unitBallPotential a b c) x y z ≠ 4 * Real.pi := by
  rw [laplacian3D_four_pi_mul_unitBallPotential]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith

end PoissonNormalization

/-! ### Uniform Cartesian Grid Discretization -/

/-- Uniform $N \times N$ Cartesian grid covering $[-M, M] \times [-M, M]$. -/
@[ext] structure CartesianGrid where
  /-- Half-width $M > 0$ of the computational domain $[-M, M] \times [-M, M]$. -/
  halfWidth : ℝ
  /-- Number of grid zones $N > 0$ along each coordinate axis. -/
  numZones : ℕ
  /-- Positivity of the half-width $M$. -/
  halfWidth_pos : 0 < halfWidth
  /-- Positivity of the number of zones $N$. -/
  numZones_pos : 0 < numZones

namespace CartesianGrid

/-- Uniform grid spacing $\Delta x = \Delta y = 2M / N$. -/
noncomputable def dx (g : CartesianGrid) : ℝ := 2 * g.halfWidth / g.numZones
theorem dx_def : dx = fun g ↦ 2 * g.halfWidth / (g.numZones : ℝ) := by rfl
@[simp, grind =] theorem dx_apply (g : CartesianGrid) :
    g.dx = 2 * g.halfWidth / (g.numZones : ℝ) := by rfl

/-- The grid spacing $\Delta x$ is strictly positive. -/
theorem dx_pos (g : CartesianGrid) : 0 < g.dx := by
  rw [dx_apply]
  have hN : (0 : ℝ) < g.numZones := Nat.cast_pos.mpr g.numZones_pos
  have hM : 0 < g.halfWidth := g.halfWidth_pos
  positivity

/-- The $i$-th $x$-direction cell interface $x_{i + 1/2} = -M + i \Delta x$. -/
noncomputable def edgeX (g : CartesianGrid) (i : ℕ) : ℝ := -g.halfWidth + i * g.dx
theorem edgeX_def (g : CartesianGrid) :
    g.edgeX = fun i : ℕ ↦ -g.halfWidth + (i : ℝ) * g.dx := by rfl
@[simp, grind =] theorem edgeX_apply (g : CartesianGrid) (i : ℕ) :
    g.edgeX i = -g.halfWidth + (i : ℝ) * g.dx := by rfl

/-- The $j$-th $y$-direction cell interface $y_{j + 1/2} = -M + j \Delta x$. -/
noncomputable def edgeY (g : CartesianGrid) (j : ℕ) : ℝ := g.edgeX j
theorem edgeY_def (g : CartesianGrid) : g.edgeY = g.edgeX := by rfl
@[simp, grind =] theorem edgeY_apply (g : CartesianGrid) (j : ℕ) : g.edgeY j = g.edgeX j := by rfl

/-- The $x$-coordinate of the center of cell $i$, $x_i = (x_{i - 1/2} + x_{i + 1/2}) / 2$. -/
noncomputable def centerX (g : CartesianGrid) (i : Fin g.numZones) : ℝ :=
  (g.edgeX i.val + g.edgeX (i.val + 1)) / 2
theorem centerX_def (g : CartesianGrid) :
    g.centerX = fun i ↦ (g.edgeX i.val + g.edgeX (i.val + 1)) / 2 := by rfl
@[simp, grind =] theorem centerX_apply (g : CartesianGrid) (i : Fin g.numZones) :
    g.centerX i = (g.edgeX i.val + g.edgeX (i.val + 1)) / 2 := by rfl

/-- The $y$-coordinate of the center of cell $j$, $y_j = (y_{j - 1/2} + y_{j + 1/2}) / 2$. -/
noncomputable def centerY (g : CartesianGrid) (j : Fin g.numZones) : ℝ := g.centerX j
theorem centerY_def (g : CartesianGrid) : g.centerY = g.centerX := by rfl
@[simp, grind =] theorem centerY_apply (g : CartesianGrid) (j : Fin g.numZones) :
    g.centerY j = g.centerX j := by rfl

/-- The leftmost grid edge lies at $-M$. -/
theorem edgeX_zero (g : CartesianGrid) : g.edgeX 0 = -g.halfWidth := by
  simp only [edgeX_apply, Nat.cast_zero, zero_mul, add_zero]

/-- The rightmost grid edge lies at $+M$. -/
theorem edgeX_numZones (g : CartesianGrid) : g.edgeX g.numZones = g.halfWidth := by
  rw [edgeX_apply, dx_apply]
  have hN : (g.numZones : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.numZones_pos.ne'
  field_simp; ring

/-- Consecutive grid edges differ by $\Delta x$. -/
theorem edgeX_succ (g : CartesianGrid) (i : ℕ) : g.edgeX (i + 1) = g.edgeX i + g.dx := by
  simp only [edgeX_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Explicit formula for the $i$-th cell center: $x_i = -M + (i + 1/2)\Delta x$. -/
theorem centerX_eq (g : CartesianGrid) (i : Fin g.numZones) :
    g.centerX i = -g.halfWidth + ((i.val : ℝ) + 1 / 2) * g.dx := by
  rw [centerX_apply, edgeX_succ, edgeX_apply]; ring

/-- Distance from the cell center to the right cell edge equals $\Delta x / 2$. -/
theorem edgeX_succ_sub_centerX (g : CartesianGrid) (i : Fin g.numZones) :
    g.edgeX (i.val + 1) - g.centerX i = g.dx / 2 := by rw [centerX_apply, edgeX_succ]; ring

/-- Distance from the left cell edge to the cell center equals $\Delta x / 2$. -/
theorem centerX_sub_edgeX (g : CartesianGrid) (i : Fin g.numZones) :
    g.centerX i - g.edgeX i.val = g.dx / 2 := by rw [centerX_apply, edgeX_succ]; ring

/-- Difference between two cell centers equals the signed index difference times $\Delta x$. -/
theorem centerX_sub_centerX (g : CartesianGrid) (i i' : Fin g.numZones) :
    g.centerX i - g.centerX i' = ((i.val : ℤ) - (i'.val : ℤ)) * g.dx := by
  rw [centerX_eq, centerX_eq]; push_cast; ring

/-- Offset from a cell center $x_i$ to a grid edge $x_{k + 1/2}$. -/
theorem edgeX_sub_centerX (g : CartesianGrid) (k : ℕ) (i : Fin g.numZones) :
    g.edgeX k - g.centerX i = ((k : ℤ) - (i.val : ℤ) - (1 / 2 : ℝ)) * g.dx := by
  rw [edgeX_apply, centerX_eq]; push_cast; ring

private lemma edgeX_le_edgeX_iff (g : CartesianGrid) {a b : ℕ} :
    g.edgeX a ≤ g.edgeX b ↔ a ≤ b := by
  rw [edgeX_apply, edgeX_apply, add_le_add_iff_left, mul_le_mul_iff_left₀ g.dx_pos, Nat.cast_le]

/-- Full computational square domain $[-M, M] \times [-M, M]$. -/
def domain (g : CartesianGrid) : Set (ℝ × ℝ) :=
  Set.Icc (-g.halfWidth) g.halfWidth ×ˢ Set.Icc (-g.halfWidth) g.halfWidth
theorem domain_def : domain =
    fun g ↦ Set.Icc (-g.halfWidth) g.halfWidth ×ˢ Set.Icc (-g.halfWidth) g.halfWidth := by rfl
@[simp, grind =] theorem domain_apply (g : CartesianGrid) :
    g.domain = Set.Icc (-g.halfWidth) g.halfWidth ×ˢ Set.Icc (-g.halfWidth) g.halfWidth := by rfl

/-- Closed grid cell $D_{i,j} = [x_{i-1/2}, x_{i+1/2}] \times [y_{j-1/2}, y_{j+1/2}]$. -/
noncomputable def cellBox (g : CartesianGrid) (i j : Fin g.numZones) : Set (ℝ × ℝ) :=
  Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ Set.Icc (g.edgeY j.val) (g.edgeY (j.val + 1))
theorem cellBox_def (g : CartesianGrid) : g.cellBox = fun i j ↦
    Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
      Set.Icc (g.edgeY j.val) (g.edgeY (j.val + 1)) := by rfl
@[simp, grind =] theorem cellBox_apply (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBox i j = Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
      Set.Icc (g.edgeY j.val) (g.edgeY (j.val + 1)) := by rfl

/-- Half-open grid cell $[x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$. -/
noncomputable def cellBoxHalfOpen (g : CartesianGrid) (i j : Fin g.numZones) : Set (ℝ × ℝ) :=
  Set.Ico (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ Set.Ico (g.edgeY j.val) (g.edgeY (j.val + 1))
theorem cellBoxHalfOpen_def (g : CartesianGrid) : g.cellBoxHalfOpen = fun i j ↦
    Set.Ico (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
      Set.Ico (g.edgeY j.val) (g.edgeY (j.val + 1)) := by rfl
@[simp, grind =] theorem cellBoxHalfOpen_apply (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBoxHalfOpen i j = Set.Ico (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
      Set.Ico (g.edgeY j.val) (g.edgeY (j.val + 1)) := by rfl

private lemma edgeX_Icc_subset (g : CartesianGrid) (i : Fin g.numZones) :
    Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) ⊆ Set.Icc (-g.halfWidth) g.halfWidth := by
  intro x hx
  have hlo : -g.halfWidth ≤ g.edgeX i.val := by
    rw [← g.edgeX_zero, g.edgeX_le_edgeX_iff]; exact Nat.zero_le _
  have hhi : g.edgeX (i.val + 1) ≤ g.halfWidth := by
    rw [← g.edgeX_numZones, g.edgeX_le_edgeX_iff]; exact Nat.succ_le_of_lt i.isLt
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Every grid cell is contained in the full domain $[-M, M]^2$. -/
theorem cellBox_subset_domain (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBox i j ⊆ g.domain := by
  rw [cellBox_apply, domain_apply, edgeY_apply, edgeY_apply]
  exact Set.prod_mono (g.edgeX_Icc_subset i) (g.edgeX_Icc_subset j)

/-- The center $(x_i, y_j)$ belongs to the closed cell $D_{i,j}$. -/
theorem center_mem_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    (g.centerX i, g.centerY j) ∈ g.cellBox i j := by
  have hdx : 0 < g.dx := g.dx_pos
  simp only [cellBox_apply, edgeY_apply, centerY_apply, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by linarith [g.centerX_sub_edgeX i], by linarith [g.edgeX_succ_sub_centerX i]⟩,
    ⟨by linarith [g.centerX_sub_edgeX j], by linarith [g.edgeX_succ_sub_centerX j]⟩⟩

private lemma exists_fin_mem_edgeX_Icc (g : CartesianGrid) {x : ℝ}
    (hx : x ∈ Set.Icc (-g.halfWidth) g.halfWidth) :
    ∃ i : Fin g.numZones, x ∈ Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) := by
  by_cases htop : x = g.halfWidth
  · refine ⟨⟨g.numZones - 1, Nat.sub_lt g.numZones_pos one_pos⟩, ?_⟩
    have hsucc : g.numZones - 1 + 1 = g.numZones := Nat.sub_add_cancel g.numZones_pos
    change g.edgeX (g.numZones - 1) ≤ x ∧ x ≤ g.edgeX (g.numZones - 1 + 1)
    rw [htop, hsucc, g.edgeX_numZones]
    exact ⟨by rw [← g.edgeX_numZones, g.edgeX_le_edgeX_iff]; exact Nat.sub_le _ _, le_rfl⟩
  · have hlt : x < g.halfWidth := lt_of_le_of_ne hx.2 htop
    have hdx : 0 < g.dx := g.dx_pos
    set t : ℝ := (x + g.halfWidth) / g.dx
    have ht_lt : t < g.numZones := by
      have hprod : g.numZones * g.dx = 2 * g.halfWidth := by
        rw [dx_apply]; have hN : (g.numZones : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.numZones_pos.ne'
        field_simp
      rw [div_lt_iff₀ hdx]; linarith
    set k : ℕ := Nat.floor t
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le (div_nonneg (by linarith [hx.1]) hdx.le)
    refine ⟨⟨k, by exact_mod_cast lt_of_le_of_lt hk_le ht_lt⟩, ?_, ?_⟩
    · rw [edgeX_apply]; linarith [(le_div_iff₀ hdx).mp hk_le]
    · rw [edgeX_apply, Nat.cast_add, Nat.cast_one]
      linarith [(div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one t)]

/-- The union of all $N^2$ closed cells equals the full square domain $[-M, M]^2$. -/
theorem iUnion_cellBox_eq_domain (g : CartesianGrid) :
    (⋃ i : Fin g.numZones, ⋃ j : Fin g.numZones, g.cellBox i j) = g.domain := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun i ↦ Set.iUnion_subset fun j ↦ g.cellBox_subset_domain i j
  · intro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := g.exists_fin_mem_edgeX_Icc hx
    obtain ⟨j, hj⟩ := g.exists_fin_mem_edgeX_Icc hy
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    simpa only [cellBox_apply, edgeY_apply, Set.mem_prod] using ⟨hi, hj⟩

private lemma disjoint_edgeX_Ico (g : CartesianGrid) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (Set.Ico (g.edgeX a) (g.edgeX (a + 1))) (Set.Ico (g.edgeX b) (g.edgeX (b + 1))) := by
  rw [Set.disjoint_left]; intro x hxa hxb
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · linarith [hxa.2, hxb.1, (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hlt)]
  · linarith [hxb.2, hxa.1, (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hgt)]

/-- Distinct half-open grid cells are pairwise disjoint. -/
theorem pairwiseDisjoint_cellBoxHalfOpen (g : CartesianGrid) :
    Pairwise (fun a b : Fin g.numZones × Fin g.numZones ↦
      Disjoint (g.cellBoxHalfOpen a.1 a.2) (g.cellBoxHalfOpen b.1 b.2)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  simp only [cellBoxHalfOpen_apply, edgeY_apply, Set.disjoint_left, Set.mem_prod]
  rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
  by_cases hi : i₁ = i₂
  · exact Set.disjoint_left.mp (g.disjoint_edgeX_Ico fun h ↦ hne (Prod.ext hi (Fin.ext h))) hy₁ hy₂
  · exact Set.disjoint_left.mp (g.disjoint_edgeX_Ico fun h ↦ hi (Fin.ext h)) hx₁ hx₂

private lemma volume_Icc_prod_diff_Ioo_eq_zero (a b c d : ℝ) :
    volume (Set.Icc a b ×ˢ Set.Icc c d \ (Set.Ioo a b ×ˢ Set.Ioo c d)) = 0 := by
  have hsub : Set.Icc a b ×ˢ Set.Icc c d \ (Set.Ioo a b ×ˢ Set.Ioo c d) ⊆
      (({a} : Set ℝ) ×ˢ Set.Icc c d ∪ ({b} : Set ℝ) ×ˢ Set.Icc c d) ∪
        (Set.Icc a b ×ˢ ({c} : Set ℝ) ∪ Set.Icc a b ×ˢ ({d} : Set ℝ)) := by
    rintro ⟨x, y⟩ ⟨⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩, hnot⟩
    simp only [Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
    rcases hnot with (h1 | h2) | (h3 | h4)
    · exact Or.inl (Or.inl ⟨le_antisymm h1 hax, hcy, hyd⟩)
    · exact Or.inl (Or.inr ⟨le_antisymm hxb h2, hcy, hyd⟩)
    · exact Or.inr (Or.inl ⟨⟨hax, hxb⟩, le_antisymm h3 hcy⟩)
    · exact Or.inr (Or.inr ⟨⟨hax, hxb⟩, le_antisymm hyd h4⟩)
  have hL : ∀ p : ℝ, volume (({p} : Set ℝ) ×ˢ Set.Icc c d) = 0 := fun p ↦ by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hR : ∀ q : ℝ, volume (Set.Icc a b ×ˢ ({q} : Set ℝ)) = 0 := fun q ↦ by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact measure_mono_null hsub <|
    measure_union_null (measure_union_null (hL a) (hL b)) (measure_union_null (hR c) (hR d))

/-- The boundary difference between a closed cell and its half-open cell has measure zero. -/
theorem measure_cellBox_diff_cellBoxHalfOpen_eq_zero (g : CartesianGrid) (i j : Fin g.numZones) :
    volume (g.cellBox i j \ g.cellBoxHalfOpen i j) = 0 := by
  have hsub : g.cellBox i j \ g.cellBoxHalfOpen i j ⊆
      Set.Icc (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
        Set.Icc (g.edgeY j.val) (g.edgeY (j.val + 1)) \
        (Set.Ioo (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ
          Set.Ioo (g.edgeY j.val) (g.edgeY (j.val + 1))) := by
    rw [cellBox_apply, cellBoxHalfOpen_apply]
    exact Set.sdiff_subset_sdiff_right
      (Set.prod_mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self)
  exact measure_mono_null hsub (volume_Icc_prod_diff_Ioo_eq_zero _ _ _ _)

/-- Every closed grid cell is measurable. -/
theorem measurableSet_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    MeasurableSet (g.cellBox i j) := by
  rw [cellBox_apply]; exact measurableSet_Icc.prod measurableSet_Icc

private noncomputable def cellBoxOpen (g : CartesianGrid) (i j : Fin g.numZones) : Set (ℝ × ℝ) :=
  Set.Ioo (g.edgeX i.val) (g.edgeX (i.val + 1)) ×ˢ Set.Ioo (g.edgeY j.val) (g.edgeY (j.val + 1))

private lemma cellBoxOpen_subset_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    g.cellBoxOpen i j ⊆ g.cellBox i j := by
  rw [cellBoxOpen, cellBox_apply]
  exact Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

private lemma cellBoxOpen_ae_eq_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    (g.cellBoxOpen i j : Set (ℝ × ℝ)) =ᵐ[volume] g.cellBox i j := by
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (g.cellBoxOpen_subset_cellBox i j)).subset
    measure_empty, volume_Icc_prod_diff_Ioo_eq_zero _ _ _ _⟩

private lemma disjoint_cellBoxOpen_cellBox (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) : Disjoint (g.cellBoxOpen i' j') (g.cellBox i j) := by
  have h1d : ∀ {a b : ℕ}, a ≠ b → Disjoint (Set.Ioo (g.edgeX a) (g.edgeX (a + 1)))
      (Set.Icc (g.edgeX b) (g.edgeX (b + 1))) := by
    intro a b hab; rw [Set.disjoint_left]; intro x hxa hxb
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · linarith [hxa.2, hxb.1, (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hlt)]
    · linarith [hxb.2, hxa.1, (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hgt)]
  rw [cellBoxOpen, cellBox_apply, edgeY_apply, edgeY_apply, Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
  by_cases hi : i' = i
  · exact Set.disjoint_left.mp (h1d fun h ↦ hne (Prod.ext hi (Fin.ext h))) hy₁ hy₂
  · exact Set.disjoint_left.mp (h1d fun h ↦ hi (Fin.ext h)) hx₁ hx₂

private lemma integral_eq_sum_cellBox_of_ae (g : CartesianGrid)
    (s : Finset (Fin g.numZones × Fin g.numZones)) {A : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f A volume) (hsub : ∀ q ∈ s, g.cellBoxOpen q.1 q.2 ⊆ A)
    (hcover : ∀ p ∈ A, ∃ q ∈ s, p ∈ g.cellBox q.1 q.2) :
    ∫ p in A, f p = ∑ q ∈ s, ∫ p in g.cellBox q.1 q.2, f p := by
  let U : Set (ℝ × ℝ) := ⋃ q ∈ s, g.cellBoxOpen q.1 q.2
  have hU_ae : (U : Set (ℝ × ℝ)) =ᵐ[volume] A := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (Set.iUnion₂_subset hsub)).subset
      measure_empty, ?_⟩
    have hdiff_sub : A \ U ⊆ ⋃ q ∈ s, g.cellBox q.1 q.2 \ g.cellBoxOpen q.1 q.2 := by
      intro p ⟨hp, hpU⟩; obtain ⟨q, hqs, hpq⟩ := hcover p hp
      exact Set.mem_iUnion₂.mpr
        ⟨q, hqs, hpq, fun hopen ↦ hpU (Set.mem_iUnion₂.mpr ⟨q, hqs, hopen⟩)⟩
    refine measure_mono_null hdiff_sub (nonpos_iff_eq_zero.mp ?_)
    exact (measure_biUnion_finset_le s _).trans_eq <|
      Finset.sum_eq_zero fun q _ ↦ volume_Icc_prod_diff_Ioo_eq_zero _ _ _ _
  rw [← setIntegral_congr_set hU_ae]
  have hpd : Set.PairwiseDisjoint (↑s : Set (Fin g.numZones × Fin g.numZones))
      (fun q ↦ g.cellBoxOpen q.1 q.2) := fun a _ b _ hab ↦
    (g.disjoint_cellBoxOpen_cellBox hab).mono_right (g.cellBoxOpen_subset_cellBox b.1 b.2)
  have hint : ∫ p in U, f p = ∑ q ∈ s, ∫ p in g.cellBoxOpen q.1 q.2, f p :=
    integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioo.prod measurableSet_Ioo) hpd
      (fun q hq ↦ hf.mono_set (hsub q hq))
  rw [hint]
  exact Finset.sum_congr rfl fun q _ ↦ setIntegral_congr_set (g.cellBoxOpen_ae_eq_cellBox q.1 q.2)

/-- An integrable function on the domain integrates as the double sum over all $N^2$ cells. -/
theorem integral_domain_eq_sum_cellBox (g : CartesianGrid) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f g.domain volume) :
    ∫ p in g.domain, f p =
      ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, ∫ p in g.cellBox i j, f p := by
  rw [g.integral_eq_sum_cellBox_of_ae Finset.univ hf
    (fun q _ ↦ (g.cellBoxOpen_subset_cellBox q.1 q.2).trans (g.cellBox_subset_domain q.1 q.2))
    (fun p hp ↦ by
      rw [← g.iUnion_cellBox_eq_domain] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp; obtain ⟨j, hij⟩ := Set.mem_iUnion.mp hi
      exact ⟨(i, j), Finset.mem_univ _, hij⟩)]
  exact Fintype.sum_prod_type _

/-- Integrating over the domain minus cell $D_{i,j}$ equals the double sum over all other cells
$(i', j') \neq (i, j)$. -/
theorem integral_domain_diff_self_eq_sum (g : CartesianGrid) (i j : Fin g.numZones)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (g.domain \ g.cellBox i j) volume) :
    ∫ p in g.domain \ g.cellBox i j, f p =
      ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
        if (i', j') = (i, j) then 0 else ∫ p in g.cellBox i' j', f p := by
  let S : Finset (Fin g.numZones × Fin g.numZones) := Finset.univ.erase (i, j)
  rw [g.integral_eq_sum_cellBox_of_ae S hf
    (fun q hq ↦ Set.subset_sdiff.mpr ⟨(g.cellBoxOpen_subset_cellBox q.1 q.2).trans
      (g.cellBox_subset_domain q.1 q.2),
      g.disjoint_cellBoxOpen_cellBox (Finset.mem_erase.mp hq).1⟩)
    (fun p ⟨hp, hpnot⟩ ↦ by
      rw [← g.iUnion_cellBox_eq_domain] at hp
      obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hp; obtain ⟨j', hij'⟩ := Set.mem_iUnion.mp hi'
      have hne : (i', j') ≠ (i, j) := fun heq ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hpnot hij'
      exact ⟨(i', j'), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hij'⟩)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun q : Fin g.numZones × Fin g.numZones ↦
      if q = (i, j) then (0 : ℝ) else ∫ p in g.cellBox q.1 q.2, f p)
    (Finset.mem_univ (i, j))
  simp only [↓reduceIte, zero_add] at hsplit
  rw [Fintype.sum_prod_type] at hsplit; rw [← hsplit]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hne : q ≠ (i, j) := (Finset.mem_erase.mp hq).1
  simp only [hne, ↓reduceIte]

/-- Every point in cell $D_{i,j}$ satisfies $|x - x_i| \le \Delta x / 2$. -/
theorem abs_sub_centerX_le_of_mem_cellBox (g : CartesianGrid) {i j : Fin g.numZones}
    {p : ℝ × ℝ} (hp : p ∈ g.cellBox i j) : |p.1 - g.centerX i| ≤ g.dx / 2 := by
  simp only [cellBox_apply, Set.mem_prod, Set.mem_Icc] at hp
  rw [abs_le]
  exact ⟨by linarith [hp.1.1, g.centerX_sub_edgeX i],
    by linarith [hp.1.2, g.edgeX_succ_sub_centerX i]⟩

/-- Every point in cell $D_{i,j}$ satisfies $|y - y_j| \le \Delta x / 2$. -/
theorem abs_sub_centerY_le_of_mem_cellBox (g : CartesianGrid) {i j : Fin g.numZones}
    {p : ℝ × ℝ} (hp : p ∈ g.cellBox i j) : |p.2 - g.centerY j| ≤ g.dx / 2 := by
  simp only [cellBox_apply, edgeY_apply, Set.mem_prod, Set.mem_Icc] at hp
  rw [centerY_apply, abs_le]
  exact ⟨by linarith [hp.2.1, g.centerX_sub_edgeX j],
    by linarith [hp.2.2, g.edgeX_succ_sub_centerX j]⟩

/-- Squared distance from any point in cell $D_{i,j}$ to its center is at most $\Delta x^2 / 2$. -/
theorem sq_dist_le_of_mem_cellBox (g : CartesianGrid) {i j : Fin g.numZones}
    {p : ℝ × ℝ} (hp : p ∈ g.cellBox i j) :
    (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2 ≤ g.dx ^ 2 / 2 := by
  have hx := g.abs_sub_centerX_le_of_mem_cellBox hp
  have hy := g.abs_sub_centerY_le_of_mem_cellBox hp
  have hx2 : (p.1 - g.centerX i) ^ 2 ≤ (g.dx / 2) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 - g.centerX i)]) hx
  have hy2 : (p.2 - g.centerY j) ^ 2 ≤ (g.dx / 2) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.2 - g.centerY j)]) hy
  linarith

private lemma half_dx_le_abs_sub_centerX_of_ne (g : CartesianGrid) {i i' : Fin g.numZones}
    (hne : i' ≠ i) {x : ℝ} (hx : x ∈ Set.Icc (g.edgeX i'.val) (g.edgeX (i'.val + 1))) :
    g.dx / 2 ≤ |x - g.centerX i| := by
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have hle := (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hlt)
    exact (by linarith [hx.2, g.centerX_sub_edgeX i] : g.dx / 2 ≤ g.centerX i - x).trans
      (by rw [← neg_sub]; exact neg_le_abs _)
  · have hle := (g.edgeX_le_edgeX_iff).mpr (Nat.succ_le_of_lt hgt)
    exact (by linarith [hx.1, g.edgeX_succ_sub_centerX i] : g.dx / 2 ≤ x - g.centerX i).trans
      (le_abs_self _)

/-- Any point in a cell $D_{i',j'}$ with $(i', j') \neq (i, j)$ lies at squared distance at least
$(\Delta x / 2)^2$ from $(x_i, y_j)$. -/
theorem dist_ge_half_dx_of_mem_cellBox_ne (g : CartesianGrid) {i j i' j' : Fin g.numZones}
    (hne : (i', j') ≠ (i, j)) {p : ℝ × ℝ} (hp : p ∈ g.cellBox i' j') :
    (g.dx / 2) ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2 := by
  simp only [cellBox_apply, edgeY_apply, Set.mem_prod] at hp
  have hdx : 0 ≤ g.dx / 2 := by linarith [g.dx_pos]
  by_cases hi : i' = i
  · have hy : g.dx / 2 ≤ |p.2 - g.centerY j| := by
      rw [centerY_apply]
      exact g.half_dx_le_abs_sub_centerX_of_ne (fun h ↦ hne (Prod.ext hi h)) hp.2
    have hy2 : (g.dx / 2) ^ 2 ≤ (p.2 - g.centerY j) ^ 2 := by
      rw [← sq_abs (p.2 - g.centerY j)]; nlinarith
    nlinarith [sq_nonneg (p.1 - g.centerX i)]
  · have hx := g.half_dx_le_abs_sub_centerX_of_ne hi hp.1
    have hx2 : (g.dx / 2) ^ 2 ≤ (p.1 - g.centerX i) ^ 2 := by
      rw [← sq_abs (p.1 - g.centerX i)]; nlinarith
    nlinarith [sq_nonneg (p.2 - g.centerY j)]

/-- Every point in $[-M, M]^2$ lies within squared distance $8M^2$ of any cell center. -/
theorem sq_dist_le_of_mem_domain (g : CartesianGrid) (i j : Fin g.numZones)
    {p : ℝ × ℝ} (hp : p ∈ g.domain) :
    (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2 ≤ 8 * g.halfWidth ^ 2 := by
  have hc := g.cellBox_subset_domain i j (g.center_mem_cellBox i j)
  simp only [domain_apply, Set.mem_prod, Set.mem_Icc] at hp hc
  have hx : |p.1 - g.centerX i| ≤ 2 * g.halfWidth := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hc.1.1, hc.1.2]
  have hy : |p.2 - g.centerY j| ≤ 2 * g.halfWidth := by
    rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hc.2.1, hc.2.2]
  have hx2 : (p.1 - g.centerX i) ^ 2 ≤ (2 * g.halfWidth) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.1 - g.centerX i)]) hx
  have hy2 : (p.2 - g.centerY j) ^ 2 ≤ (2 * g.halfWidth) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p.2 - g.centerY j)]) hy
  linarith

/-- Concrete dyadic grid on $[-1, 1] \times [-1, 1]$ with $N = 2^k$ zones per axis. -/
def example1 (k : ℕ) : CartesianGrid where
  halfWidth := 1; numZones := 2 ^ k; halfWidth_pos := one_pos; numZones_pos := Nat.two_pow_pos k

/-- Grid spacing of `CartesianGrid.example1` equals $2 / 2^k$. -/
theorem example1_dx (k : ℕ) : (example1 k).dx = 2 / (2 : ℝ) ^ k := by
  simp only [dx_apply, example1, mul_one, Nat.cast_pow, Nat.cast_ofNat]

end CartesianGrid

/-- Linear Taylor approximation of a surface density around $(x_0, y_0)$:
$\sigma_0 + \delta_x (x - x_0) + \delta_y (y - y_0)$. -/
def linearDensityApprox (σ₀ δx δy x₀ y₀ x y : ℝ) : ℝ :=
  σ₀ + δx * (x - x₀) + δy * (y - y₀)
theorem linearDensityApprox_def (σ₀ δx δy x₀ y₀ : ℝ) : linearDensityApprox σ₀ δx δy x₀ y₀ =
    fun x y ↦ σ₀ + δx * (x - x₀) + δy * (y - y₀) := by rfl
@[simp, grind =] theorem linearDensityApprox_apply (σ₀ δx δy x₀ y₀ x y : ℝ) :
    linearDensityApprox σ₀ δx δy x₀ y₀ x y =
      σ₀ + δx * (x - x₀) + δy * (y - y₀) := by rfl

end Papers.arxiv_1210_1912

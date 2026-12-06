module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_1210_7734.MagneticBerezin

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convolution.Young

/-!
# $L^2$ Boundedness of Magnetic and Phase-Deformed Berezin Transforms (Proposition 3.1 & Eq. (1.7))

This module formalizes the unit-sphere surface area $\Omega_{2n} = 2\pi^n / \Gamma(n)$ and radial
Lebesgue integration on $\mathbb{C}^n$, the $L^1$ normalization and Young $L^2$ contraction of the
magnetic Berezin transform $B_m$, the pointwise domination and $L^2(\mathbb{C}^n, d\gamma_n)$
boundedness of $\mathfrak{B}_m$ (Proposition 3.1, eqs. (3.2)–(3.8)), and the Euclidean Laplacian
symbol of $B_m$ (eq. (1.7)), with counterexamples to the unscaled constants and sign typos in
`arXiv:1210.7734v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1210_7734.sphere_surface_area_complexEuclidean`,
  `Papers.arxiv_1210_7734.integral_radial_norm_sq`,
  `Papers.arxiv_1210_7734.integral_exp_neg_norm_sq_mul_genLaguerre_sq`: surface area
  $\Omega_{2n} = 2\pi^n / \Gamma(n)$, radial integration, and Laguerre norm $\pi^n (n)_m / m!$.
* `Papers.arxiv_1210_7734.magneticBerezinConvKernel`,
  `Papers.arxiv_1210_7734.magneticBerezinCLM`,
  `Papers.arxiv_1210_7734.norm_magneticBerezinCLM_le`: normalized kernel and $L^2$ contraction.
* `Papers.arxiv_1210_7734.deformedBerezin_pointwise_le_magneticBerezin`,
  `Papers.arxiv_1210_7734.deformedBerezinCLM`,
  `Papers.arxiv_1210_7734.norm_deformedBerezinCLM_apply_le`: Proposition 3.1 on $L^2(d\gamma_n)$.
* `Papers.arxiv_1210_7734.deformedBerezinTransform_zero_const_one`,
  `Papers.arxiv_1210_7734.not_deformedBerezinCLM_norm_le_unscaled`,
  `Papers.arxiv_1210_7734.not_magneticBerezin_norm_le_inv_pi_pow`: $\mathfrak{B}_0[1] = (\pi/2)^n$
  and counterexamples to unscaled bounds.
* `Papers.arxiv_1210_7734.euclideanBerezinSymbol`,
  `Papers.arxiv_1210_7734.euclideanBerezinSymbolLiteral`: Euclidean symbol of $B_m$ (eq. (1.7)).

## Source correspondence

* `arXiv:1210.7734v1`, Section 1, eq. (1.7) (`main.tex` line 76): `euclideanBerezinSymbol`.
* `arXiv:1210.7734v1`, Section 3, Proposition 3.1 (`main.tex` lines 264–312, 555–570):
  `deformedBerezin_pointwise_le_magneticBerezin`, `deformedBerezinCLM`,
  `norm_deformedBerezinCLM_apply_le`, `sphere_surface_area_complexEuclidean`.

## Formalization notes

* Proposition 3.1 (`main.tex` line 268, eq. (3.2)) states bound $\frac{m!}{(n)_m}$ via $\pi^{-n}$
  at eq. (3.7) (`main.tex` line 303) and writes $e^{-|\cdot|/2}$ for $e^{-|\cdot|^2/2}$ at eqs.
  (3.5), (3.6) and line 306. Since $B_m$'s kernel has integral $1$, $\|B_m\|_{L^2 \to L^2} \le 1$
  (`not_magneticBerezin_norm_le_inv_pi_pow`) and Proposition 3.1 holds with $\frac{\pi^n m!}{(n)_m}$
  (`norm_deformedBerezinCLM_apply_le`), while $\frac{0!}{(n)_0} = 1$ fails on $\varphi = 1$
  (`not_deformedBerezinCLM_norm_le_unscaled`).
* Eq. (1.7) (`main.tex` line 76) requires $-\Delta_{\mathbb{C}^n}/4 \ge 0$ in the Laguerre sum; at
  $n = m = 1$ on $e^{-\|w\|^2}$ at $0$, $B_1[\psi](0) = 1/4$ matches `euclideanBerezinSymbol`,
  whereas the unnegated formula gives $5/4$
  (`fourierInv_euclideanBerezinSymbolLiteral_ne_magneticBerezinTransform`).
-/

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex
open scoped ENNReal ContDiff Convolution

public section

/-! ### 1. Radial Integration on $\mathbb{C}^n$ and Normalization of the $B_m$ Kernel -/

section RadialAndConvKernel

private lemma finrank_complexEuclidean (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

private lemma image_sq_Ioi : (fun y : ℝ ↦ y ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ sq_pos_of_pos hy,
    fun hu ↦ ⟨√u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩

private lemma monotoneOn_sq_Ioi : MonotoneOn (fun y : ℝ ↦ y ^ 2) (Set.Ioi (0 : ℝ)) :=
  fun _ ha _ _ hab ↦ pow_le_pow_left₀ (Set.mem_Ioi.mp ha).le hab 2

private lemma hasDerivWithinAt_sq_Ioi :
    ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * y) (Set.Ioi 0) y :=
  fun y _ ↦ by simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt

private lemma sq_rpow_sub_one_mul {n : ℕ} [NeZero n] {y : ℝ} (h : ℝ → ℝ) :
    (2 * y) • ((y ^ 2) ^ ((n : ℝ) - 1) * h (y ^ 2)) = 2 * (y ^ (2 * n - 1) * h (y ^ 2)) := by
  have hn1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  have hexp : 2 * (n - 1) + 1 = 2 * n - 1 := by have := NeZero.one_le (n := n); omega
  rw [smul_eq_mul, hn1, Real.rpow_natCast, ← pow_mul]
  calc 2 * y * (y ^ (2 * (n - 1)) * h (y ^ 2))
      = 2 * ((y ^ (2 * (n - 1)) * y) * h (y ^ 2)) := by ring
    _ = 2 * (y ^ (2 * n - 1) * h (y ^ 2)) := by rw [← pow_succ, hexp]

private lemma integral_radial_raw {n : ℕ} [NeZero n] (h : ℝ → ℝ) :
    (∫ z : EuclideanSpace ℂ (Fin n), h (‖z‖ ^ 2)) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real Set.univ / 2) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) * h s := by
  have h1 := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (fun y : ℝ ↦ h (y ^ 2))
  simp only [nsmul_eq_mul, smul_eq_mul] at h1
  rw [← mul_assoc, ← Measure.toSphere_real_apply_univ, finrank_complexEuclidean] at h1
  have h2 := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    hasDerivWithinAt_sq_Ioi monotoneOn_sq_Ioi (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * h s)
  have h3 : (∫ x in Set.Ioi (0 : ℝ), (2 * x) • ((x ^ 2) ^ ((n : ℝ) - 1) * h (x ^ 2))) =
      2 * ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * n - 1) * h (y ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ sq_rpow_sub_one_mul h
  rw [image_sq_Ioi, h3] at h2; rw [h1, h2]; ring

/-- Real surface measure $\Omega_{2n} = 2\pi^n / \Gamma(n)$ of the unit sphere in $\mathbb{C}^n$. -/
theorem sphere_surface_area_real_complexEuclidean {n : ℕ} [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real Set.univ =
      2 * Real.pi ^ n / Real.Gamma (n : ℝ) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hraw := integral_radial_raw (n := n) (fun s : ℝ ↦ Real.exp (-s))
  have hGamma : (∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) * Real.exp (-s)) = Real.Gamma n := by
    rw [Real.Gamma_eq_integral hn]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ mul_comm _ _
  rw [integral_exp_neg_norm_sq, hGamma] at hraw
  exact eq_div_of_mul_eq (Real.Gamma_pos_of_pos hn).ne' (by linarith)

/-- Extended-real surface measure $\Omega_{2n} = 2\pi^n / \Gamma(n)$ of the unit sphere. -/
theorem sphere_surface_area_complexEuclidean {n : ℕ} [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi ^ n / Real.Gamma (n : ℝ)) := by
  rw [← sphere_surface_area_real_complexEuclidean, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Radial norm-square integrability criterion on `EuclideanSpace ℂ (Fin n)` ($n \ge 1$). -/
theorem integrable_radial_norm_sq_iff {n : ℕ} [NeZero n] {h : ℝ → ℝ} :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ h (‖z‖ ^ 2)) volume ↔
      IntegrableOn (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * h s) (Set.Ioi 0) := by
  have h1 := integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℂ (Fin n))))
    (f := fun y : ℝ ↦ h (y ^ 2))
  rw [finrank_complexEuclidean] at h1
  have h2 := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
    hasDerivWithinAt_sq_Ioi monotoneOn_sq_Ioi (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * h s)
  rw [image_sq_Ioi] at h2
  have hcongr : (fun x : ℝ ↦ (2 * x) • ((x ^ 2) ^ ((n : ℝ) - 1) * h (x ^ 2))) =
      fun y : ℝ ↦ (2 : ℝ) * (y ^ (2 * n - 1) • h (y ^ 2)) := by
    ext y; simpa only [smul_eq_mul] using sq_rpow_sub_one_mul h
  have h3 : IntegrableOn (fun x : ℝ ↦ (2 * x) • ((x ^ 2) ^ ((n : ℝ) - 1) * h (x ^ 2)))
      (Set.Ioi 0) ↔ IntegrableOn (fun y : ℝ ↦ y ^ (2 * n - 1) • h (y ^ 2)) (Set.Ioi 0) := by
    rw [hcongr]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _
  exact h1.trans (h3.symm.trans h2.symm)

/-- Radial norm-square Lebesgue integral formula on `EuclideanSpace ℂ (Fin n)` ($n \ge 1$). -/
theorem integral_radial_norm_sq {n : ℕ} [NeZero n] (h : ℝ → ℝ) :
    (∫ z : EuclideanSpace ℂ (Fin n), h (‖z‖ ^ 2)) =
      (Real.pi ^ n / Real.Gamma (n : ℝ)) * ∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) * h s := by
  rw [integral_radial_raw, sphere_surface_area_real_complexEuclidean]; ring

/-- Gaussian-Laguerre $L^2$ norm $\int e^{-\|\xi\|^2} (L_m^{n-1}(\|\xi\|^2))^2 d\nu =
\pi^n (n)_m / m!$. -/
theorem integral_exp_neg_norm_sq_mul_genLaguerre_sq {n : ℕ} [NeZero n] (m : ℕ) :
    (∫ ξ : EuclideanSpace ℂ (Fin n),
        Real.exp (-‖ξ‖ ^ 2) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖ξ‖ ^ 2)) ^ 2) =
      Real.pi ^ n * (pochhammerNat n m / (m.factorial : ℝ)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hG : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn).ne'
  rw [integral_radial_norm_sq (fun s ↦
    Real.exp (-s) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval s) ^ 2)]
  have hlag := Polynomial.integral_genLaguerre_mul (by linarith : -1 < (n : ℝ) - 1) m m
  simp only [↓reduceIte] at hlag
  have hcongr : (∫ s in Set.Ioi (0 : ℝ), s ^ ((n : ℝ) - 1) *
      (Real.exp (-s) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval s) ^ 2)) =
    ∫ s in Set.Ioi (0 : ℝ), (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval s *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval s * (s ^ ((n : ℝ) - 1) * Real.exp (-s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hcongr, hlag, show (n : ℝ) - 1 + (m : ℝ) + 1 = (n : ℝ) + (m : ℝ) by ring,
    pochhammerNat_eq_Gamma_div_Gamma]; field_simp

/-- Normalized nonnegative convolution kernel
$k_{n,m}(z) = \frac{m!}{\pi^n (n)_m} e^{-\|z\|^2} (L_m^{n-1}(\|z\|^2))^2$ of $B_m$. -/
noncomputable def magneticBerezinConvKernel (n m : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m)) * Real.exp (-‖z‖ ^ 2) *
    ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z‖ ^ 2)) ^ 2

theorem magneticBerezinConvKernel_def (n m : ℕ) :
    magneticBerezinConvKernel n m = fun z ↦
      ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m)) * Real.exp (-‖z‖ ^ 2) *
        ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z‖ ^ 2)) ^ 2 := by rfl

theorem magneticBerezinConvKernel_apply (n m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    magneticBerezinConvKernel n m z =
      ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m)) * Real.exp (-‖z‖ ^ 2) *
        ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z‖ ^ 2)) ^ 2 := by rfl

/-- Pointwise nonnegativity $k_{n,m}(z) \ge 0$ for $n \ge 1$. -/
theorem magneticBerezinConvKernel_nonneg {n : ℕ} [NeZero n] (m : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ magneticBerezinConvKernel n m z := by
  rw [magneticBerezinConvKernel_apply]
  exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg Real.pi_pos.le n) (pochhammerNat_pos m).le))
    (Real.exp_pos _).le) (sq_nonneg _)

private lemma continuous_magneticBerezinConvKernel (n m : ℕ) :
    Continuous (magneticBerezinConvKernel n m) := by
  rw [magneticBerezinConvKernel_def]
  exact ((continuous_const.mul (Real.continuous_exp.comp ((continuous_norm.pow 2).neg))).mul
    (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).continuous.comp (continuous_norm.pow 2)).pow 2))

/-- Lebesgue integrability of `magneticBerezinConvKernel n m` on $\mathbb{C}^n$ ($n \ge 1$). -/
theorem integrable_magneticBerezinConvKernel {n : ℕ} [NeZero n] (m : ℕ) :
    Integrable (magneticBerezinConvKernel n m) volume := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hP := Polynomial.integrableOn_poly_mul_laguerreWeight (by linarith : -1 < (n : ℝ) - 1)
    ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m) ^ 2)
  have hrad : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖z‖ ^ 2) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z‖ ^ 2)) ^ 2)
      volume :=
    (integrable_radial_norm_sq_iff (h := fun s ↦
      Real.exp (-s) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval s) ^ 2)).mpr
      (hP.congr_fun (fun s _ ↦ by dsimp only; rw [Polynomial.eval_pow]; ring) measurableSet_Ioi)
  simpa only [magneticBerezinConvKernel_def, mul_assoc] using
    hrad.const_mul ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m))

/-- Unit total integral $\int_{\mathbb{C}^n} k_{n,m}(z) \, d\nu(z) = 1$ for $n \ge 1$. -/
@[simp, grind =]
theorem integral_magneticBerezinConvKernel {n : ℕ} [NeZero n] (m : ℕ) :
    (∫ z : EuclideanSpace ℂ (Fin n), magneticBerezinConvKernel n m z) = 1 := by
  have hpi : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  have hp : pochhammerNat n m ≠ 0 := pochhammerNat_ne_zero m
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp_rw [magneticBerezinConvKernel_apply, mul_assoc, integral_const_mul,
    integral_exp_neg_norm_sq_mul_genLaguerre_sq]; field_simp

/-- Square-integrability of `magneticBerezinConvKernel n m` on $\mathbb{C}^n$ ($n \ge 1$). -/
theorem memLp_two_magneticBerezinConvKernel {n : ℕ} [NeZero n] (m : ℕ) :
    MemLp (magneticBerezinConvKernel n m) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_magneticBerezinConvKernel n m).aestronglyMeasurable]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let P : Polynomial ℝ := (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m) ^ 4
  let c : ℝ := ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m)) ^ 2
  have hdom : IntegrableOn (fun s : ℝ ↦ c * (P.eval s * (s ^ ((n : ℝ) - 1) * Real.exp (-s))))
      (Set.Ioi 0) :=
    (Polynomial.integrableOn_poly_mul_laguerreWeight (by linarith : -1 < (n : ℝ) - 1) P).const_mul c
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * (c * Real.exp (-2 * s) * P.eval s))
      (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (Set.mem_Ioi.mp hs).ne').mul
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        P.continuous).continuousOn
  have hrad : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      c * Real.exp (-2 * ‖z‖ ^ 2) * P.eval (‖z‖ ^ 2)) volume := by
    rw [integrable_radial_norm_sq_iff (h := fun s ↦ c * Real.exp (-2 * s) * P.eval s)]
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
    have hspos : 0 < s := hs
    have hP0 : 0 ≤ P.eval s := by
      dsimp [P]; rw [Polynomial.eval_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    have hexp : Real.exp (-2 * s) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hspos.le _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hP0))]
    calc s ^ ((n : ℝ) - 1) * (c * Real.exp (-2 * s) * P.eval s)
        ≤ s ^ ((n : ℝ) - 1) * (c * Real.exp (-s) * P.eval s) := by
          have : 0 ≤ c := sq_nonneg _; have := Real.rpow_nonneg hspos.le ((n : ℝ) - 1); gcongr
      _ = c * (P.eval s * (s ^ ((n : ℝ) - 1) * Real.exp (-s))) := by ring
  refine hrad.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [c, P]; rw [magneticBerezinConvKernel_apply, Polynomial.eval_pow, mul_pow, mul_pow,
    ← Real.exp_nat_mul, ← pow_mul]; ring_nf

end RadialAndConvKernel

/-! ### 2. Young's $L^2$ Convolution Contraction for $B_m$ -/

section ClassicalBerezinBoundedness

/-- Convolution representation $B_m[\psi] = k_{n,m} \ast \psi$ on $\mathbb{C}^n$. -/
theorem magneticBerezinTransform_eq_convolution (n m : ℕ) (ψ : EuclideanSpace ℂ (Fin n) → ℂ) :
    magneticBerezinTransform n m ψ =
      (fun z ↦ (magneticBerezinConvKernel n m z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψ := by
  ext z; rw [convolution_mul_swap, magneticBerezinTransform_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
    dsimp only; rw [magneticBerezinConvKernel_apply]; push_cast; ring)

private lemma aestronglyMeasurable_ofReal_convKernel (n m : ℕ) :
    AEStronglyMeasurable
      (fun z : EuclideanSpace ℂ (Fin n) ↦ (magneticBerezinConvKernel n m z : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_magneticBerezinConvKernel n m)).aestronglyMeasurable

private lemma eLpNorm_one_ofReal_convKernel {n : ℕ} [NeZero n] (m : ℕ) :
    eLpNorm (fun z : EuclideanSpace ℂ (Fin n) ↦ (magneticBerezinConvKernel n m z : ℂ)) 1 volume =
      1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_ofReal_convKernel n m)]
  have hc : (fun z ↦ ‖(magneticBerezinConvKernel n m z : ℂ)‖ₑ) =
      fun z ↦ ENNReal.ofReal (magneticBerezinConvKernel n m z) := by
    ext z; rw [← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (magneticBerezinConvKernel_nonneg m z)]
  rw [hc, ← ofReal_integral_eq_lintegral_ofReal (integrable_magneticBerezinConvKernel m)
    (Filter.Eventually.of_forall (magneticBerezinConvKernel_nonneg m)),
    integral_magneticBerezinConvKernel, ENNReal.ofReal_one]

/-- Young's $L^2$ seminorm contraction $\|B_m[\psi]\|_{L^2(d\nu)} \le \|\psi\|_{L^2(d\nu)}$. -/
theorem eLpNorm_magneticBerezinTransform_le {n : ℕ} [NeZero n] (m : ℕ)
    {ψ : EuclideanSpace ℂ (Fin n) → ℂ} (hψ : AEStronglyMeasurable ψ volume) :
    eLpNorm (magneticBerezinTransform n m ψ) 2 volume ≤ eLpNorm ψ 2 volume := by
  rw [magneticBerezinTransform_eq_convolution]
  calc eLpNorm ((fun z ↦ (magneticBerezinConvKernel n m z : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,
        volume] ψ) 2 volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ *
          eLpNorm (fun z ↦ (magneticBerezinConvKernel n m z : ℂ)) 1 volume * eLpNorm ψ 2 volume :=
        eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ)
          (aestronglyMeasurable_ofReal_convKernel n m) hψ (by norm_num)
    _ ≤ 1 * 1 * eLpNorm ψ 2 volume := by
        rw [eLpNorm_one_ofReal_convKernel]; gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))
    _ = eLpNorm ψ 2 volume := by simp

/-- $B_m$ preserves $L^2(\mathbb{C}^n, d\nu)$ for $n \ge 1$. -/
theorem memLp_magneticBerezinTransform {n : ℕ} [NeZero n] (m : ℕ)
    {ψ : EuclideanSpace ℂ (Fin n) → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (magneticBerezinTransform n m ψ) 2 volume :=
  memLp_iff.mpr ((eLpNorm_magneticBerezinTransform_le m hψ.aestronglyMeasurable).trans_lt
    hψ.eLpNorm_lt_top)

private lemma holderConjugate_two_two : ENNReal.HolderConjugate 2 2 :=
  ENNReal.holderConjugate_coe_iff.mpr (NNReal.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)

private lemma convExists_magneticBerezin {n : ℕ} [NeZero n] (m : ℕ)
    {ψ : EuclideanSpace ℂ (Fin n) → ℂ} (hψ : MemLp ψ 2 volume) :
    ConvolutionExists (fun z ↦ (magneticBerezinConvKernel n m z : ℂ)) ψ
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
  have : ENNReal.HolderConjugate 2 2 := holderConjugate_two_two
  exact ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
    (Complex.ofRealCLM.comp_memLp' (memLp_two_magneticBerezinConvKernel m)) hψ

private lemma magneticBerezin_toLp_add {n : ℕ} [NeZero n] (m : ℕ)
    (ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    (memLp_magneticBerezinTransform m (Lp.memLp (ψ₁ + ψ₂))).toLp _ =
      (memLp_magneticBerezinTransform m (Lp.memLp ψ₁)).toLp _ +
        (memLp_magneticBerezinTransform m (Lp.memLp ψ₂)).toLp _ := by
  refine Lp.ext <| (MemLp.coeFn_toLp _).trans <| .trans ?_ (Lp.coeFn_add _ _).symm
  have hc : magneticBerezinTransform n m (ψ₁ + ψ₂ : Lp ℂ 2 volume) =
      magneticBerezinTransform n m ((ψ₁ : _ → ℂ) + (ψ₂ : _ → ℂ)) := by
    rw [magneticBerezinTransform_eq_convolution, magneticBerezinTransform_eq_convolution]
    exact convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) .rfl (Lp.coeFn_add ψ₁ ψ₂)
  rw [hc, magneticBerezinTransform_eq_convolution,
    (convExists_magneticBerezin m (Lp.memLp ψ₁)).distrib_add
      (convExists_magneticBerezin m (Lp.memLp ψ₂)),
    ← magneticBerezinTransform_eq_convolution, ← magneticBerezinTransform_eq_convolution]
  exact (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm

private lemma magneticBerezin_toLp_smul {n : ℕ} [NeZero n] (m : ℕ) (c : ℂ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    (memLp_magneticBerezinTransform m (Lp.memLp (c • ψ))).toLp _ =
      c • (memLp_magneticBerezinTransform m (Lp.memLp ψ)).toLp _ := by
  refine Lp.ext <| (MemLp.coeFn_toLp _).trans <| .trans ?_ (Lp.coeFn_smul c _).symm
  have hc : magneticBerezinTransform n m (c • ψ : Lp ℂ 2 volume) =
      c • magneticBerezinTransform n m (ψ : _ → ℂ) := by
    rw [magneticBerezinTransform_eq_convolution, magneticBerezinTransform_eq_convolution,
      ← convolution_smul]
    exact convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) .rfl (Lp.coeFn_smul c ψ)
  rw [hc]; exact (MemLp.coeFn_toLp _).symm.const_smul c

private lemma magneticBerezin_toLp_norm_le {n : ℕ} [NeZero n] (m : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    ‖(memLp_magneticBerezinTransform m (Lp.memLp ψ)).toLp _‖ ≤ 1 * ‖ψ‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top ψ).ne ?_
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_magneticBerezinTransform m (Lp.memLp ψ)))]
  exact eLpNorm_magneticBerezinTransform_le m (Lp.aestronglyMeasurable ψ)

/-- Bundled continuous linear operator $B_m : L^2(\mathbb{C}^n) \to L^2(\mathbb{C}^n)$. -/
noncomputable def magneticBerezinCLM (n m : ℕ) [NeZero n] :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_magneticBerezinTransform m (Lp.memLp ψ)).toLp _
      map_add' := magneticBerezin_toLp_add m
      map_smul' := fun c ψ ↦ by rw [RingHom.id_apply]; exact magneticBerezin_toLp_smul m c ψ }
    1 (magneticBerezin_toLp_norm_le m)

/-- Almost-everywhere coercion of `magneticBerezinCLM n m ψ` to `magneticBerezinTransform n m ψ`. -/
@[simp]
theorem coeFn_magneticBerezinCLM {n : ℕ} [NeZero n] (m : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    (magneticBerezinCLM n m ψ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      magneticBerezinTransform n m ψ :=
  MemLp.coeFn_toLp (memLp_magneticBerezinTransform m (Lp.memLp ψ))

/-- Operator norm bound $\|B_m\|_{L^2 \to L^2} \le 1$ for $n \ge 1$. -/
theorem norm_magneticBerezinCLM_le {n : ℕ} [NeZero n] (m : ℕ) : ‖magneticBerezinCLM n m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- $L^2$ contraction $\|B_m \psi\|_{L^2(d\nu)} \le \|\psi\|_{L^2(d\nu)}$ for $n \ge 1$. -/
theorem norm_magneticBerezinCLM_apply_le {n : ℕ} [NeZero n] (m : ℕ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) :
    ‖magneticBerezinCLM n m ψ‖ ≤ ‖ψ‖ := by
  simpa only [one_mul] using
    (magneticBerezinCLM n m).le_of_opNorm_le (norm_magneticBerezinCLM_le m) ψ

private lemma norm_sq_lp_two {n : ℕ} {μ : Measure (EuclideanSpace ℂ (Fin n))} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ z, ‖(f : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

/-- Exact evaluation $B_0[e^{-\|\cdot\|^2}](z) = 2^{-n} e^{-\|z\|^2 / 2}$ on $\mathbb{C}^n$. -/
theorem magneticBerezinTransform_zero_gaussian {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    magneticBerezinTransform n 0 (fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) z =
      (((2 : ℝ) ^ n)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) : ℝ) := by
  have hsq : ∀ w : EuclideanSpace ℂ (Fin n),
      -‖z - w‖ ^ 2 + -‖w‖ ^ 2 = -‖z‖ ^ 2 / 2 + -(2 : ℝ) * ‖w - (1 / 2 : ℝ) • z‖ ^ 2 := fun w ↦ by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), real_inner_comm z w]; ring
  rw [magneticBerezinTransform_apply, pochhammerNat_zero_right, Nat.factorial_zero, Nat.cast_one,
    mul_one, Polynomial.genLaguerre_zero, one_div]
  have hc : (fun w : EuclideanSpace ℂ (Fin n) ↦
      (((Real.exp (-‖z - w‖ ^ 2) * (Polynomial.eval (‖z - w‖ ^ 2) 1) ^ 2 : ℝ) : ℂ) *
        (Real.exp (-‖w‖ ^ 2) : ℂ))) = fun w ↦ (((Real.exp (-‖z‖ ^ 2 / 2) *
          Real.exp (-(2 : ℝ) * ‖w - (1 / 2 : ℝ) • z‖ ^ 2) : ℝ) : ℂ)) := by
    ext w; simp only [Polynomial.eval_one, one_pow, mul_one, ← Complex.ofReal_mul, ← Real.exp_add,
      hsq w]
  rw [hc, integral_complex_ofReal, integral_const_mul,
    integral_sub_right_eq_self (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-(2 : ℝ) * ‖w‖ ^ 2))
      ((1 / 2 : ℝ) • z),
    integral_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 2), ← Complex.ofReal_mul]
  have : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  congr 1; rw [div_pow]; field_simp

/-- Counterexample to the literal $\pi^{-n}$ factor in `main.tex` line 303 on
$\psi(w) = e^{-\|w\|^2}$. -/
theorem not_magneticBerezin_norm_le_inv_pi_pow {n : ℕ} [NeZero n] :
    ∃ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))),
      ψ ≠ 0 ∧ ¬ ‖magneticBerezinCLM n 0 ψ‖ ≤ (Real.pi ^ n)⁻¹ * ‖ψ‖ := by
  have hr : MemLp (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2)) 2 volume := by
    have hcont : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2)) := by fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    exact (integrable_exp_neg_mul_norm_sq (n := n) (by norm_num : (0 : ℝ) < 2)).congr
      (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [← Real.exp_nat_mul]; congr 1; ring)
  have hmem : MemLp (fun w : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hr
  let ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) := hmem.toLp _
  have hψ_sq : ‖ψ‖ ^ 2 = (Real.pi / 2) ^ n := by
    rw [norm_sq_lp_two]
    refine (integral_congr_ae ((MemLp.coeFn_toLp hmem).mono fun w hw ↦ ?_)).trans
      (integral_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 2))
    rw [hw, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  have hB_sq : ‖magneticBerezinCLM n 0 ψ‖ ^ 2 = (Real.pi / 4) ^ n := by
    rw [norm_sq_lp_two]
    have hae : (magneticBerezinCLM n 0 ψ : _ → ℂ) =ᵐ[volume]
        fun z ↦ ((((2 : ℝ) ^ n)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := by
      refine (coeFn_magneticBerezinCLM 0 ψ).trans ?_
      have heq : magneticBerezinTransform n 0 ψ =
          magneticBerezinTransform n 0 (fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) := by
        rw [magneticBerezinTransform_eq_convolution, magneticBerezinTransform_eq_convolution]
        exact convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) .rfl (MemLp.coeFn_toLp hmem)
      rw [heq]; exact Filter.Eventually.of_forall fun z ↦ magneticBerezinTransform_zero_gaussian z
    have hint : (∫ z : EuclideanSpace ℂ (Fin n), ‖(magneticBerezinCLM n 0 ψ : _ → ℂ) z‖ ^ 2) =
        (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∫ z : EuclideanSpace ℂ (Fin n), Real.exp (-‖z‖ ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
      have hz' : (magneticBerezinCLM n 0 ψ : _ → ℂ) z =
          ((((2 : ℝ) ^ n)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2) : ℝ) : ℂ) := hz
      dsimp only; rw [hz', Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two n))
          (Real.exp_pos _).le), mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [hint, integral_exp_neg_norm_sq, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, ← inv_pow,
      ← mul_pow]; congr 1; ring
  refine ⟨ψ, fun h0 ↦ ?_, fun hle ↦ ?_⟩
  · have : (0 : ℝ) < (Real.pi / 2) ^ n := pow_pos (by linarith [Real.pi_gt_three]) n
    rw [← hψ_sq, h0, norm_zero, sq, mul_zero] at this; exact lt_irrefl 0 this
  · have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hB_sq, mul_pow, hψ_sq] at hsq_le
    have hrew : ((Real.pi ^ n)⁻¹) ^ 2 * (Real.pi / 2) ^ n = (1 / (2 * Real.pi)) ^ n := by
      have : Real.pi ≠ 0 := Real.pi_pos.ne'
      rw [← inv_pow, ← pow_mul, mul_comm n 2, pow_mul, inv_pow, ← mul_pow]; congr 1; field_simp
    have hbase : 1 / (2 * Real.pi) < Real.pi / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
    linarith [pow_lt_pow_left₀ hbase (by positivity) (NeZero.ne n)]

end ClassicalBerezinBoundedness

/-! ### 3. Pointwise Domination (Eqs. (3.3)–(3.5)) and Proposition 3.1 -/

section Proposition31

private noncomputable def deformedIntegrand (n m : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
    ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) * φ w

private lemma norm_smul_deformedIntegrand_le {n : ℕ} [NeZero n] (m : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z w : EuclideanSpace ℂ (Fin n)) :
    Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖) ≤
      (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
        (magneticBerezinConvKernel n m (z - w) * (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖)) := by
  have : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
  have : pochhammerNat n m ≠ 0 := pochhammerNat_ne_zero m
  rw [deformedIntegrand, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
    Complex.norm_exp, sub_re, ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), magneticBerezinConvKernel_apply]
  have hexp : Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2) *
      Real.exp ((askourInner z w).re - ‖z - w‖ ^ 2) ≤
      Real.exp (-‖z - w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [re_askourInner_le_half_add_norm_sq z w])
  have hcoeff : ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 =
      (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
        ((m.factorial : ℝ) / (Real.pi ^ n * pochhammerNat n m)) := by field_simp
  set L := ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2
  have hL0 : 0 ≤ L := sq_nonneg _
  calc Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        (Real.exp (-‖w‖ ^ 2) * (Real.exp ((askourInner z w).re - ‖z - w‖ ^ 2) * L * ‖φ w‖)))
      = ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
          ((Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2) *
            Real.exp ((askourInner z w).re - ‖z - w‖ ^ 2)) * (L * ‖φ w‖)) := by ring
    _ ≤ ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
          ((Real.exp (-‖z - w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / 2)) * (L * ‖φ w‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp (mul_nonneg hL0 (norm_nonneg _))) (sq_nonneg _)
    _ = _ := by rw [hcoeff]; ring

private lemma memLp_two_gaussianWeight_mul_norm {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n)) :
    MemLp (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖) 2 volume := by
  have hφv := (hφ.aestronglyMeasurable.mono_ac
    (volume_absolutelyContinuous_complexGaussianMeasure n)).norm
  have hwm : AEStronglyMeasurable (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / 2))
      volume :=
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)).aestronglyMeasurable
  refine (memLp_two_complexGaussianMeasure_iff.mp hφ).norm.congr_norm (hwm.mul hφv)
    (Filter.Eventually.of_forall fun w ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))])

private lemma integrable_convKernel_mul_gaussianWeight {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n))
    (z : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun w ↦ magneticBerezinConvKernel n m (z - w) *
      (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖)) volume := by
  have : ENNReal.HolderConjugate 2 2 := holderConjugate_two_two
  exact (ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ)
    (memLp_two_magneticBerezinConvKernel m)
    (memLp_two_gaussianWeight_mul_norm hφ) z).integrable_swap

private lemma integrable_deformedIntegrand {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n))
    (z : EuclideanSpace ℂ (Fin n)) :
    Integrable (deformedIntegrand n m φ z) (complexGaussianMeasure n) := by
  rw [integrable_complexGaussianMeasure_iff]
  let a : ℝ := Real.exp (-‖z‖ ^ 2 / 2) * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2
  have ha : 0 < a := mul_pos (Real.exp_pos _) (sq_pos_of_pos
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pochhammerNat_pos m)))
  refine ((integrable_convKernel_mul_gaussianWeight m hφ z).const_mul
    (a⁻¹ * (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m))).mono' ?_
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · have hφv := hφ.aestronglyMeasurable.mono_ac
      (volume_absolutelyContinuous_complexGaussianMeasure n)
    have h1 : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦ askourInner z w := by
      simp_rw [askourInner_apply]; fun_prop
    have hcont : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦
        Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
          ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) := by
      fun_prop
    exact (Real.continuous_exp.comp
      ((continuous_norm.pow 2).neg)).aestronglyMeasurable.smul (hcont.aestronglyMeasurable.mul hφv)
  · have hpt := norm_smul_deformedIntegrand_le m φ z w
    rw [← mul_assoc] at hpt
    calc ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖
        = a⁻¹ * (a * ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖) := by
            rw [inv_mul_cancel_left₀ ha.ne']
      _ ≤ a⁻¹ * ((Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
            (magneticBerezinConvKernel n m (z - w) * (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖))) :=
            mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr ha.le)
      _ = _ := by ring

/-- Pointwise domination (`main.tex` eq. (3.5)): $e^{-\|z\|^2 / 2} \|\mathfrak{B}_m[\varphi](z)\|
\le \frac{\pi^n m!}{(n)_m} \mathrm{Re}\,B_m[e^{-\|\cdot\|^2 / 2} \|\varphi\|](z)$. -/
theorem deformedBerezin_pointwise_le_magneticBerezin {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n))
    (z : EuclideanSpace ℂ (Fin n)) :
    Real.exp (-‖z‖ ^ 2 / 2) * ‖deformedBerezinTransform n m φ z‖ ≤
      (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
        (magneticBerezinTransform n m
          (fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖ : ℝ) : ℂ)) z).re := by
  have hIntL :=
    (integrable_complexGaussianMeasure_iff.mp (integrable_deformedIntegrand m hφ z)).norm
  have hIntLc : Integrable (fun w ↦ Real.exp (-‖z‖ ^ 2 / 2) *
      (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖)) volume :=
    (hIntL.const_mul (Real.exp (-‖z‖ ^ 2 / 2) *
      ((m.factorial : ℝ) / pochhammerNat n m) ^ 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hB_re : (magneticBerezinTransform n m
      (fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖ : ℝ) : ℂ)) z).re =
      ∫ w, magneticBerezinConvKernel n m (z - w) * (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖) := by
    rw [magneticBerezinTransform_eq_convolution, convolution_mul_swap]
    have hc : (fun w ↦ (magneticBerezinConvKernel n m (z - w) : ℂ) *
        ((Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖ : ℝ) : ℂ)) =
        fun w ↦ ((magneticBerezinConvKernel n m (z - w) *
          (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖) : ℝ) : ℂ) := by ext w; push_cast; rfl
    rw [hc, integral_complex_ofReal, Complex.ofReal_re]
  rw [deformedBerezinTransform_apply, integral_complexGaussianMeasure, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hB_re]
  change Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
    ‖∫ w, Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖) ≤ _
  calc Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        ‖∫ w, Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖)
      ≤ Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
          ∫ w, ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖) := by
        gcongr; exact norm_integral_le_integral_norm _
    _ = ∫ w, Real.exp (-‖z‖ ^ 2 / 2) * (((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
          ‖Real.exp (-‖w‖ ^ 2) • deformedIntegrand n m φ z w‖) := by
        rw [← mul_assoc, ← integral_const_mul]; simp_rw [mul_assoc]
    _ ≤ ∫ w, (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          (magneticBerezinConvKernel n m (z - w) * (Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖)) :=
        integral_mono hIntLc ((integrable_convKernel_mul_gaussianWeight m hφ z).const_mul _)
          (norm_smul_deformedIntegrand_le m φ z)
    _ = _ := integral_const_mul _ _

/-- Norm form of `deformedBerezin_pointwise_le_magneticBerezin`. -/
theorem deformedBerezin_pointwise_le_norm_magneticBerezin {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n))
    (z : EuclideanSpace ℂ (Fin n)) :
    Real.exp (-‖z‖ ^ 2 / 2) * ‖deformedBerezinTransform n m φ z‖ ≤
      (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
        ‖magneticBerezinTransform n m
          (fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖ : ℝ) : ℂ)) z‖ :=
  (deformedBerezin_pointwise_le_magneticBerezin m hφ z).trans <|
    mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le n) (Nat.cast_nonneg _))
        (pochhammerNat_pos m).le)

private lemma aestronglyMeasurable_deformedBerezin {n : ℕ} (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : AEStronglyMeasurable φ (complexGaussianMeasure n)) :
    AEStronglyMeasurable (deformedBerezinTransform n m φ) volume := by
  have hφv := hφ.mono_ac (volume_absolutelyContinuous_complexGaussianMeasure n)
  let F : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) → ℂ := fun p ↦
    ((Real.exp (-‖p.2‖ ^ 2) : ℝ) : ℂ) *
      (Complex.exp (askourInner p.1 p.2 - ((‖p.1 - p.2‖ ^ 2 : ℝ) : ℂ)) *
        ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖p.1 - p.2‖ ^ 2)) ^ 2 : ℝ) : ℂ))
  have hF : Continuous F := by
    have : Continuous fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        askourInner p.1 p.2 := by simp_rw [askourInner_apply]; fun_prop
    dsimp [F]; fun_prop
  have hprod := (hF.aestronglyMeasurable (μ := volume.prod volume)).mul
    (hφv.comp_snd (μ := volume))
  have hc : deformedBerezinTransform n m φ = fun z ↦
      ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) * ∫ w, F (z, w) * φ w := by
    ext z; rw [deformedBerezinTransform_apply, integral_complexGaussianMeasure_complex]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by dsimp [F]; ring)
  rw [hc]; exact aestronglyMeasurable_const.mul hprod.integral_prod_right'

/-- Repaired Proposition 3.1 ($eLpNorm$ form): $\|\mathfrak{B}_m[\varphi]\|_{L^2(d\gamma_n)} \le
\frac{\pi^n m!}{(n)_m} \|\varphi\|_{L^2(d\gamma_n)}$. -/
theorem eLpNorm_deformedBerezinTransform_le {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n)) :
    eLpNorm (deformedBerezinTransform n m φ) 2 (complexGaussianMeasure n) ≤
      ENNReal.ofReal (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
        eLpNorm φ 2 (complexGaussianMeasure n) := by
  let C : ℝ := Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le n) (Nat.cast_nonneg _))
    (pochhammerNat_pos m).le
  let ψ : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) * ‖φ w‖ : ℝ) : ℂ)
  have hφv := hφ.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_complexGaussianMeasure n)
  have hw_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖z‖ ^ 2 / 2)) volume :=
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)).aestronglyMeasurable
  have hψ_meas := Complex.continuous_ofReal.comp_aestronglyMeasurable (hw_meas.mul hφv.norm)
  have hBmeas := aestronglyMeasurable_deformedBerezin m hφ.aestronglyMeasurable
  rw [eLpNorm_two_complexGaussianMeasure hBmeas, eLpNorm_two_complexGaussianMeasure hφv]
  have hpt : eLpNorm (fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) • deformedBerezinTransform n m φ z) 2
      volume ≤ eLpNorm (C • magneticBerezinTransform n m ψ) 2 volume := by
    refine eLpNorm_mono (hw_meas.smul hBmeas) fun z ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul,
      Real.norm_of_nonneg hC]
    exact deformedBerezin_pointwise_le_norm_magneticBerezin m hφ z
  have hψ_norm : eLpNorm ψ 2 volume =
      eLpNorm (fun w ↦ Real.exp (-‖w‖ ^ 2 / 2) • φ w) 2 volume := by
    refine eLpNorm_congr_norm_ae hψ_meas (hw_meas.smul hφv)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [ψ]; rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  calc eLpNorm (fun z ↦ Real.exp (-‖z‖ ^ 2 / 2) • deformedBerezinTransform n m φ z) 2 volume
      ≤ eLpNorm (C • magneticBerezinTransform n m ψ) 2 volume := hpt
    _ = ENNReal.ofReal C * eLpNorm (magneticBerezinTransform n m ψ) 2 volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC]
    _ ≤ ENNReal.ofReal C * eLpNorm ψ 2 volume := by
        gcongr; exact eLpNorm_magneticBerezinTransform_le m hψ_meas
    _ = _ := by rw [hψ_norm]

/-- $\mathfrak{B}_m$ preserves $L^2(\mathbb{C}^n, d\gamma_n)$ for $n \ge 1$. -/
theorem memLp_deformedBerezinTransform {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : MemLp φ 2 (complexGaussianMeasure n)) :
    MemLp (deformedBerezinTransform n m φ) 2 (complexGaussianMeasure n) :=
  memLp_iff.mpr ((eLpNorm_deformedBerezinTransform_le m hφ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top))

private lemma deformedBerezin_toLp_add {n : ℕ} [NeZero n] (m : ℕ)
    (φ₁ φ₂ : Lp ℂ 2 (complexGaussianMeasure n)) :
    (memLp_deformedBerezinTransform m (Lp.memLp (φ₁ + φ₂))).toLp _ =
      (memLp_deformedBerezinTransform m (Lp.memLp φ₁)).toLp _ +
        (memLp_deformedBerezinTransform m (Lp.memLp φ₂)).toLp _ := by
  refine Lp.ext <| (MemLp.coeFn_toLp _).trans <| .trans (.of_eq <| funext fun z ↦ ?_)
    (((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm)
  dsimp only [Pi.add_apply]
  rw [deformedBerezinTransform_apply, deformedBerezinTransform_apply,
    deformedBerezinTransform_apply, ← mul_add]; congr 1
  change ∫ w, deformedIntegrand n m (φ₁ + φ₂ : Lp ℂ 2 _) z w ∂_ =
    (∫ w, deformedIntegrand n m φ₁ z w ∂_) + ∫ w, deformedIntegrand n m φ₂ z w ∂_
  rw [← integral_add (integrable_deformedIntegrand m (Lp.memLp φ₁) z)
    (integrable_deformedIntegrand m (Lp.memLp φ₂) z)]
  refine integral_congr_ae ((Lp.coeFn_add φ₁ φ₂).mono fun w hw ↦ ?_)
  have hw' : (φ₁ + φ₂ : Lp ℂ 2 (complexGaussianMeasure n)) w =
      (φ₁ : _ → ℂ) w + (φ₂ : _ → ℂ) w := hw
  dsimp only [Pi.add_apply, deformedIntegrand]; rw [hw', mul_add]

private lemma deformedBerezin_toLp_smul {n : ℕ} [NeZero n] (m : ℕ) (c : ℂ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    (memLp_deformedBerezinTransform m (Lp.memLp (c • φ))).toLp _ =
      c • (memLp_deformedBerezinTransform m (Lp.memLp φ)).toLp _ := by
  refine Lp.ext <| (MemLp.coeFn_toLp _).trans <| .trans (.of_eq <| funext fun z ↦ ?_)
    (((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [deformedBerezinTransform_apply, deformedBerezinTransform_apply,
    ← mul_left_comm _ c, ← integral_const_mul c]; congr 1
  refine integral_congr_ae ((Lp.coeFn_smul c φ).mono fun w hw ↦ ?_)
  have hw' : (c • φ : Lp ℂ 2 (complexGaussianMeasure n)) w = c * (φ : _ → ℂ) w := hw
  dsimp only; rw [hw']; ring

private lemma deformedBerezin_toLp_norm_le {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ‖(memLp_deformedBerezinTransform m (Lp.memLp φ)).toLp _‖ ≤
      (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) * ‖φ‖ := by
  let C : ℝ := Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le n) (Nat.cast_nonneg _))
    (pochhammerNat_pos m).le
  have hmem := memLp_deformedBerezinTransform m (Lp.memLp φ)
  change ‖hmem.toLp _‖ ≤ C * ‖φ‖
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top φ).ne) ?_
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp hmem)]
  exact eLpNorm_deformedBerezinTransform_le m (Lp.memLp φ)

/-- Bundled continuous linear operator $\mathfrak{B}_m : L^2(\mathbb{C}^n, d\gamma_n) \to
L^2(\mathbb{C}^n, d\gamma_n)$ for $n \ge 1$. -/
noncomputable def deformedBerezinCLM (n m : ℕ) [NeZero n] :
    Lp ℂ 2 (complexGaussianMeasure n) →L[ℂ] Lp ℂ 2 (complexGaussianMeasure n) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_deformedBerezinTransform m (Lp.memLp φ)).toLp _
      map_add' := deformedBerezin_toLp_add m
      map_smul' := fun c φ ↦ by rw [RingHom.id_apply]; exact deformedBerezin_toLp_smul m c φ }
    (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) (deformedBerezin_toLp_norm_le m)

/-- Almost-everywhere coercion of `deformedBerezinCLM n m φ`. -/
@[simp]
theorem coeFn_deformedBerezinCLM {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    (deformedBerezinCLM n m φ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      deformedBerezinTransform n m φ :=
  MemLp.coeFn_toLp (memLp_deformedBerezinTransform m (Lp.memLp φ))

/-- Operator norm bound $\|\mathfrak{B}_m\|_{L^2(d\gamma_n) \to L^2(d\gamma_n)} \le
\frac{\pi^n m!}{(n)_m}$ for $n \ge 1$. -/
theorem norm_deformedBerezinCLM_le {n : ℕ} [NeZero n] (m : ℕ) :
    ‖deformedBerezinCLM n m‖ ≤ Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m :=
  LinearMap.mkContinuous_norm_le _
    (div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le n) (Nat.cast_nonneg _))
      (pochhammerNat_pos m).le) _

/-- Repaired Proposition 3.1 (`Lp` norm bound): $\|\mathfrak{B}_m \varphi\|_{L^2(d\gamma_n)} \le
\frac{\pi^n m!}{(n)_m} \|\varphi\|_{L^2(d\gamma_n)}$ for $n \ge 1$. -/
theorem norm_deformedBerezinCLM_apply_le {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ‖deformedBerezinCLM n m φ‖ ≤ (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) * ‖φ‖ :=
  (deformedBerezinCLM n m).le_of_opNorm_le (norm_deformedBerezinCLM_le m) φ

end Proposition31

/-! ### 4. Exact Ground-State Evaluation and Counterexample to Unscaled Proposition 3.1 -/

section Proposition31Counterexample

/-- Exact evaluation $\mathfrak{B}_0[1](z) = (\pi / 2)^n$ at $m = 0$ on $\mathbb{C}^n$. -/
theorem deformedBerezinTransform_zero_const_one {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    deformedBerezinTransform n 0 (fun _ ↦ 1) z = (((Real.pi / 2) ^ n : ℝ) : ℂ) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)).trans
    (complexEuclideanRealEquiv n).symm.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin n × Fin 2)).trans (LinearIsometryEquiv.measurePreserving _)
  let c : Fin n × Fin 2 → ℂ := fun p ↦
    if p.2 = 0 then 3 * ((z p.1).re : ℂ) + I * ((z p.1).im : ℂ)
    else 3 * ((z p.1).im : ℂ) - I * ((z p.1).re : ℂ)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [deformedBerezinTransform_apply, pochhammerNat_zero_right, Nat.factorial_zero, Nat.cast_one,
    div_one, one_pow, Complex.ofReal_one, one_mul, Polynomial.genLaguerre_zero,
    integral_complexGaussianMeasure_complex, ← hmp.integral_comp' (f := e)]
  have hnorm_real (u : EuclideanSpace ℂ (Fin n)) :
      ‖u‖ ^ 2 = ∑ j : Fin n, ((u j).re ^ 2 + (u j).im ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hexp_eq (v : Fin n × Fin 2 → ℝ) :
      Complex.exp (askourInner z (e v) - ((‖z - e v‖ ^ 2 : ℝ) : ℂ)) *
          ((((Polynomial.eval (‖z - e v‖ ^ 2) (1 : Polynomial ℝ)) ^ 2 : ℝ) : ℂ)) * 1 *
          (Real.exp (-‖e v‖ ^ 2) : ℂ) =
        Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-(2 : ℂ) * ∑ p : Fin n × Fin 2, (v p : ℂ) ^ 2 +
            ∑ p : Fin n × Fin 2, c p * (v p : ℂ)) := by
    simp only [Polynomial.eval_one, one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_exp,
      Complex.ofReal_neg, ← Complex.exp_add]; congr 1
    have hej (j : Fin n) : e v j = (v (j, 0) : ℂ) + (v (j, 1) : ℂ) * I :=
      complexEuclideanRealEquiv_symm_apply (WithLp.toLp 2 v) j
    have he_re (j : Fin n) : (e v j).re = v (j, 0) := by simp [hej j]
    have he_im (j : Fin n) : (e v j).im = v (j, 1) := by simp [hej j]
    have hsub_re (j : Fin n) : ((z - e v) j).re = (z j).re - v (j, 0) := by
      rw [PiLp.sub_apply, sub_re, he_re]
    have hsub_im (j : Fin n) : ((z - e v) j).im = (z j).im - v (j, 1) := by
      rw [PiLp.sub_apply, sub_im, he_im]
    have hinn : askourInner z (e v) = ∑ j : Fin n,
        ((((z j).re : ℂ) + ((z j).im : ℂ) * I) * ((v (j, 0) : ℂ) - (v (j, 1) : ℂ) * I)) := by
      rw [askourInner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * I := (Complex.re_add_im (z j)).symm
      rw [hej j, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      conv_lhs => rw [hzj]
      ring
    rw [hinn, hnorm_real (z - e v), hnorm_real (e v), hnorm_real z, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]; push_cast
    simp only [he_re, he_im, hsub_re, hsub_im, Fin.sum_univ_two, c, h10, ↓reduceIte,
      Complex.ofReal_sub, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring_nf; simp only [I_sq]; ring
  simp_rw [hexp_eq, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sum_add (by norm_num : 0 < (2 : ℂ).re) c]
  have hcsq : (∑ p : Fin n × Fin 2, c p ^ 2) / (4 * (2 : ℂ)) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hsum : (∑ p : Fin n × Fin 2, c p ^ 2) = (8 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm_real z, Fintype.sum_prod_type]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.sum_univ_two, c, h10, ↓reduceIte]; ring_nf; simp only [I_sq]; ring
    rw [hsum]; ring
  have hcard : (Fintype.card (Fin n × Fin 2) : ℂ) / 2 = (n : ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  rw [hcsq, hcard, Complex.cpow_natCast, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]; push_cast; rfl

/-- Counterexample to the unscaled Proposition 3.1 inequality in `main.tex` line 268 at $m = 0,
\varphi = 1$. -/
theorem not_deformedBerezinCLM_norm_le_unscaled {n : ℕ} [NeZero n] :
    ∃ φ : Lp ℂ 2 (complexGaussianMeasure n),
      φ ≠ 0 ∧
        ¬ ‖deformedBerezinCLM n 0 φ‖ ≤ ((0 : ℕ).factorial : ℝ) / pochhammerNat n 0 * ‖φ‖ := by
  have hmem : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 (complexGaussianMeasure n) :=
    memLp_const (1 : ℂ)
  let φ : Lp ℂ 2 (complexGaussianMeasure n) := hmem.toLp _
  have hcoe : (φ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n] fun _ ↦ (1 : ℂ) :=
    MemLp.coeFn_toLp hmem
  have hB : deformedBerezinCLM n 0 φ = (((Real.pi / 2) ^ n : ℝ) : ℂ) • φ := Lp.ext <| by
    refine (coeFn_deformedBerezinCLM 0 φ).trans (.trans ?_
      ((Lp.coeFn_smul _ φ).trans (hcoe.const_smul _)).symm)
    refine Filter.Eventually.of_forall fun z ↦ ?_
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hc : deformedBerezinTransform n 0 φ z = deformedBerezinTransform n 0 (fun _ ↦ 1) z := by
      rw [deformedBerezinTransform_apply, deformedBerezinTransform_apply]; congr 1
      exact integral_congr_ae (hcoe.mono fun w hw ↦ by
        have hw' : (φ : _ → ℂ) w = 1 := hw; dsimp only; rw [hw'])
    rw [hc, deformedBerezinTransform_zero_const_one, mul_one]
  have hφ_pos : 0 < ‖φ‖ := by
    have hsq : ‖φ‖ ^ 2 = Real.pi ^ n := by
      rw [norm_sq_lp_two]
      have hc : (∫ z, ‖(φ : _ → ℂ) z‖ ^ 2 ∂complexGaussianMeasure n) =
          ∫ _, (1 : ℝ) ∂complexGaussianMeasure n :=
        integral_congr_ae (hcoe.mono fun z hz ↦ by
          have hz' : (φ : _ → ℂ) z = 1 := hz; dsimp only; rw [hz', norm_one, one_pow])
      rw [hc, integral_const, smul_eq_mul, mul_one, complexGaussianMeasure_real_univ]
    nlinarith [norm_nonneg φ, pow_pos Real.pi_pos n]
  refine ⟨φ, norm_pos_iff.mp hφ_pos, fun hle ↦ ?_⟩
  rw [hB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by positivity) n),
    Nat.factorial_zero, Nat.cast_one, pochhammerNat_zero_right, div_one, one_mul] at hle
  nlinarith [one_lt_pow₀ (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi / 2) (NeZero.ne n)]

end Proposition31Counterexample

/-! ### 5. Euclidean Laplacian Symbol of $B_m$ (Eq. (1.7)) and Sign Counterexample -/

section EuclideanBerezinSymbol

/-- Repaired Euclidean Laplacian spectral symbol of $B_m$ (`main.tex` eq. (1.7), evaluated at
eigenvalue $\lambda \le 0$ of $\Delta_{\mathbb{C}^n}$ with polynomial argument $-\lambda / 4$). -/
noncomputable def euclideanBerezinSymbol (n m : ℕ) (lam : ℝ) : ℝ :=
  (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
    ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
      (-lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (-lam / 4) *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (-lam / 4)

theorem euclideanBerezinSymbol_def (n m : ℕ) :
    euclideanBerezinSymbol n m = fun lam ↦
      (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          (-lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (-lam / 4) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (-lam / 4) := by rfl

theorem euclideanBerezinSymbol_apply (n m : ℕ) (lam : ℝ) :
    euclideanBerezinSymbol n m lam =
      (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          (-lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (-lam / 4) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (-lam / 4) := by rfl

/-- Literal unnegated formula from `main.tex` line 76 ($\lambda / 4$ in place of $-\lambda / 4$). -/
noncomputable def euclideanBerezinSymbolLiteral (n m : ℕ) (lam : ℝ) : ℝ :=
  (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
    ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
      (lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (lam / 4) *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (lam / 4)

theorem euclideanBerezinSymbolLiteral_def (n m : ℕ) :
    euclideanBerezinSymbolLiteral n m = fun lam ↦
      (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          (lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (lam / 4) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (lam / 4) := by rfl

theorem euclideanBerezinSymbolLiteral_apply (n m : ℕ) (lam : ℝ) :
    euclideanBerezinSymbolLiteral n m lam =
      (Real.exp (lam / 4) / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          (lam / 4) ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval (lam / 4) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval (lam / 4) := by rfl

private lemma integral_Ioi_exp_neg_mul_pow (k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ k) = (k.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (Nat.cast_add_one_pos k)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma integrableOn_Ioi_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ k) (Set.Ioi 0) :=
  (Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0)
    (Polynomial.X ^ k)).congr_fun (fun t _ ↦ by simp [mul_comm]) measurableSet_Ioi

private lemma integral_Ioi_scale {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), g (a * u)) = a⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g t := by
  have himg : (fun u : ℝ ↦ a * u) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos ha hu,
      fun ht ↦ ⟨a⁻¹ * t, mul_pos (inv_pos.mpr ha) ht, mul_inv_cancel_left₀ ha.ne' t⟩⟩
  have hmono : MonotoneOn (fun u : ℝ ↦ a * u) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab ha.le
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Set.Ioi 0) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul a).hasDerivWithinAt
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono g
  rw [himg] at h; simp_rw [smul_eq_mul, integral_const_mul] at h
  rw [h, inv_mul_cancel_left₀ ha.ne']

private lemma integral_Ioi_exp_neg_two_quadratic (sgn : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Real.exp (-2 * s) * (1 + sgn * s) ^ 2) =
      (2 + 2 * sgn + sgn ^ 2) / 4 := by
  have hscale := integral_Ioi_scale (by norm_num : (0 : ℝ) < 2)
    (fun t : ℝ ↦ Real.exp (-t) * (1 + (sgn / 2) * t) ^ 2)
  have harg : (fun u : ℝ ↦ Real.exp (-(2 * u)) * (1 + sgn / 2 * (2 * u)) ^ 2) =
      fun s : ℝ ↦ Real.exp (-2 * s) * (1 + sgn * s) ^ 2 := by ext s; ring_nf
  rw [← harg, hscale]
  have h0 := integrableOn_Ioi_exp_neg_mul_pow 0
  have h1 := (integrableOn_Ioi_exp_neg_mul_pow 1).const_mul sgn
  have h01 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ 0 + sgn * (Real.exp (-t) * t ^ 1))
      (Set.Ioi 0) := h0.add h1
  have h2 := (integrableOn_Ioi_exp_neg_mul_pow 2).const_mul (sgn ^ 2 / 4)
  have hexp (t : ℝ) : Real.exp (-t) * (1 + sgn / 2 * t) ^ 2 =
      (Real.exp (-t) * t ^ 0 + sgn * (Real.exp (-t) * t ^ 1)) +
        (sgn ^ 2 / 4) * (Real.exp (-t) * t ^ 2) := by ring
  simp_rw [hexp]; rw [integral_add h01 h2, integral_add h0 h1, integral_const_mul,
    integral_const_mul, integral_Ioi_exp_neg_mul_pow 0, integral_Ioi_exp_neg_mul_pow 1,
    integral_Ioi_exp_neg_mul_pow 2]; norm_num; ring

/-- Direct evaluation $B_1[e^{-\|\cdot\|^2}](0) = 1/4$ on $\mathbb{C}^1$ (`n = 1, m = 1`). -/
theorem magneticBerezinTransform_one_one_gaussian_zero :
    magneticBerezinTransform 1 1 (fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) 0 = (1 / 4 : ℂ) := by
  rw [magneticBerezinTransform_apply, pochhammerNat_one_left, Nat.factorial_one, Nat.cast_one,
    pow_one, mul_one]
  have hc : (fun w : EuclideanSpace ℂ (Fin 1) ↦
      (((Real.exp (-‖(0 : EuclideanSpace ℂ (Fin 1)) - w‖ ^ 2) *
        ((Polynomial.genLaguerre ℝ ((1 : ℝ) - 1) 1).eval
          (‖(0 : EuclideanSpace ℂ (Fin 1)) - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) *
        (Real.exp (-‖w‖ ^ 2) : ℂ))) =
      fun w ↦ ((Real.exp (-2 * ‖w‖ ^ 2) * (1 + (-1 : ℝ) * ‖w‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    ext w; rw [zero_sub, norm_neg, sub_self, Polynomial.genLaguerre_one, zero_add]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, ← Complex.ofReal_mul]
    congr 1; rw [mul_right_comm, ← Real.exp_add, show -‖w‖ ^ 2 + -‖w‖ ^ 2 = -2 * ‖w‖ ^ 2 by ring]
    ring
  rw [hc, integral_complex_ofReal, ← Complex.ofReal_mul,
    integral_radial_norm_sq (fun s ↦ Real.exp (-2 * s) * (1 + (-1 : ℝ) * s) ^ 2),
    Nat.cast_one, pow_one, Real.Gamma_one, div_one]
  have hs : (∫ s in Set.Ioi (0 : ℝ), s ^ ((1 : ℝ) - 1) *
      (Real.exp (-2 * s) * (1 + (-1 : ℝ) * s) ^ 2)) =
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-2 * s) * (1 + (-1 : ℝ) * s) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hs, integral_Ioi_exp_neg_two_quadratic (-1)]; push_cast; field_simp; norm_num

private lemma fourierInv_quadratic_gaussian (sgn : ℝ) (sym : ℝ → ℝ)
    (hsym : ∀ ξ : EuclideanSpace ℂ (Fin 1), sym (-(2 * Real.pi * ‖ξ‖) ^ 2) =
      Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2)) * (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2) :
    (∫ ξ : EuclideanSpace ℂ (Fin 1), (sym (-(2 * Real.pi * ‖ξ‖) ^ 2) : ℂ) *
      FourierTransform.fourier (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ) =
      (((2 + 2 * sgn + sgn ^ 2) / 4 : ℝ) : ℂ) := by
  have hcongr : (fun ξ : EuclideanSpace ℂ (Fin 1) ↦ (sym (-(2 * Real.pi * ‖ξ‖) ^ 2) : ℂ) *
      FourierTransform.fourier (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ) =
      fun ξ ↦ ((Real.pi * (Real.exp (-2 * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
        (1 + sgn * (Real.pi ^ 2 * ‖ξ‖ ^ 2)) ^ 2) : ℝ) : ℂ) := by
    ext ξ
    have hf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℂ (Fin 1))
      (b := (1 : ℂ)) (by norm_num) ξ
    rw [finrank_complexEuclidean 1] at hf; norm_num at hf
    have hf' : FourierTransform.fourier
        (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ =
        ((Real.pi * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      convert hf using 2
      · ext w; simp [Complex.ofReal_exp]
      · push_cast [Complex.ofReal_exp]; ring_nf
    rw [hf', hsym ξ, ← Complex.ofReal_mul]; congr 1
    rw [mul_comm _ (Real.pi * _), mul_assoc, ← mul_assoc (Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2)),
      ← Real.exp_add, show -Real.pi ^ 2 * ‖ξ‖ ^ 2 + -(Real.pi ^ 2 * ‖ξ‖ ^ 2) =
        -2 * (Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring]
  rw [hcongr, integral_complex_ofReal,
    integral_radial_norm_sq (fun r ↦ Real.pi *
      (Real.exp (-2 * (Real.pi ^ 2 * r)) * (1 + sgn * (Real.pi ^ 2 * r)) ^ 2)),
    Nat.cast_one, pow_one, Real.Gamma_one, div_one]
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * s) * (1 + sgn * s) ^ 2
  have hc : (∫ r in Set.Ioi (0 : ℝ), r ^ ((1 : ℝ) - 1) * (Real.pi *
      (Real.exp (-2 * (Real.pi ^ 2 * r)) * (1 + sgn * (Real.pi ^ 2 * r)) ^ 2))) =
    Real.pi * ∫ r in Set.Ioi (0 : ℝ), g (Real.pi ^ 2 * r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [g]; simp
  rw [hc, integral_Ioi_scale (sq_pos_of_pos Real.pi_pos) g,
    show ∫ t in Set.Ioi (0 : ℝ), g t = (2 + 2 * sgn + sgn ^ 2) / 4 from
      integral_Ioi_exp_neg_two_quadratic sgn]
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  congr 1; field_simp

/-- Inverse Fourier integral at $0$ of `euclideanBerezinSymbol 1 1` against
$\widehat{\psi}(\xi) = \mathcal{F}(e^{-\|\cdot\|^2})(\xi)$ equals $1 / 4 = B_1[\psi](0)$. -/
theorem fourierInv_euclideanBerezinSymbol_one_one_gaussian_zero :
    (∫ ξ : EuclideanSpace ℂ (Fin 1), (euclideanBerezinSymbol 1 1 (-(2 * Real.pi * ‖ξ‖) ^ 2) : ℂ) *
      FourierTransform.fourier (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ) =
      (1 / 4 : ℂ) := by
  rw [fourierInv_quadratic_gaussian (-1) (euclideanBerezinSymbol 1 1)]; · norm_num
  intro ξ; rw [euclideanBerezinSymbol_apply, pochhammerNat_one_left, Nat.factorial_one,
    Nat.cast_one, div_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, sub_self, ascPochhammer_zero, Polynomial.eval_one, tsub_zero,
    Nat.factorial_one, Nat.factorial_zero, div_one, mul_one, pow_zero, zero_add,
    Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    ascPochhammer_one, zero_mul, add_zero]
  rw [show -(2 * Real.pi * ‖ξ‖) ^ 2 / 4 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring]; ring

/-- Inverse Fourier integral at $0$ of `euclideanBerezinSymbolLiteral 1 1` against
$\widehat{\psi}(\xi)$ equals $5 / 4$. -/
theorem fourierInv_euclideanBerezinSymbolLiteral_one_one_gaussian_zero :
    (∫ ξ : EuclideanSpace ℂ (Fin 1),
      (euclideanBerezinSymbolLiteral 1 1 (-(2 * Real.pi * ‖ξ‖) ^ 2) : ℂ) *
        FourierTransform.fourier
          (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ) =
      (5 / 4 : ℂ) := by
  rw [fourierInv_quadratic_gaussian 1 (euclideanBerezinSymbolLiteral 1 1)]; · norm_num
  intro ξ; rw [euclideanBerezinSymbolLiteral_apply, pochhammerNat_one_left, Nat.factorial_one,
    Nat.cast_one, div_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, sub_self, ascPochhammer_zero, Polynomial.eval_one, tsub_zero,
    Nat.factorial_one, Nat.factorial_zero, div_one, mul_one, pow_zero, zero_add,
    Polynomial.genLaguerre_one, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    ascPochhammer_one, zero_mul, add_zero]
  rw [show -(2 * Real.pi * ‖ξ‖) ^ 2 / 4 = -(Real.pi ^ 2 * ‖ξ‖ ^ 2) by ring]; ring

/-- Sign-typo counterexample for eq. (1.7) (`main.tex` line 76): at $n = m = 1$ on
$\psi(w) = e^{-\|w\|^2}$ at $0$, the literal symbol gives $5/4 \neq 1/4 = B_1[\psi](0)$. -/
theorem fourierInv_euclideanBerezinSymbolLiteral_ne_magneticBerezinTransform :
    (∫ ξ : EuclideanSpace ℂ (Fin 1),
      (euclideanBerezinSymbolLiteral 1 1 (-(2 * Real.pi * ‖ξ‖) ^ 2) : ℂ) *
        FourierTransform.fourier
          (fun w : EuclideanSpace ℂ (Fin 1) ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) ξ) ≠
      magneticBerezinTransform 1 1 (fun w ↦ (Real.exp (-‖w‖ ^ 2) : ℂ)) 0 := by
  rw [fourierInv_euclideanBerezinSymbolLiteral_one_one_gaussian_zero,
    magneticBerezinTransform_one_one_gaussian_zero]; norm_num

end EuclideanBerezinSymbol

end

end Papers.arxiv_1210_7734

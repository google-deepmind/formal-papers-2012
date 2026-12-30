/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSums
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Complex Gaussian Integrals & Exact Poisson Summation for Sections 7–9

Provides the smooth Gaussian-windowed analytic engine for the Bourgain–Kontorovich
(`arXiv:1205.4416v2`, Sections 7–9) bilinear circle method:
- `gaussQuadIntegral A B C X β ξ η`: the exact 2D oscillatory Gaussian integral
  $$\iint_{\mathbb{R}^2} \exp\!\left(-\pi \frac{x^2 + y^2}{X^2}
    + 2\pi i \beta (A x^2 + 2 B x y + C y^2) - 2\pi i (\xi x + \eta y)\right) dx\,dy,$$
- `gaussQuadIntegral_closed_form`: exact evaluation via iterated `integral_cexp_quadratic`,
- `norm_gaussQuadIntegral_le`: sharp simultaneous stationary-phase + Gaussian-decay bound
  $$|\mathcal{J}^{\mathrm{gauss}}(A, B, C, X, \beta, \xi, \eta)|
    \le \frac{1}{\sqrt{X^{-4} + 4 \beta^2 a^2}}
      \exp\!\left(-\pi \frac{a^4}{(A + C)^4} \frac{X^2 (\xi^2 + \eta^2)}
        {1 + 4 \beta^2 (A + C)^2 X^4}\right),$$
  recovering both $|\mathcal{J}| \le \min(X^2, 1/(2|\beta||a|))$ (`eq:cJfbnd`) and the exact
  frequency cutoffs of Sections 7, 8, and 9 with zero non-stationary phase error terms,
- `tsum_exp_neg_sq_le`: sharp 1D Gaussian lattice-sum bound
  $\sum_{n \in \mathbb{Z}} e^{-c n^2} \le 1 + \sqrt{\pi / c}$ for all $c > 0$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex MeasureTheory Real

/-! ### 1. Exact 2D Complex Gaussian Integral & Closed-Form Evaluation -/

/-- The 2D Gaussian-windowed oscillatory integral for the binary quadratic form
$f(x, y) = A x^2 + 2 B x y + C y^2$ at scale $X > 0$, frequency shift $\beta$, and dual
frequencies $(\xi, \eta)$:
$$\mathcal{J}^{\mathrm{gauss}}(A, B, C, X, \beta, \xi, \eta) =
  \int_{\mathbb{R}} \int_{\mathbb{R}}
    \exp\!\left(-\pi \frac{x^2 + y^2}{X^2} + 2\pi i \beta (A x^2 + 2 B x y + C y^2)
      - 2\pi i (\xi x + \eta y)\right) dx\, dy.$$ -/
@[expose] noncomputable def gaussQuadIntegral (A B C X β ξ η : ℝ) : ℂ :=
  ∫ y : ℝ, ∫ x : ℝ,
    Complex.exp (-(Real.pi : ℂ) * (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (X : ℂ) ^ 2) +
      2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
        ((A : ℂ) * (x : ℂ) ^ 2 + 2 * (B : ℂ) * (x : ℂ) * (y : ℂ) + (C : ℂ) * (y : ℂ) ^ 2) -
      2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) * (x : ℂ) + (η : ℂ) * (y : ℂ)))

/-- Diagonal entry $m_{11} = X^{-2} - 2 i \beta A$ of the 2D Gaussian precision matrix. -/
@[expose] noncomputable def gaussM11 (A X β : ℝ) : ℂ :=
  ((1 / X ^ 2 : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ) * (A : ℂ)

/-- Off-diagonal entry $m_{12} = -2 i \beta B$ of the 2D Gaussian precision matrix. -/
@[expose] noncomputable def gaussM12 (B β : ℝ) : ℂ :=
  -2 * Complex.I * (β : ℂ) * (B : ℂ)

/-- Diagonal entry $m_{22} = X^{-2} - 2 i \beta C$ of the 2D Gaussian precision matrix. -/
@[expose] noncomputable def gaussM22 (C X β : ℝ) : ℂ :=
  ((1 / X ^ 2 : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ) * (C : ℂ)

/-- Determinant $\Delta = m_{11} m_{22} - m_{12}^2$ of the 2D Gaussian precision matrix. -/
@[expose] noncomputable def gaussDet (A B C X β : ℝ) : ℂ :=
  gaussM11 A X β * gaussM22 C X β - gaussM12 B β ^ 2

/-- Schur complement $m_{22}^{\mathrm{schur}} = m_{22} - m_{12}^2 / m_{11}$. -/
@[expose] noncomputable def gaussSchur (A B C X β : ℝ) : ℂ :=
  gaussM22 C X β - gaussM12 B β ^ 2 / gaussM11 A X β

lemma gaussM11_re (A X β : ℝ) : (gaussM11 A X β).re = 1 / X ^ 2 := by
  simp only [gaussM11, sub_re, Complex.ofReal_re, mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, re_ofNat, im_ofNat]
  ring

lemma gaussM11_im (A X β : ℝ) : (gaussM11 A X β).im = -2 * β * A := by
  simp only [gaussM11, sub_im, Complex.ofReal_re, Complex.ofReal_im, mul_im, mul_re, Complex.I_re,
    Complex.I_im, re_ofNat, im_ofNat]
  ring

lemma gaussM22_re (C X β : ℝ) : (gaussM22 C X β).re = 1 / X ^ 2 := by
  simp only [gaussM22, sub_re, Complex.ofReal_re, mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, re_ofNat, im_ofNat]
  ring

lemma gaussM22_im (C X β : ℝ) : (gaussM22 C X β).im = -2 * β * C := by
  simp only [gaussM22, sub_im, Complex.ofReal_re, Complex.ofReal_im, mul_im, mul_re, Complex.I_re,
    Complex.I_im, re_ofNat, im_ofNat]
  ring

lemma gaussM11_ne_zero (A : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    gaussM11 A X β ≠ 0 := by
  intro h
  have hre : (gaussM11 A X β).re = 0 := by rw [h]; simp
  rw [gaussM11_re] at hre
  have hpos : (0 : ℝ) < 1 / X ^ 2 := by positivity
  linarith

lemma gaussSchur_re_ge (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    1 / X ^ 2 ≤ (gaussSchur A B C X β).re := by
  have hsq : gaussM12 B β ^ 2 = ((-(4 * β ^ 2 * B ^ 2) : ℝ) : ℂ) := by
    simp only [gaussM12]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  have hinv_re : (gaussM11 A X β)⁻¹.re = (1 / X ^ 2) / Complex.normSq (gaussM11 A X β) := by
    rw [Complex.inv_re, gaussM11_re]
  have hre : (gaussSchur A B C X β).re =
      1 / X ^ 2 + (4 * β ^ 2 * B ^ 2) * ((1 / X ^ 2) / Complex.normSq (gaussM11 A X β)) := by
    simp only [gaussSchur, sub_re, gaussM22_re, div_eq_mul_inv, hsq, mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinv_re]
    ring
  rw [hre]
  have hns : 0 ≤ Complex.normSq (gaussM11 A X β) := Complex.normSq_nonneg _
  have hterm : 0 ≤ (4 * β ^ 2 * B ^ 2) * ((1 / X ^ 2) / Complex.normSq (gaussM11 A X β)) := by
    positivity
  linarith

lemma gaussSchur_re_pos (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    0 < (gaussSchur A B C X β).re :=
  lt_of_lt_of_le (by positivity) (gaussSchur_re_ge A B C hX β)

lemma gaussSchur_ne_zero (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    gaussSchur A B C X β ≠ 0 := by
  intro h
  have hre := gaussSchur_re_pos A B C hX β
  rw [h] at hre
  simp at hre

lemma gaussM11_mul_gaussSchur (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    gaussM11 A X β * gaussSchur A B C X β = gaussDet A B C X β := by
  have hm := gaussM11_ne_zero A hX β
  simp only [gaussSchur, gaussDet]
  field_simp [hm]

lemma gaussDet_ne_zero (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β : ℝ) :
    gaussDet A B C X β ≠ 0 := by
  rw [← gaussM11_mul_gaussSchur A B C hX β]
  exact mul_ne_zero (gaussM11_ne_zero A hX β) (gaussSchur_ne_zero A B C hX β)

lemma gaussDet_re (A B C X β : ℝ) :
    (gaussDet A B C X β).re = 1 / X ^ 4 - 4 * β ^ 2 * (A * C - B ^ 2) := by
  simp only [gaussDet, gaussM11, gaussM22, gaussM12]
  simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, pow_two]
  ring

lemma gaussDet_im (A B C X β : ℝ) :
    (gaussDet A B C X β).im = -2 * β * (A + C) / X ^ 2 := by
  simp only [gaussDet, gaussM11, gaussM22, gaussM12]
  simp [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]
  ring

/-- **Exact Closed-Form Evaluation of `gaussQuadIntegral`**:
for every $X > 0$ and $A, B, C, \beta, \xi, \eta \in \mathbb{R}$,
$$\mathcal{J}^{\mathrm{gauss}}(A, B, C, X, \beta, \xi, \eta) =
  \left(\frac{1}{m_{11}}\right)^{1/2} \left(\frac{1}{m_{22}^{\mathrm{schur}}}\right)^{1/2}
  \exp\!\left(-\pi \frac{m_{22} \xi^2 - 2 m_{12} \xi \eta + m_{11} \eta^2}{\Delta}\right).$$ -/
theorem gaussQuadIntegral_closed_form (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    gaussQuadIntegral A B C X β ξ η =
      ((1 : ℂ) / gaussM11 A X β) ^ (1 / 2 : ℂ) *
      ((1 : ℂ) / gaussSchur A B C X β) ^ (1 / 2 : ℂ) *
      Complex.exp (-(Real.pi : ℂ) *
        (gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
          gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β) := by
  have hm11_ne : gaussM11 A X β ≠ 0 := gaussM11_ne_zero A hX β
  have hsch_ne : gaussSchur A B C X β ≠ 0 := gaussSchur_ne_zero A B C hX β
  have hdet_ne : gaussDet A B C X β ≠ 0 := gaussDet_ne_zero A B C hX β
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb1_re : (-(Real.pi : ℂ) * gaussM11 A X β).re < 0 := by
    simp only [neg_mul, neg_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Left.neg_neg_iff, gaussM11_re]
    positivity
  have hb2_re : (-(Real.pi : ℂ) * gaussSchur A B C X β).re < 0 := by
    have hs := gaussSchur_re_pos A B C hX β
    simp only [neg_mul, neg_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, Complex.exp (-(Real.pi : ℂ) * (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (X : ℂ) ^ 2) +
        2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
          ((A : ℂ) * (x : ℂ) ^ 2 + 2 * (B : ℂ) * (x : ℂ) * (y : ℂ) + (C : ℂ) * (y : ℂ) ^ 2) -
        2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) * (x : ℂ) + (η : ℂ) * (y : ℂ)))) =
      ((1 : ℂ) / gaussM11 A X β) ^ (1 / 2 : ℂ) *
        Complex.exp ((-(Real.pi : ℂ) * gaussSchur A B C X β) * (y : ℂ) ^ 2 +
          (2 * (Real.pi : ℂ) * Complex.I *
            (gaussM12 B β / gaussM11 A X β * (ξ : ℂ) - (η : ℂ))) * (y : ℂ) +
          (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 / gaussM11 A X β)) := by
    intro y
    let c₁ : ℂ := -2 * (Real.pi : ℂ) * (gaussM12 B β * (y : ℂ) + Complex.I * (ξ : ℂ))
    let d₁ : ℂ := -(Real.pi : ℂ) * gaussM22 C X β * (y : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (y : ℂ)
    have hrew : ∀ x : ℝ,
        -(Real.pi : ℂ) * (((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (X : ℂ) ^ 2) +
          2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
            ((A : ℂ) * (x : ℂ) ^ 2 + 2 * (B : ℂ) * (x : ℂ) * (y : ℂ) + (C : ℂ) * (y : ℂ) ^ 2) -
          2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) * (x : ℂ) + (η : ℂ) * (y : ℂ)) =
        (-(Real.pi : ℂ) * gaussM11 A X β) * (x : ℂ) ^ 2 + c₁ * (x : ℂ) + d₁ := by
      intro x
      simp only [c₁, d₁, gaussM11, gaussM12, gaussM22]
      push_cast
      ring
    simp_rw [hrew]
    rw [integral_cexp_quadratic hb1_re c₁ d₁]
    have hfrac : (Real.pi : ℂ) / -(-(Real.pi : ℂ) * gaussM11 A X β) =
        (1 : ℂ) / gaussM11 A X β := by
      field_simp [hpi_ne, hm11_ne]
    rw [hfrac]
    congr 1
    congr 1
    simp only [c₁, d₁, gaussSchur]
    field_simp [hpi_ne, hm11_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold gaussQuadIntegral
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul]
  rw [integral_cexp_quadratic hb2_re]
  have hfrac2 : (Real.pi : ℂ) / -(-(Real.pi : ℂ) * gaussSchur A B C X β) =
      (1 : ℂ) / gaussSchur A B C X β := by
    field_simp [hpi_ne, hsch_ne]
  rw [hfrac2, ← mul_assoc]
  congr 1
  congr 1
  have hmul : gaussM11 A X β * gaussSchur A B C X β = gaussDet A B C X β :=
    gaussM11_mul_gaussSchur A B C hX β
  rw [← hmul]
  field_simp [hpi_ne, hm11_ne, hsch_ne]
  have hsch_eq : gaussM11 A X β * gaussSchur A B C X β + gaussM12 B β ^ 2 =
      gaussM11 A X β * gaussM22 C X β := by
    rw [hmul, gaussDet]; ring
  rw [show (Complex.I) ^ 2 = -1 from Complex.I_sq]
  linear_combination -4 * (ξ : ℂ) ^ 2 * hsch_eq

/-! ### 2. Sharp Norm & Decay Bounds for `gaussQuadIntegral` -/

/-- Exact norm of `gaussQuadIntegral`:
`‖gaussQuadIntegral A B C X β ξ η‖ = (1 / √‖Δ‖) * exp (-π * Re(Q_dual / Δ))`. -/
theorem norm_gaussQuadIntegral_eq (A B C : ℝ) {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    ‖gaussQuadIntegral A B C X β ξ η‖ =
      (1 / Real.sqrt ‖gaussDet A B C X β‖) *
      Real.exp (-(Real.pi *
        ((gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
          gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re)) := by
  rw [gaussQuadIntegral_closed_form A B C hX β ξ η]
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hm11_pos : 0 < ‖gaussM11 A X β‖ := norm_pos_iff.mpr (gaussM11_ne_zero A hX β)
  have hsch_pos : 0 < ‖gaussSchur A B C X β‖ := norm_pos_iff.mpr (gaussSchur_ne_zero A B C hX β)
  have h1 : ‖((1 : ℂ) / gaussM11 A X β) ^ (1 / 2 : ℂ)‖ =
      (1 / ‖gaussM11 A X β‖) ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_of_ne_zero (div_ne_zero one_ne_zero (gaussM11_ne_zero A hX β))]
    simp
  have h2 : ‖((1 : ℂ) / gaussSchur A B C X β) ^ (1 / 2 : ℂ)‖ =
      (1 / ‖gaussSchur A B C X β‖) ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_of_ne_zero (div_ne_zero one_ne_zero (gaussSchur_ne_zero A B C hX β))]
    simp
  rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity)]
  have hprod : (1 / ‖gaussM11 A X β‖) * (1 / ‖gaussSchur A B C X β‖) =
      1 / ‖gaussDet A B C X β‖ := by
    rw [← gaussM11_mul_gaussSchur A B C hX β, norm_mul]
    field_simp
  rw [hprod, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  congr 1
  have hre : (-(Real.pi : ℂ) *
      (gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
        gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re =
      -(Real.pi * ((gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
        gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re) := by
    rw [mul_div_assoc, neg_mul, neg_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]

/-- Lower bound on `‖gaussDet A B C X β‖`:
when $A C - B^2 = a^2$, `1 / X^4 + 4 * β^2 * a^2 ≤ ‖gaussDet A B C X β‖`. -/
theorem gaussDet_norm_ge {A B C a X β : ℝ} (hX : 0 < X)
    (hdisc : A * C - B ^ 2 = a ^ 2) :
    1 / X ^ 4 + 4 * β ^ 2 * a ^ 2 ≤ ‖gaussDet A B C X β‖ := by
  have hsq : (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) ^ 2 ≤ ‖gaussDet A B C X β‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, gaussDet_re, gaussDet_im, hdisc]
    have hAC : 4 * a ^ 2 ≤ (A + C) ^ 2 := by
      have : (A + C) ^ 2 - 4 * a ^ 2 = (A - C) ^ 2 + 4 * B ^ 2 := by linarith [hdisc]
      nlinarith [sq_nonneg (A - C), sq_nonneg B]
    have hX4 : 0 < X ^ 4 := by positivity
    have h1 : (4 * β ^ 2 * (A + C) ^ 2) / X ^ 4 ≥ (16 * β ^ 2 * a ^ 2) / X ^ 4 := by
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg β]) hX4.le
    have h2 : (-2 * β * (A + C) / X ^ 2) * (-2 * β * (A + C) / X ^ 2) =
        (4 * β ^ 2 * (A + C) ^ 2) / X ^ 4 := by ring
    have h3 : (1 / X ^ 4 - 4 * β ^ 2 * a ^ 2) * (1 / X ^ 4 - 4 * β ^ 2 * a ^ 2) +
        (16 * β ^ 2 * a ^ 2) / X ^ 4 = (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) ^ 2 := by ring
    rw [h2]
    linarith
  have hnn : 0 ≤ 1 / X ^ 4 + 4 * β ^ 2 * a ^ 2 := by positivity
  nlinarith [norm_nonneg (gaussDet A B C X β)]

/-- Upper bound on `‖gaussDet A B C X β‖`:
when $A > 0$, $C > 0$, and $A C - B^2 = a^2$,
`‖gaussDet A B C X β‖ ≤ 1 / X^4 + 4 * β^2 * (A + C)^2`. -/
theorem gaussDet_norm_le {A B C a X β : ℝ} (hX : 0 < X) (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) :
    ‖gaussDet A B C X β‖ ≤ 1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2 := by
  have hsq : ‖gaussDet A B C X β‖ ^ 2 ≤ (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, gaussDet_re, gaussDet_im, hdisc]
    have ha_le : a ^ 2 ≤ (A + C) ^ 2 := by
      have : (A + C) ^ 2 - a ^ 2 = A ^ 2 + C ^ 2 + A * C + B ^ 2 := by linarith [hdisc]
      nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg B, mul_pos hA hC]
    have hX4 : 0 < X ^ 4 := by positivity
    have h1 : (1 / X ^ 4 - 4 * β ^ 2 * a ^ 2) ^ 2 ≤ (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ^ 2 -
        4 * β ^ 2 * (A + C) ^ 2 / X ^ 4 := by
      have hsub : (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ^ 2 - 4 * β ^ 2 * (A + C) ^ 2 / X ^ 4 -
          (1 / X ^ 4 - 4 * β ^ 2 * a ^ 2) ^ 2 =
          4 * β ^ 2 * ((A + C) ^ 2 + 2 * a ^ 2) / X ^ 4 +
          16 * β ^ 4 * ((A + C) ^ 4 - a ^ 4) := by ring
      have hpow4 : a ^ 4 ≤ (A + C) ^ 4 := by nlinarith [sq_nonneg a, sq_nonneg (A + C)]
      have ht1 : 0 ≤ 4 * β ^ 2 * ((A + C) ^ 2 + 2 * a ^ 2) / X ^ 4 := by positivity
      have ht2 : 0 ≤ 16 * β ^ 4 * ((A + C) ^ 4 - a ^ 4) := by nlinarith [sq_nonneg (β ^ 2)]
      linarith
    have h2 : (-2 * β * (A + C) / X ^ 2) * (-2 * β * (A + C) / X ^ 2) =
        4 * β ^ 2 * (A + C) ^ 2 / X ^ 4 := by ring
    rw [h2]
    nlinarith
  have hnn : 0 ≤ 1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2 := by positivity
  nlinarith [norm_nonneg (gaussDet A B C X β)]

/-- **Sharp Lower Bound on the Real Part of the Dual Quadratic Form**:
for $A > 0$, $C > 0$, $A C - B^2 = a^2$, $X > 0$, and arbitrary $\beta, \xi, \eta \in \mathbb{R}$,
$$\operatorname{Re}\!\left(\frac{m_{22} \xi^2 - 2 m_{12} \xi \eta + m_{11} \eta^2}{\Delta}\right)
  \ge \frac{a^4}{(A + C)^4} \cdot \frac{X^2 (\xi^2 + \eta^2)}{1 + 4 \beta^2 (A + C)^2 X^4}.$$ -/
theorem gaussDualQuad_re_ge {A B C a X β : ℝ} (hX : 0 < X) (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ξ η : ℝ) :
    (a ^ 4 / (A + C) ^ 4) * (X ^ 2 * (ξ ^ 2 + η ^ 2) / (1 + 4 * β ^ 2 * (A + C) ^ 2 * X ^ 4)) ≤
      ((gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
        gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re := by
  let Q : ℂ := gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
    gaussM11 A X β * (η : ℂ) ^ 2
  have hQ_re : Q.re = (ξ ^ 2 + η ^ 2) / X ^ 2 := by
    simp only [Q, gaussM22, gaussM12, gaussM11]
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, pow_two]
    ring
  have hQ_im : Q.im = -2 * β * (C * ξ ^ 2 - 2 * B * ξ * η + A * η ^ 2) := by
    simp only [Q, gaussM22, gaussM12, gaussM11]
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]
    ring
  have hdiv_re : (Q / gaussDet A B C X β).re =
      (Q.re * (gaussDet A B C X β).re + Q.im * (gaussDet A B C X β).im) /
        Complex.normSq (gaussDet A B C X β) := by
    rw [Complex.div_re]
    ring
  rw [show (gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
      gaussM11 A X β * (η : ℂ) ^ 2) = Q from rfl, hdiv_re, hQ_re, hQ_im, gaussDet_re, gaussDet_im]
  -- Algebraic sum-of-squares identity for the numerator
  have hnum_eq :
      (ξ ^ 2 + η ^ 2) / X ^ 2 * (1 / X ^ 4 - 4 * β ^ 2 * (A * C - B ^ 2)) +
        (-2 * β * (C * ξ ^ 2 - 2 * B * ξ * η + A * η ^ 2)) * (-2 * β * (A + C) / X ^ 2) =
      (ξ ^ 2 + η ^ 2) / X ^ 6 +
        (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2) := by
    ring
  rw [hnum_eq]
  -- Lower bound on (C ξ - B η)² + (B ξ - A η)² via adjugate inversion
  have hadj : a ^ 4 * (ξ ^ 2 + η ^ 2) ≤
      (A + C) ^ 2 * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2) := by
    set u := C * ξ - B * η
    set v := B * ξ - A * η
    have h1 : A * u - B * v = a ^ 2 * ξ := by
      calc A * u - B * v = (A * C - B ^ 2) * ξ := by ring
        _ = a ^ 2 * ξ := by rw [hdisc]
    have h2 : B * u - C * v = a ^ 2 * η := by
      calc B * u - C * v = (A * C - B ^ 2) * η := by ring
        _ = a ^ 2 * η := by rw [hdisc]
    have hcs1 : (a ^ 2 * ξ) ^ 2 ≤ (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) := by
      rw [← h1]
      have : (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) - (A * u - B * v) ^ 2 = (A * v + B * u) ^ 2 := by
        ring
      linarith [sq_nonneg (A * v + B * u)]
    have hcs2 : (a ^ 2 * η) ^ 2 ≤ (B ^ 2 + C ^ 2) * (u ^ 2 + v ^ 2) := by
      rw [← h2]
      have : (B ^ 2 + C ^ 2) * (u ^ 2 + v ^ 2) - (B * u - C * v) ^ 2 = (B * v + C * u) ^ 2 := by
        ring
      linarith [sq_nonneg (B * v + C * u)]
    have hsum : (A ^ 2 + B ^ 2) + (B ^ 2 + C ^ 2) ≤ (A + C) ^ 2 := by
      have : (A + C) ^ 2 - ((A ^ 2 + B ^ 2) + (B ^ 2 + C ^ 2)) = 2 * a ^ 2 := by linarith [hdisc]
      linarith [sq_nonneg a]
    have huv_nn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    calc a ^ 4 * (ξ ^ 2 + η ^ 2)
        = (a ^ 2 * ξ) ^ 2 + (a ^ 2 * η) ^ 2 := by ring
      _ ≤ (A ^ 2 + B ^ 2) * (u ^ 2 + v ^ 2) + (B ^ 2 + C ^ 2) * (u ^ 2 + v ^ 2) :=
          add_le_add hcs1 hcs2
      _ = ((A ^ 2 + B ^ 2) + (B ^ 2 + C ^ 2)) * (u ^ 2 + v ^ 2) := by ring
      _ ≤ (A + C) ^ 2 * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_right hsum huv_nn
  have hAC_pos : 0 < A + C := by linarith
  have hsq_lb : (a ^ 4 / (A + C) ^ 2) * (ξ ^ 2 + η ^ 2) ≤
      (C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have ha4_le : a ^ 4 ≤ (A + C) ^ 4 := by
    have ha2_le : a ^ 2 ≤ (A + C) ^ 2 := by
      have : (A + C) ^ 2 - a ^ 2 = A ^ 2 + C ^ 2 + A * C + B ^ 2 := by linarith [hdisc]
      nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg B, mul_pos hA hC]
    nlinarith [sq_nonneg a, sq_nonneg (A + C)]
  have hnum_lb :
      (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) *
        (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ≤
      (ξ ^ 2 + η ^ 2) / X ^ 6 +
        (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2) := by
    have hκ_le : a ^ 4 / (A + C) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr ha4_le
    have h1 : (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 6) ≤ (ξ ^ 2 + η ^ 2) / X ^ 6 :=
      mul_le_of_le_one_left (by positivity) hκ_le
    have h2 : (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) * (4 * β ^ 2 * (A + C) ^ 2) =
        (4 * β ^ 2 / X ^ 2) * ((a ^ 4 / (A + C) ^ 2) * (ξ ^ 2 + η ^ 2)) := by
      field_simp [hAC_pos.ne', hX.ne']
    have h3 : (4 * β ^ 2 / X ^ 2) * ((a ^ 4 / (A + C) ^ 2) * (ξ ^ 2 + η ^ 2)) ≤
        (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_lb (by positivity)
    have hsplit : (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) *
        (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) =
        (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 6) +
        (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) * (4 * β ^ 2 * (A + C) ^ 2) := by
      ring
    linarith
  have hden_pos : 0 < Complex.normSq (gaussDet A B C X β) :=
    Complex.normSq_pos.mpr (gaussDet_ne_zero A B C hX β)
  have hden_le : Complex.normSq (gaussDet A B C X β) ≤
      (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ^ 2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (gaussDet_norm_le (β := β) hX hA hC hdisc) 2
  have hD_pos : 0 < 1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2 := by positivity
  calc (a ^ 4 / (A + C) ^ 4) *
        (X ^ 2 * (ξ ^ 2 + η ^ 2) / (1 + 4 * β ^ 2 * (A + C) ^ 2 * X ^ 4))
      = (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) *
          (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) /
          (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) ^ 2 := by
        field_simp [hX.ne', hD_pos.ne']
    _ ≤ (a ^ 4 / (A + C) ^ 4) * ((ξ ^ 2 + η ^ 2) / X ^ 2) *
          (1 / X ^ 4 + 4 * β ^ 2 * (A + C) ^ 2) /
          Complex.normSq (gaussDet A B C X β) := by
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ ((ξ ^ 2 + η ^ 2) / X ^ 6 +
          (4 * β ^ 2 / X ^ 2) * ((C * ξ - B * η) ^ 2 + (B * ξ - A * η) ^ 2)) /
          Complex.normSq (gaussDet A B C X β) :=
        div_le_div_of_nonneg_right hnum_lb hden_pos.le

/-- **Master Stationary-Phase + Gaussian-Decay Bound for `gaussQuadIntegral`**:
for $A > 0$, $C > 0$, $A C - B^2 = a^2$, and $X > 0$,
$$\|\mathcal{J}^{\mathrm{gauss}}(A, B, C, X, \beta, \xi, \eta)\| \le
  \frac{1}{\sqrt{X^{-4} + 4 \beta^2 a^2}}
  \exp\!\left(-\pi \frac{a^4}{(A + C)^4}
    \frac{X^2 (\xi^2 + \eta^2)}{1 + 4 \beta^2 (A + C)^2 X^4}\right).$$ -/
theorem norm_gaussQuadIntegral_le {A B C a X β : ℝ} (hX : 0 < X) (hA : 0 < A) (hC : 0 < C)
    (hdisc : A * C - B ^ 2 = a ^ 2) (ξ η : ℝ) :
    ‖gaussQuadIntegral A B C X β ξ η‖ ≤
      (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2)) *
      Real.exp (-(Real.pi * (a ^ 4 / (A + C) ^ 4) *
        (X ^ 2 * (ξ ^ 2 + η ^ 2) / (1 + 4 * β ^ 2 * (A + C) ^ 2 * X ^ 4)))) := by
  rw [norm_gaussQuadIntegral_eq A B C hX β ξ η]
  have hpref : 1 / Real.sqrt ‖gaussDet A B C X β‖ ≤
      1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) := by
    apply div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (gaussDet_norm_ge hX hdisc)
  have hexp : Real.exp (-(Real.pi *
        ((gaussM22 C X β * (ξ : ℂ) ^ 2 - 2 * gaussM12 B β * (ξ : ℂ) * (η : ℂ) +
          gaussM11 A X β * (η : ℂ) ^ 2) / gaussDet A B C X β).re)) ≤
      Real.exp (-(Real.pi * (a ^ 4 / (A + C) ^ 4) *
        (X ^ 2 * (ξ ^ 2 + η ^ 2) / (1 + 4 * β ^ 2 * (A + C) ^ 2 * X ^ 4)))) := by
    apply Real.exp_le_exp.mpr
    have hre := gaussDualQuad_re_ge (β := β) hX hA hC hdisc ξ η
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  exact mul_le_mul hpref hexp (Real.exp_nonneg _) (by positivity)

/-- Prefactor specialization: `1 / √(X⁻⁴ + 4 β² a²) ≤ X²`. -/
theorem inv_sqrt_gaussDet_le_sq {X β a : ℝ} (hX : 0 < X) :
    1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) ≤ X ^ 2 := by
  have h1 : 1 / X ^ 4 ≤ 1 / X ^ 4 + 4 * β ^ 2 * a ^ 2 := by
    linarith [show 0 ≤ 4 * β ^ 2 * a ^ 2 by positivity]
  have h2 : 1 / X ^ 2 ≤ Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) := by
    have : 1 / X ^ 2 = Real.sqrt (1 / X ^ 4) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show X ^ 4 = (X ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [this]
    exact Real.sqrt_le_sqrt h1
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  calc (1 : ℝ) = X ^ 2 * (1 / X ^ 2) := by field_simp [hX.ne']
    _ ≤ X ^ 2 * Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Prefactor specialization: `1 / √(X⁻⁴ + 4 β² a²) ≤ 1 / (2 |β| |a|)` for `β ≠ 0`, `a ≠ 0`. -/
theorem inv_sqrt_gaussDet_le_inv_beta_a {X β a : ℝ} (hX : 0 < X) (hβ : β ≠ 0) (ha : a ≠ 0) :
    1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) ≤ 1 / (2 * |β| * |a|) := by
  have h1 : (2 * |β| * |a|) ^ 2 ≤ 1 / X ^ 4 + 4 * β ^ 2 * a ^ 2 := by
    have : (2 * |β| * |a|) ^ 2 = 4 * β ^ 2 * a ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    linarith [show (0 : ℝ) < 1 / X ^ 4 by positivity]
  have h2 : 2 * |β| * |a| ≤ Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |β| * |a|)]
    exact Real.sqrt_le_sqrt h1
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2

/-! ### 3. Sharp 1D & 2D Gaussian Lattice Sum Bounds -/

/-- Summability of `fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)` for `0 < c`. -/
theorem summable_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | k
      · simp
      · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa [neg_sq] using hnat

/-- **Sharp 1D Gaussian Lattice Sum Bound**:
for every $c > 0$,
$$\sum_{n \in \mathbb{Z}} e^{-c n^2} \le 1 + \sqrt{\frac{\pi}{c}}.$$ -/
theorem tsum_exp_neg_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) ≤ 1 + Real.sqrt (Real.pi / c) := by
  have hnat_sum : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    have h := (summable_int_iff_summable_nat_and_neg.mp (summable_exp_neg_sq hc)).1
    simpa using h
  have hpos_le : ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / c) / 2 := by
    have hint_ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) =
        Real.sqrt (Real.pi / c) / 2 := integral_gaussian_Ioi c
    rw [← hint_ioi]
    have hpart : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) := by
      intro N
      have hstep : ∀ n : ℕ,
          Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-c * t ^ 2) := by
        intro n
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) := by fun_prop
        calc Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
            = ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              push_cast; ring
          _ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-c * t ^ 2) := by
              apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (hcont.intervalIntegrable _ _)
              intro t ht
              apply Real.exp_le_exp.mpr
              have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1
              have htsq : t ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.2]
              nlinarith
      calc ∑ n ∈ Finset.range N, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.range N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), Real.exp (-c * t ^ 2) :=
            Finset.sum_le_sum fun n _ ↦ hstep n
        _ = ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-c * t ^ 2) := by
            have hcont : Continuous (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) := by fun_prop
            have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
              (f := fun t : ℝ ↦ Real.exp (-c * t ^ 2)) (a := fun k : ℕ ↦ (k : ℝ))
              (fun k _ ↦ hcont.intervalIntegrable _ _) (n := N)
            simpa only [Nat.cast_zero] using h
        _ = ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * t ^ 2) :=
            intervalIntegral.integral_of_le (Nat.cast_nonneg N)
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ 2) := by
            apply MeasureTheory.setIntegral_mono_set
            · exact (integrable_exp_neg_mul_sq hc).integrableOn
            · exact Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _
            · exact Filter.Eventually.of_forall fun t ht ↦ ht.1
    have hshift : Summable (fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hnat_sum
    exact hshift.tsum_le_of_sum_range_le hpart
  have hsplit : ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) =
      1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2))
      (by simpa using hnat_sum)
      (by
        have hshift := (summable_nat_add_iff 1).mpr hnat_sum
        refine hshift.congr fun n ↦ ?_
        push_cast; ring_nf)]
    have h0 : ∑' n : ℕ, Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) =
        1 + ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      simp_rw [Int.cast_natCast]
      rw [hnat_sum.tsum_eq_zero_add]
      simp
    have hneg : ∑' n : ℕ, Real.exp (-c * ((-(↑n + 1) : ℤ) : ℝ) ^ 2) =
        ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      congr 1; ext n; push_cast; ring_nf
    rw [h0, hneg]
    ring
  rw [hsplit]
  linarith

end Papers.arxiv_1205_4416

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Soranzo, Emanuela Epure,
   "Practical Explicitly Invertible Approximation to 4 Decimals of Normal Cumulative
   Distribution Function Modifying Winitzki's Approximation of erf", arXiv:1211.6403,
   https://arxiv.org/abs/1211.6403. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Biquadratic-Exponential Normal CDF and Error Function Approximations

Defines the general biquadratic-exponential family of normal cumulative distribution function (CDF)
and error-function approximations from Soranzo–Epure (`arXiv:1211.6403`), together with the
five concrete parameterizations discussed in the paper, their closed-form biquadratic inverses,
full-line symmetric extensions, and first/second derivatives on `(0, ∞)`.

## Main declarations

- `Papers.arxiv_1211_6403.standardNormalCdf`: standard normal CDF
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`.
- `Papers.arxiv_1211_6403.BiquadCoeffs`,
  `Papers.arxiv_1211_6403.IsAdmissibleBiquad`: coefficient carrier and admissibility typeclass for
  biquadratic-exponential approximations `(a₁ s + a₂ s^2) / (b₀ + b₁ s + b₂ s^2)` with `s = x^2`.
- `Papers.arxiv_1211_6403.biquadRatio`, `Papers.arxiv_1211_6403.biquadExponent`,
  `Papers.arxiv_1211_6403.biquadSqrtArg`, `Papers.arxiv_1211_6403.biquadErfApprox`,
  `Papers.arxiv_1211_6403.biquadCdfApprox`, `Papers.arxiv_1211_6403.biquadCdfSym`,
  `Papers.arxiv_1211_6403.biquadErfSym`: forward approximation family and full-line odd/symmetric
  extensions.
- `Papers.arxiv_1211_6403.biquadExponentInv`, `Papers.arxiv_1211_6403.biquadErfApproxInv`,
  `Papers.arxiv_1211_6403.biquadCdfApproxInv`, `Papers.arxiv_1211_6403.biquadCdfSymInv`,
  `Papers.arxiv_1211_6403.biquadErfSymInv`: explicit closed-form inverses solving the underlying
  biquadratic equation with a single square root and logarithm.
- `Papers.arxiv_1211_6403.coeffsPhi127`, `Papers.arxiv_1211_6403.coeffsPhi735`,
  `Papers.arxiv_1211_6403.coeffsErf147`, `Papers.arxiv_1211_6403.coeffsPhiSimple`,
  `Papers.arxiv_1211_6403.coeffsErfSimple`: the five concrete parameterizations and their
  `IsAdmissibleBiquad` instances.
- `Papers.arxiv_1211_6403.phi127`, `Papers.arxiv_1211_6403.phi735`,
  `Papers.arxiv_1211_6403.erf147`, `Papers.arxiv_1211_6403.phiSimple`,
  `Papers.arxiv_1211_6403.erfSimple`, `Papers.arxiv_1211_6403.phiSimpleSym`: named
  approximations from the paper, together with CDF/erf coupling identities and explicit derivatives
  `hasDerivAt_biquadCdfApprox`, `hasDerivAt_biquadCdfApproxDeriv`.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- `\label{normalCDF}`: `standardNormalCdf`, `standardNormalCdf_eq_erf`, `erf_eq_standardNormalCdf`,
  `standardNormalCdf_neg`.
- `\label{eq:Wini1.2735457}`: `coeffsPhi127`, `phi127`, `phi127_eq`.
- `\label{eq:Wini735}`: `coeffsPhi735`, `phi735`, `phi735_eq`, `phi735_eq_erf147`.
- `\label{eq:Wini147}`: `coeffsErf147`, `erf147`, `erf147_eq`.
- `\label{eq:ourPhiSimple}`: `coeffsPhiSimple`, `phiSimple`, `phiSimple_eq`, `phiSimpleSym`.
- `erfSimple` (Section remarks after `\label{eq:ourPhiSimple}`): `coeffsErfSimple`, `erfSimple`,
  `erfSimple_eq_phiSimple`, `erfSimple_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open MeasureTheory ProbabilityTheory Real

/-! ### Standard Normal CDF and Error Function Identities -/

/-- The standard normal cumulative distribution function
$\Phi(x) = \int_{-\infty}^x (2\pi)^{-1/2} e^{-t^2/2}\,dt$. -/
noncomputable def standardNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Defining formula for `standardNormalCdf`. -/
theorem standardNormalCdf_def (x : ℝ) :
    standardNormalCdf x = cdf (gaussianReal 0 1) x := rfl

/-- Integral representation $\Phi(x) = \int_{-\infty}^x (2\pi)^{-1/2} e^{-t^2/2}\,dt$ matching
the source paper's defining equation. -/
theorem standardNormalCdf_eq_integral (x : ℝ) :
    standardNormalCdf x = ∫ t in Set.Iic x, gaussianPDFReal 0 1 t := by
  have h := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x
  have hcdf := TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero x
  rw [standardNormalCdf_def, hcdf, h]

/-- Explicit integral representation $\Phi(x) = \int_{-\infty}^x (2\pi)^{-1/2} e^{-t^2/2}\,dt$
matching `\label{normalCDF}` verbatim. -/
theorem standardNormalCdf_eq_integral_explicit (x : ℝ) :
    standardNormalCdf x =
      ∫ t in Set.Iic x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  rw [standardNormalCdf_eq_integral]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  ring_nf

/-- Formula $\Phi(x) = \frac{1}{2} + \frac{1}{2}\,\mathrm{erf}(x / \sqrt{2})$ for all
$x \in \mathbb{R}$. -/
theorem standardNormalCdf_eq_erf (x : ℝ) :
    standardNormalCdf x = 1 / 2 + 1 / 2 * TauCeti.Real.erf (x / Real.sqrt 2) := by
  rw [standardNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
  ring

/-- Formula $\mathrm{erf}(x) = 2\Phi(x\sqrt{2}) - 1$ for all $x \in \mathbb{R}$. -/
theorem erf_eq_standardNormalCdf (x : ℝ) :
    TauCeti.Real.erf x = 2 * standardNormalCdf (x * Real.sqrt 2) - 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [standardNormalCdf_eq_erf, mul_div_cancel_right₀ x hs2]
  ring

/-- Symmetry formula $\Phi(-x) = 1 - \Phi(x)$ for all $x \in \mathbb{R}$. -/
theorem standardNormalCdf_neg (x : ℝ) :
    standardNormalCdf (-x) = 1 - standardNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Value of the standard normal CDF at the origin: $\Phi(0) = 1/2$. -/
@[simp, grind =]
theorem standardNormalCdf_zero : standardNormalCdf 0 = 1 / 2 := by
  simp [standardNormalCdf_eq_erf]

/-- Strict positivity $\Phi(x) > 0$ for all $x \in \mathbb{R}$. -/
theorem standardNormalCdf_pos (x : ℝ) : 0 < standardNormalCdf x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Strict upper bound $\Phi(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem standardNormalCdf_lt_one (x : ℝ) : standardNormalCdf x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Lower bound $\frac{1}{2} \le \Phi(x)$ for all $x \ge 0$. -/
theorem half_le_standardNormalCdf {x : ℝ} (hx : 0 ≤ x) : 1 / 2 ≤ standardNormalCdf x := by
  rw [← standardNormalCdf_zero]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hx

/-! ### Biquadratic-Exponential Coefficient Structure and Admissibility -/

/-- Rational-biquadratic parameter tuple $(a_1, a_2, b_0, b_1, b_2)$ representing the exponent
$u(x) = x^2 (a_1 + a_2 x^2) / (b_0 + b_1 x^2 + b_2 x^4)$. -/
@[ext]
structure BiquadCoeffs where
  /-- Quadratic numerator coefficient $a_1$. -/
  a1 : ℝ
  /-- Quartic numerator coefficient $a_2$. -/
  a2 : ℝ
  /-- Constant denominator coefficient $b_0$. -/
  b0 : ℝ
  /-- Quadratic denominator coefficient $b_1$. -/
  b1 : ℝ
  /-- Quartic denominator coefficient $b_2$. -/
  b2 : ℝ

/-- Admissibility hypotheses guaranteeing positivity, strict monotonicity on $[0, \infty)$, and
closed-form biquadratic invertibility of `biquadCdfApprox c` and `biquadErfApprox c`. -/
class IsAdmissibleBiquad (c : BiquadCoeffs) : Prop where
  /-- Strict positivity of $a_1$. -/
  a1_pos : 0 < c.a1
  /-- Strict positivity of $a_2$. -/
  a2_pos : 0 < c.a2
  /-- Strict positivity of $b_0$. -/
  b0_pos : 0 < c.b0
  /-- Nonnegativity of $b_1$. -/
  b1_nonneg : 0 ≤ c.b1
  /-- Nonnegativity of $b_2$. -/
  b2_nonneg : 0 ≤ c.b2
  /-- Strict monotonicity determinant condition $a_2 b_1 > a_1 b_2$. -/
  det_pos : c.a1 * c.b2 < c.a2 * c.b1

/-- Numerator quadratic $N(s) = a_1 s + a_2 s^2$ in $s = x^2$. -/
noncomputable def biquadNum (c : BiquadCoeffs) (s : ℝ) : ℝ :=
  c.a1 * s + c.a2 * s ^ 2

/-- Denominator quadratic $D(s) = b_0 + b_1 s + b_2 s^2$ in $s = x^2$. -/
noncomputable def biquadDen (c : BiquadCoeffs) (s : ℝ) : ℝ :=
  c.b0 + c.b1 * s + c.b2 * s ^ 2

/-- Ratio $R(s) = (a_1 + a_2 s) / (b_0 + b_1 s + b_2 s^2)$ in $s = x^2$. -/
noncomputable def biquadRatio (c : BiquadCoeffs) (s : ℝ) : ℝ :=
  (c.a1 + c.a2 * s) / biquadDen c s

/-- Exponent function $u(x) = x^2 R(x^2) = (a_1 x^2 + a_2 x^4) / (b_0 + b_1 x^2 + b_2 x^4)$. -/
noncomputable def biquadExponent (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  biquadNum c (x ^ 2) / biquadDen c (x ^ 2)

/-- Radicand $w(x) = 1 - e^{-u(x)}$ inside the approximation square root. -/
noncomputable def biquadSqrtArg (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  1 - Real.exp (-biquadExponent c x)

/-- Biquadratic-exponential error-function approximation $\sqrt{1 - e^{-u(x)}}$ for $x \ge 0$. -/
noncomputable def biquadErfApprox (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  Real.sqrt (biquadSqrtArg c x)

/-- Biquadratic-exponential normal CDF approximation $\frac{1}{2} + \frac{1}{2}\sqrt{1 - e^{-u(x)}}$
for $x \ge 0$. -/
noncomputable def biquadCdfApprox (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * biquadErfApprox c x

/-- Symmetric full-line extension of `biquadCdfApprox c` using $\Phi(-x) = 1 - \Phi(x)$. -/
noncomputable def biquadCdfSym (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  if 0 ≤ x then biquadCdfApprox c x else 1 - biquadCdfApprox c (-x)

/-- Odd full-line extension of `biquadErfApprox c`. -/
noncomputable def biquadErfSym (c : BiquadCoeffs) (x : ℝ) : ℝ :=
  if 0 ≤ x then biquadErfApprox c x else -biquadErfApprox c (-x)

/-- Upper endpoint of the range of `biquadErfApprox c` on $[0, \infty)$: $1$ when $b_2 = 0$, and
$\sqrt{1 - e^{-a_2 / b_2}} < 1$ when $b_2 > 0$. -/
noncomputable def biquadErfUpper (c : BiquadCoeffs) : ℝ :=
  if c.b2 = 0 then 1 else Real.sqrt (1 - Real.exp (-(c.a2 / c.b2)))

/-- Upper endpoint of the range of `biquadCdfApprox c` on $[0, \infty)$. -/
noncomputable def biquadCdfUpper (c : BiquadCoeffs) : ℝ :=
  1 / 2 + 1 / 2 * biquadErfUpper c

/-- Closed-form inverse of `biquadExponent c` on $[0, \infty)$, solving the quadratic equation
$(a_2 - b_2 v) s^2 - (b_1 v - a_1) s - b_0 v = 0$ in $s = x^2$. -/
noncomputable def biquadExponentInv (c : BiquadCoeffs) (v : ℝ) : ℝ :=
  let A := c.a2 - c.b2 * v
  let B := c.b1 * v - c.a1
  let C := c.b0 * v
  Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A))

/-- Explicit inverse of `biquadErfApprox c` on $[0, \mathrm{biquadErfUpper}(c))$. -/
noncomputable def biquadErfApproxInv (c : BiquadCoeffs) (y : ℝ) : ℝ :=
  biquadExponentInv c (-Real.log (1 - y ^ 2))

/-- Explicit inverse of `biquadCdfApprox c` on $[1/2, \mathrm{biquadCdfUpper}(c))$. -/
noncomputable def biquadCdfApproxInv (c : BiquadCoeffs) (p : ℝ) : ℝ :=
  biquadErfApproxInv c (2 * p - 1)

/-- Explicit symmetric full-line inverse of `biquadCdfSym c` on
$(1 - \mathrm{biquadCdfUpper}(c), \mathrm{biquadCdfUpper}(c))$. -/
noncomputable def biquadCdfSymInv (c : BiquadCoeffs) (p : ℝ) : ℝ :=
  if 1 / 2 ≤ p then biquadCdfApproxInv c p else -biquadCdfApproxInv c (1 - p)

/-- Explicit odd full-line inverse of `biquadErfSym c` on
$(-\mathrm{biquadErfUpper}(c), \mathrm{biquadErfUpper}(c))$. -/
noncomputable def biquadErfSymInv (c : BiquadCoeffs) (y : ℝ) : ℝ :=
  if 0 ≤ y then biquadErfApproxInv c y else -biquadErfApproxInv c (-y)

section BasicIdentities

variable (c : BiquadCoeffs)

/-- Defining formula for `biquadNum`. -/
theorem biquadNum_def (s : ℝ) : biquadNum c s = c.a1 * s + c.a2 * s ^ 2 := rfl

/-- Defining formula for `biquadDen`. -/
theorem biquadDen_def (s : ℝ) : biquadDen c s = c.b0 + c.b1 * s + c.b2 * s ^ 2 := rfl

/-- Defining formula for `biquadRatio`. -/
theorem biquadRatio_def (s : ℝ) :
    biquadRatio c s = (c.a1 + c.a2 * s) / biquadDen c s := rfl

/-- Defining formula for `biquadExponent`. -/
theorem biquadExponent_def (x : ℝ) :
    biquadExponent c x = biquadNum c (x ^ 2) / biquadDen c (x ^ 2) := rfl

/-- Defining formula for `biquadSqrtArg`. -/
theorem biquadSqrtArg_def (x : ℝ) :
    biquadSqrtArg c x = 1 - Real.exp (-biquadExponent c x) := rfl

/-- Ratio factorization $u(x) = x^2 R(x^2)$. -/
theorem biquadExponent_eq_sq_mul_ratio (x : ℝ) :
    biquadExponent c x = x ^ 2 * biquadRatio c (x ^ 2) := by
  simp only [biquadExponent, biquadNum, biquadRatio]
  ring

/-- Defining formula for `biquadCdfApprox c x` in terms of `biquadErfApprox c x`. -/
theorem biquadCdfApprox_eq_erf (x : ℝ) :
    biquadCdfApprox c x = 1 / 2 + 1 / 2 * biquadErfApprox c x := rfl

/-- Rational formula for `biquadCdfApprox c x`. -/
theorem biquadCdfApprox_def (x : ℝ) :
    biquadCdfApprox c x = 1 / 2 + 1 / 2 * Real.sqrt (1 - Real.exp (-biquadExponent c x)) := rfl

/-- Defining formula for `biquadErfApprox c x` in terms of `biquadSqrtArg c x`. -/
theorem biquadErfApprox_eq_sqrt (x : ℝ) :
    biquadErfApprox c x = Real.sqrt (biquadSqrtArg c x) := rfl

/-- Rational formula for `biquadErfApprox c x`. -/
theorem biquadErfApprox_def (x : ℝ) :
    biquadErfApprox c x = Real.sqrt (1 - Real.exp (-biquadExponent c x)) := rfl

/-- Defining formula for `biquadErfUpper`. -/
theorem biquadErfUpper_def :
    biquadErfUpper c =
      if c.b2 = 0 then 1 else Real.sqrt (1 - Real.exp (-(c.a2 / c.b2))) := rfl

/-- Defining formula for `biquadCdfUpper`. -/
theorem biquadCdfUpper_def :
    biquadCdfUpper c = 1 / 2 + 1 / 2 * biquadErfUpper c := rfl

/-- Defining formula for `biquadExponentInv`. -/
theorem biquadExponentInv_def (v : ℝ) :
    biquadExponentInv c v =
      let A := c.a2 - c.b2 * v
      let B := c.b1 * v - c.a1
      let C := c.b0 * v
      Real.sqrt ((B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) := rfl

/-- Defining formula for `biquadErfApproxInv`. -/
theorem biquadErfApproxInv_def (y : ℝ) :
    biquadErfApproxInv c y = biquadExponentInv c (-Real.log (1 - y ^ 2)) := rfl

/-- Defining formula for `biquadCdfApproxInv`. -/
theorem biquadCdfApproxInv_def (p : ℝ) :
    biquadCdfApproxInv c p = biquadErfApproxInv c (2 * p - 1) := rfl

/-- Value of `biquadCdfSymInv c p` on the upper half `[1/2, ∞)`. -/
@[grind =]
theorem biquadCdfSymInv_of_half_le {p : ℝ} (hp : 1 / 2 ≤ p) :
    biquadCdfSymInv c p = biquadCdfApproxInv c p := by
  rw [biquadCdfSymInv]
  split_ifs with h
  · rfl
  · exact False.elim (h hp)

/-- Value of `biquadCdfSymInv c p` on the lower half `(-∞, 1/2)`. -/
@[grind =]
theorem biquadCdfSymInv_of_lt_half {p : ℝ} (hp : p < 1 / 2) :
    biquadCdfSymInv c p = -biquadCdfApproxInv c (1 - p) := by
  rw [biquadCdfSymInv]
  split_ifs with h
  · exact False.elim (not_le.mpr hp h)
  · rfl

@[simp, grind =]
theorem biquadErfSymInv_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    biquadErfSymInv c y = biquadErfApproxInv c y := by
  simp [biquadErfSymInv, hy]

@[simp, grind =]
theorem biquadErfSymInv_of_neg {y : ℝ} (hy : y < 0) :
    biquadErfSymInv c y = -biquadErfApproxInv c (-y) := by
  simp [biquadErfSymInv, not_le.mpr hy]

@[simp, grind =]
theorem biquadNum_zero : biquadNum c 0 = 0 := by simp [biquadNum]

@[simp, grind =]
theorem biquadDen_zero : biquadDen c 0 = c.b0 := by simp [biquadDen]

@[simp, grind =]
theorem biquadExponent_zero : biquadExponent c 0 = 0 := by simp [biquadExponent]

@[simp, grind =]
theorem biquadExponent_neg (x : ℝ) : biquadExponent c (-x) = biquadExponent c x := by
  simp [biquadExponent]

@[simp, grind =]
theorem biquadErfApprox_zero : biquadErfApprox c 0 = 0 := by
  simp [biquadErfApprox, biquadSqrtArg]

@[simp, grind =]
theorem biquadCdfApprox_zero : biquadCdfApprox c 0 = 1 / 2 := by
  simp [biquadCdfApprox]

@[simp, grind =]
theorem biquadErfApprox_neg (x : ℝ) : biquadErfApprox c (-x) = biquadErfApprox c x := by
  simp [biquadErfApprox, biquadSqrtArg]

@[simp, grind =]
theorem biquadCdfApprox_neg (x : ℝ) : biquadCdfApprox c (-x) = biquadCdfApprox c x := by
  simp [biquadCdfApprox]

@[simp, grind =]
theorem biquadCdfSym_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    biquadCdfSym c x = biquadCdfApprox c x := by
  simp [biquadCdfSym, hx]

@[simp, grind =]
theorem biquadCdfSym_of_neg {x : ℝ} (hx : x < 0) :
    biquadCdfSym c x = 1 - biquadCdfApprox c (-x) := by
  simp [biquadCdfSym, not_le.mpr hx]

/-- Symmetry identity `biquadCdfSym c (-x) = 1 - biquadCdfSym c x` for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem biquadCdfSym_neg (x : ℝ) : biquadCdfSym c (-x) = 1 - biquadCdfSym c x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [biquadCdfSym_of_neg c hx, biquadCdfSym_of_nonneg c (neg_pos.mpr hx).le]
    ring
  · simp only [neg_zero, biquadCdfSym_of_nonneg c le_rfl, biquadCdfApprox_zero]
    norm_num
  · rw [biquadCdfSym_of_nonneg c hx.le, biquadCdfSym_of_neg c (neg_lt_zero.mpr hx), neg_neg]

@[simp, grind =]
theorem biquadErfSym_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    biquadErfSym c x = biquadErfApprox c x := by
  simp [biquadErfSym, hx]

@[simp, grind =]
theorem biquadErfSym_of_neg {x : ℝ} (hx : x < 0) :
    biquadErfSym c x = -biquadErfApprox c (-x) := by
  simp [biquadErfSym, not_le.mpr hx]

/-- Oddness identity `biquadErfSym c (-x) = -biquadErfSym c x` for all $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem biquadErfSym_neg (x : ℝ) : biquadErfSym c (-x) = -biquadErfSym c x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [biquadErfSym_of_neg c hx, biquadErfSym_of_nonneg c (neg_pos.mpr hx).le, neg_neg]
  · simp
  · rw [biquadErfSym_of_nonneg c hx.le, biquadErfSym_of_neg c (neg_lt_zero.mpr hx), neg_neg]

/-- Relation $\Phi_c(x) = \frac{1}{2} + \frac{1}{2}\,\mathrm{erf}_c(x)$ for the symmetric and odd
full-line extensions. -/
theorem biquadCdfSym_eq_erfSym (x : ℝ) :
    biquadCdfSym c x = 1 / 2 + 1 / 2 * biquadErfSym c x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [biquadCdfSym_of_nonneg c hx, biquadErfSym_of_nonneg c hx, biquadCdfApprox]
  · rw [biquadCdfSym_of_neg c hx, biquadErfSym_of_neg c hx, biquadCdfApprox]
    ring

/-- Positivity of `biquadDen c s` for every $s \ge 0$ under `IsAdmissibleBiquad c`. -/
theorem biquadDen_pos [IsAdmissibleBiquad c] {s : ℝ} (hs : 0 ≤ s) : 0 < biquadDen c s := by
  have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos
  have hb1 : 0 ≤ c.b1 := IsAdmissibleBiquad.b1_nonneg
  have hb2 : 0 ≤ c.b2 := IsAdmissibleBiquad.b2_nonneg
  rw [biquadDen_def]
  have h1 : 0 ≤ c.b1 * s := mul_nonneg hb1 hs
  have h2 : 0 ≤ c.b2 * s ^ 2 := mul_nonneg hb2 (sq_nonneg s)
  linarith

/-- Nonnegativity of `biquadExponent c x` for every $x \in \mathbb{R}$. -/
theorem biquadExponent_nonneg [IsAdmissibleBiquad c] (x : ℝ) : 0 ≤ biquadExponent c x := by
  have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hden := biquadDen_pos c (sq_nonneg x)
  have hnum : 0 ≤ biquadNum c (x ^ 2) := by
    rw [biquadNum_def]
    positivity
  exact div_nonneg hnum hden.le

/-- Strict positivity of `biquadExponent c x` for every $x \ne 0$. -/
theorem biquadExponent_pos [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    0 < biquadExponent c x := by
  have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hs : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hnum : 0 < biquadNum c (x ^ 2) := by
    rw [biquadNum_def]
    positivity
  exact div_pos hnum (biquadDen_pos c hs.le)

/-- Strict positivity of `biquadSqrtArg c x` for every $x \ne 0$. -/
theorem biquadSqrtArg_pos [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    0 < biquadSqrtArg c x := by
  rw [biquadSqrtArg, sub_pos, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (biquadExponent_pos c hx)

/-- Strict upper bound `biquadSqrtArg c x < 1` for every $x \in \mathbb{R}$. -/
theorem biquadSqrtArg_lt_one (x : ℝ) : biquadSqrtArg c x < 1 := by
  rw [biquadSqrtArg]
  linarith [Real.exp_pos (-biquadExponent c x)]

/-- Nonnegativity `0 ≤ biquadSqrtArg c x` for every $x \in \mathbb{R}$. -/
theorem biquadSqrtArg_nonneg [IsAdmissibleBiquad c] (x : ℝ) : 0 ≤ biquadSqrtArg c x := by
  by_cases hx : x = 0
  · subst hx; simp [biquadSqrtArg]
  · exact (biquadSqrtArg_pos c hx).le

/-- Strict upper bound `biquadErfApprox c x < 1` for every $x \in \mathbb{R}$. -/
theorem biquadErfApprox_lt_one (x : ℝ) : biquadErfApprox c x < 1 :=
  (Real.sqrt_lt' one_pos).mpr (by simpa [one_pow] using biquadSqrtArg_lt_one c x)

/-- Strict positivity `0 < biquadErfApprox c x` for every $x \ne 0$. -/
theorem biquadErfApprox_pos [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    0 < biquadErfApprox c x :=
  Real.sqrt_pos.mpr (biquadSqrtArg_pos c hx)

/-- Strict two-sided bounds $1/2 < \Phi_c(x) < 1$ for every $x \ne 0$. -/
theorem half_lt_biquadCdfApprox [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    1 / 2 < biquadCdfApprox c x := by
  rw [biquadCdfApprox]
  linarith [biquadErfApprox_pos c hx]

/-- Strict upper bound $\Phi_c(x) < 1$ for every $x \in \mathbb{R}$. -/
theorem biquadCdfApprox_lt_one (x : ℝ) : biquadCdfApprox c x < 1 := by
  rw [biquadCdfApprox]
  linarith [biquadErfApprox_lt_one c x]

/-- Strict two-sided bounds $0 < \Phi_c^{\mathrm{sym}}(x) < 1$ for every $x \in \mathbb{R}$. -/
theorem biquadCdfSym_pos [IsAdmissibleBiquad c] (x : ℝ) : 0 < biquadCdfSym c x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [biquadCdfSym_of_nonneg c hx]
    by_cases h0 : x = 0
    · subst h0; norm_num
    · linarith [half_lt_biquadCdfApprox c h0]
  · rw [biquadCdfSym_of_neg c hx]
    linarith [biquadCdfApprox_lt_one c (-x)]

/-- Strict upper bound $\Phi_c^{\mathrm{sym}}(x) < 1$ for every $x \in \mathbb{R}$. -/
theorem biquadCdfSym_lt_one [IsAdmissibleBiquad c] (x : ℝ) : biquadCdfSym c x < 1 := by
  have h := biquadCdfSym_pos c (-x)
  rw [biquadCdfSym_neg] at h
  linarith

end BasicIdentities

/-! ### Derivatives of `biquadExponent`, `biquadCdfApprox`, and First Derivative -/

section Derivatives

variable (c : BiquadCoeffs)

/-- Derivative in $s = x^2$ of the biquadratic ratio:
$u_s(s) = \frac{(a_1 + 2 a_2 s) D(s) - N(s) (b_1 + 2 b_2 s)}{D(s)^2}$. -/
noncomputable def biquadExponentSDeriv (s : ℝ) : ℝ :=
  ((c.a1 + 2 * c.a2 * s) * biquadDen c s - biquadNum c s * (c.b1 + 2 * c.b2 * s)) /
    biquadDen c s ^ 2

/-- Second derivative in $s = x^2$ of the biquadratic ratio. -/
noncomputable def biquadExponentSSDeriv (s : ℝ) : ℝ :=
  (((2 * c.a2 * biquadDen c s - 2 * c.b2 * biquadNum c s) * biquadDen c s) -
      2 * (c.b1 + 2 * c.b2 * s) *
        ((c.a1 + 2 * c.a2 * s) * biquadDen c s - biquadNum c s * (c.b1 + 2 * c.b2 * s))) /
    biquadDen c s ^ 3

/-- First $x$-derivative of `biquadExponent c` evaluated at $x$. -/
noncomputable def biquadExponentDeriv (x : ℝ) : ℝ :=
  2 * x * biquadExponentSDeriv c (x ^ 2)

/-- Second $x$-derivative of `biquadExponent c` evaluated at $x$. -/
noncomputable def biquadExponentSDerivX (x : ℝ) : ℝ :=
  2 * biquadExponentSDeriv c (x ^ 2) + 4 * x ^ 2 * biquadExponentSSDeriv c (x ^ 2)

/-- First derivative of `biquadCdfApprox c` at $x \ne 0$. -/
noncomputable def biquadCdfApproxDeriv (x : ℝ) : ℝ :=
  Real.exp (-biquadExponent c x) * biquadExponentDeriv c x / (4 * biquadErfApprox c x)

/-- Second derivative of `biquadCdfApprox c` at $x \ne 0$. -/
noncomputable def biquadCdfApproxSDeriv (x : ℝ) : ℝ :=
  let eu := Real.exp (-biquadExponent c x)
  let w := biquadSqrtArg c x
  let sw := biquadErfApprox c x
  let ux := biquadExponentDeriv c x
  let uxx := biquadExponentSDerivX c x
  eu * ((uxx - ux ^ 2) * w - eu * ux ^ 2 / 2) / (4 * w * sw)

/-- Defining formula for `biquadExponentSDeriv`. -/
theorem biquadExponentSDeriv_def (s : ℝ) :
    biquadExponentSDeriv c s =
      ((c.a1 + 2 * c.a2 * s) * biquadDen c s - biquadNum c s * (c.b1 + 2 * c.b2 * s)) /
        biquadDen c s ^ 2 := rfl

/-- Defining formula for `biquadExponentSSDeriv`. -/
theorem biquadExponentSSDeriv_def (s : ℝ) :
    biquadExponentSSDeriv c s =
      (((2 * c.a2 * biquadDen c s - 2 * c.b2 * biquadNum c s) * biquadDen c s) -
          2 * (c.b1 + 2 * c.b2 * s) *
            ((c.a1 + 2 * c.a2 * s) * biquadDen c s - biquadNum c s * (c.b1 + 2 * c.b2 * s))) /
        biquadDen c s ^ 3 := rfl

/-- Defining formula for `biquadExponentDeriv`. -/
theorem biquadExponentDeriv_def (x : ℝ) :
    biquadExponentDeriv c x = 2 * x * biquadExponentSDeriv c (x ^ 2) := rfl

/-- Defining formula for `biquadExponentSDerivX`. -/
theorem biquadExponentSDerivX_def (x : ℝ) :
    biquadExponentSDerivX c x =
      2 * biquadExponentSDeriv c (x ^ 2) + 4 * x ^ 2 * biquadExponentSSDeriv c (x ^ 2) := rfl

/-- Defining formula for `biquadCdfApproxDeriv`. -/
theorem biquadCdfApproxDeriv_def (x : ℝ) :
    biquadCdfApproxDeriv c x =
      Real.exp (-biquadExponent c x) * biquadExponentDeriv c x / (4 * biquadErfApprox c x) :=
  rfl

/-- Defining formula for `biquadCdfApproxSDeriv`. -/
theorem biquadCdfApproxSDeriv_def (x : ℝ) :
    biquadCdfApproxSDeriv c x =
      let eu := Real.exp (-biquadExponent c x)
      let w := biquadSqrtArg c x
      let sw := biquadErfApprox c x
      let ux := biquadExponentDeriv c x
      let uxx := biquadExponentSDerivX c x
      eu * ((uxx - ux ^ 2) * w - eu * ux ^ 2 / 2) / (4 * w * sw) := rfl

/-- Algebraic expansion of `biquadExponentSDeriv c s` numerator showing strict positivity under
`IsAdmissibleBiquad c`. -/
theorem biquadExponentSDeriv_num_eq (s : ℝ) :
    (c.a1 + 2 * c.a2 * s) * biquadDen c s - biquadNum c s * (c.b1 + 2 * c.b2 * s) =
      c.a1 * c.b0 + 2 * c.a2 * c.b0 * s + (c.a2 * c.b1 - c.a1 * c.b2) * s ^ 2 := by
  simp only [biquadNum, biquadDen]
  ring

/-- Strict positivity of `biquadExponentSDeriv c s` for all $s \ge 0$ when
`IsAdmissibleBiquad c`. -/
theorem biquadExponentSDeriv_pos [IsAdmissibleBiquad c] {s : ℝ} (hs : 0 ≤ s) :
    0 < biquadExponentSDeriv c s := by
  rw [biquadExponentSDeriv, biquadExponentSDeriv_num_eq]
  have ha1 : 0 < c.a1 := IsAdmissibleBiquad.a1_pos
  have ha2 : 0 < c.a2 := IsAdmissibleBiquad.a2_pos
  have hb0 : 0 < c.b0 := IsAdmissibleBiquad.b0_pos
  have hdet : 0 < c.a2 * c.b1 - c.a1 * c.b2 := sub_pos.mpr IsAdmissibleBiquad.det_pos
  have hden : 0 < biquadDen c s := biquadDen_pos c hs
  have hnum : 0 < c.a1 * c.b0 + 2 * c.a2 * c.b0 * s + (c.a2 * c.b1 - c.a1 * c.b2) * s ^ 2 := by
    positivity
  exact div_pos hnum (sq_pos_of_pos hden)

/-- Strict positivity of `biquadExponentDeriv c x` for $x > 0$ when `IsAdmissibleBiquad c`. -/
theorem biquadExponentDeriv_pos [IsAdmissibleBiquad c] {x : ℝ} (hx : 0 < x) :
    0 < biquadExponentDeriv c x := by
  rw [biquadExponentDeriv]
  exact mul_pos (mul_pos two_pos hx) (biquadExponentSDeriv_pos c (sq_nonneg x))

/-- Strict positivity of `biquadCdfApproxDeriv c x` for $x > 0$ when `IsAdmissibleBiquad c`. -/
theorem biquadCdfApproxDeriv_pos [IsAdmissibleBiquad c] {x : ℝ} (hx : 0 < x) :
    0 < biquadCdfApproxDeriv c x := by
  rw [biquadCdfApproxDeriv]
  exact div_pos (mul_pos (Real.exp_pos _) (biquadExponentDeriv_pos c hx))
    (mul_pos (by norm_num) (biquadErfApprox_pos c hx.ne'))

private lemma hasDerivAt_biquadNum (s : ℝ) :
    HasDerivAt (biquadNum c) (c.a1 + 2 * c.a2 * s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c.a1 * t) c.a1 s := by
    simpa using (hasDerivAt_id s).const_mul c.a1
  have h2 : HasDerivAt (fun t : ℝ ↦ c.a2 * t ^ 2) (2 * c.a2 * s) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow 2 s).const_mul c.a2)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_biquadDen (s : ℝ) :
    HasDerivAt (biquadDen c) (c.b1 + 2 * c.b2 * s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c.b0 + c.b1 * t) c.b1 s := by
    simpa using ((hasDerivAt_id s).const_mul c.b1).const_add c.b0
  have h2 : HasDerivAt (fun t : ℝ ↦ c.b2 * t ^ 2) (2 * c.b2 * s) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow 2 s).const_mul c.b2)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_biquadExponentS [IsAdmissibleBiquad c] {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t ↦ biquadNum c t / biquadDen c t) (biquadExponentSDeriv c s) s :=
  (hasDerivAt_biquadNum c s).fun_div (hasDerivAt_biquadDen c s) (biquadDen_pos c hs).ne'

/-- Derivative of `biquadExponent c` on $\mathbb{R}$. -/
theorem hasDerivAt_biquadExponent [IsAdmissibleBiquad c] (x : ℝ) :
    HasDerivAt (biquadExponent c) (biquadExponentDeriv c x) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
    refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [sq])).congr_deriv ?_
    simp; ring
  have hN : HasDerivAt (fun t : ℝ ↦ biquadNum c (t ^ 2))
      ((c.a1 + 2 * c.a2 * x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x (h := fun t : ℝ ↦ t ^ 2) (hasDerivAt_biquadNum c (x ^ 2)) hsq
  have hD : HasDerivAt (fun t : ℝ ↦ biquadDen c (t ^ 2))
      ((c.b1 + 2 * c.b2 * x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x (h := fun t : ℝ ↦ t ^ 2) (hasDerivAt_biquadDen c (x ^ 2)) hsq
  change HasDerivAt (fun t : ℝ ↦ biquadNum c (t ^ 2) / biquadDen c (t ^ 2))
    (biquadExponentDeriv c x) x
  refine (hN.fun_div hD (biquadDen_pos c (sq_nonneg x)).ne').congr_deriv ?_
  rw [biquadExponentDeriv, biquadExponentSDeriv]
  ring

/-- Derivative of `biquadExponentSDeriv c` for $s \ge 0$. -/
theorem hasDerivAt_biquadExponentSDeriv [IsAdmissibleBiquad c] {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (biquadExponentSDeriv c) (biquadExponentSSDeriv c s) s := by
  have hden_pos := biquadDen_pos c hs
  have hN := hasDerivAt_biquadNum c s
  have hD := hasDerivAt_biquadDen c s
  have hN' : HasDerivAt (fun t : ℝ ↦ c.a1 + 2 * c.a2 * t) (2 * c.a2) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * c.a2)).const_add c.a1
  have hD' : HasDerivAt (fun t : ℝ ↦ c.b1 + 2 * c.b2 * t) (2 * c.b2) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * c.b2)).const_add c.b1
  have hnum : HasDerivAt
      (fun t ↦ (c.a1 + 2 * c.a2 * t) * biquadDen c t - biquadNum c t * (c.b1 + 2 * c.b2 * t))
      ((2 * c.a2 * biquadDen c s + (c.a1 + 2 * c.a2 * s) * (c.b1 + 2 * c.b2 * s)) -
        ((c.a1 + 2 * c.a2 * s) * (c.b1 + 2 * c.b2 * s) + biquadNum c s * (2 * c.b2))) s :=
    (hN'.fun_mul hD).sub (hN.fun_mul hD')
  have hden2 : HasDerivAt (fun t ↦ biquadDen c t ^ 2)
      (2 * biquadDen c s * (c.b1 + 2 * c.b2 * s)) s := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hD.fun_pow 2
  refine (hnum.fun_div hden2 (pow_ne_zero 2 hden_pos.ne')).congr_deriv ?_
  rw [biquadExponentSSDeriv]
  field_simp [hden_pos.ne']
  ring

/-- Derivative of `biquadExponentDeriv c` on $\mathbb{R}$. -/
theorem hasDerivAt_biquadExponentDeriv [IsAdmissibleBiquad c] (x : ℝ) :
    HasDerivAt (biquadExponentDeriv c) (biquadExponentSDerivX c x) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
    refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [sq])).congr_deriv ?_
    simp; ring
  have hN : HasDerivAt (fun t : ℝ ↦ biquadNum c (t ^ 2))
      ((c.a1 + 2 * c.a2 * x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x (h := fun t : ℝ ↦ t ^ 2) (hasDerivAt_biquadNum c (x ^ 2)) hsq
  have hD : HasDerivAt (fun t : ℝ ↦ biquadDen c (t ^ 2))
      ((c.b1 + 2 * c.b2 * x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp x (h := fun t : ℝ ↦ t ^ 2) (hasDerivAt_biquadDen c (x ^ 2)) hsq
  have hN' : HasDerivAt (fun t : ℝ ↦ c.a1 + 2 * c.a2 * t ^ 2) (2 * c.a2 * (2 * x)) x :=
    (hsq.const_mul (2 * c.a2)).const_add c.a1
  have hD' : HasDerivAt (fun t : ℝ ↦ c.b1 + 2 * c.b2 * t ^ 2) (2 * c.b2 * (2 * x)) x :=
    (hsq.const_mul (2 * c.b2)).const_add c.b1
  have hnum := (hN'.fun_mul hD).sub (hN.fun_mul hD')
  have hden2 : HasDerivAt (fun t : ℝ ↦ biquadDen c (t ^ 2) ^ 2)
      (2 * biquadDen c (x ^ 2) * ((c.b1 + 2 * c.b2 * x ^ 2) * (2 * x))) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hD.fun_pow 2
  have hus : HasDerivAt (fun t : ℝ ↦ biquadExponentSDeriv c (t ^ 2))
      (biquadExponentSSDeriv c (x ^ 2) * (2 * x)) x := by
    have hdiv := hnum.fun_div hden2 (pow_ne_zero 2 (biquadDen_pos c (sq_nonneg x)).ne')
    refine hdiv.congr_deriv ?_
    rw [biquadExponentSSDeriv]
    simp only [Pi.sub_apply]
    have hden_ne : biquadDen c (x ^ 2) ≠ 0 := (biquadDen_pos c (sq_nonneg x)).ne'
    field_simp [hden_ne]
    ring
  have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  change HasDerivAt (fun t : ℝ ↦ 2 * t * biquadExponentSDeriv c (t ^ 2))
    (biquadExponentSDerivX c x) x
  refine (h2x.fun_mul hus).congr_deriv ?_
  rw [biquadExponentSDerivX]
  ring

/-- Derivative of `biquadSqrtArg c` on $\mathbb{R}$. -/
theorem hasDerivAt_biquadSqrtArg [IsAdmissibleBiquad c] (x : ℝ) :
    HasDerivAt (biquadSqrtArg c)
      (Real.exp (-biquadExponent c x) * biquadExponentDeriv c x) x := by
  have he : HasDerivAt (fun t ↦ Real.exp (-biquadExponent c t))
      (Real.exp (-biquadExponent c x) * (-biquadExponentDeriv c x)) x :=
    (hasDerivAt_biquadExponent c x).neg.exp
  refine (he.const_sub 1).congr_deriv ?_
  ring

/-- Derivative of `biquadCdfApprox c` for $x \ne 0$. -/
theorem hasDerivAt_biquadCdfApprox [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (biquadCdfApprox c) (biquadCdfApproxDeriv c x) x := by
  have hw := biquadSqrtArg_pos c hx
  have hsw : Real.sqrt (biquadSqrtArg c x) = biquadErfApprox c x := rfl
  have hsqrt := ((hasDerivAt_biquadSqrtArg c x).sqrt hw.ne').const_mul (1 / 2)
  have hadd := hsqrt.const_add (1 / 2)
  refine hadd.congr_deriv ?_
  rw [biquadCdfApproxDeriv, hsw]
  ring

/-- Second derivative of `biquadCdfApprox c` on $(0, \infty)$ (indeed for all $x \ne 0$). -/
theorem hasDerivAt_biquadCdfApproxDeriv [IsAdmissibleBiquad c] {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (biquadCdfApproxDeriv c) (biquadCdfApproxSDeriv c x) x := by
  have hw : 0 < biquadSqrtArg c x := biquadSqrtArg_pos c hx
  have hsw : 0 < biquadErfApprox c x := biquadErfApprox_pos c hx
  have hw_deriv := hasDerivAt_biquadSqrtArg c x
  have hsw_deriv : HasDerivAt (biquadErfApprox c)
      (Real.exp (-biquadExponent c x) * biquadExponentDeriv c x / (2 * biquadErfApprox c x)) x := by
    refine (hw_deriv.sqrt hw.ne').congr_deriv ?_
    rw [show Real.sqrt (biquadSqrtArg c x) = biquadErfApprox c x from rfl]
  have he_deriv : HasDerivAt (fun t ↦ Real.exp (-biquadExponent c t))
      (-(Real.exp (-biquadExponent c x) * biquadExponentDeriv c x)) x := by
    simpa [mul_comm, mul_neg] using (hasDerivAt_biquadExponent c x).neg.exp
  have hux_deriv := hasDerivAt_biquadExponentDeriv c x
  have hnum_deriv := he_deriv.fun_mul hux_deriv
  have hden_deriv : HasDerivAt (fun t ↦ 4 * biquadErfApprox c t)
      (4 * (Real.exp (-biquadExponent c x) * biquadExponentDeriv c x /
        (2 * biquadErfApprox c x))) x := hsw_deriv.const_mul 4
  have hfun : biquadCdfApproxDeriv c = fun t ↦
      (Real.exp (-biquadExponent c t) * biquadExponentDeriv c t) / (4 * biquadErfApprox c t) :=
    rfl
  rw [hfun]
  refine (hnum_deriv.fun_div hden_deriv (by positivity)).congr_deriv ?_
  rw [biquadCdfApproxSDeriv]
  have hsq : biquadErfApprox c x ^ 2 = biquadSqrtArg c x := Real.sq_sqrt hw.le
  field_simp [hsw.ne', hw.ne']
  rw [show biquadErfApprox c x ^ 2 = biquadSqrtArg c x from hsq]
  ring

end Derivatives

/-! ### Concrete Parameterizations from the Paper -/

/-- Coefficients for Soranzo–Epure's 2012 formula:
`a₁ = 1.2735457`, `a₂ = 0.0743968`, `b₀ = 2`, `b₁ = 0.1480931`, `b₂ = 0.0002580`. -/
noncomputable def coeffsPhi127 : BiquadCoeffs :=
  ⟨1.2735457, 0.0743968, 2, 0.1480931, 0.0002580⟩

/-- Coefficients for the $\Phi$-version of Winitzki's `0.147` formula:
`a₁ = 4 / π`, `a₂ = 0.0735`, `b₀ = 2`, `b₁ = 0.147`, `b₂ = 0`. -/
noncomputable def coeffsPhi735 : BiquadCoeffs :=
  ⟨4 / Real.pi, 0.0735, 2, 0.147, 0⟩

/-- Coefficients for Winitzki's `0.147` approximation to `erf`:
`a₁ = 4 / π`, `a₂ = 0.147`, `b₀ = 1`, `b₁ = 0.147`, `b₂ = 0`. -/
noncomputable def coeffsErf147 : BiquadCoeffs :=
  ⟨4 / Real.pi, 0.147, 1, 0.147, 0⟩

/-- Coefficients for the paper's practical 4-decimal approximation:
`a₁ = 17`, `a₂ = 1`, `b₀ = 26.694`, `b₁ = 2`, `b₂ = 0`. -/
noncomputable def coeffsPhiSimple : BiquadCoeffs :=
  ⟨17, 1, 26.694, 2, 0⟩

/-- Coefficients for the corresponding `erf` approximation (`erfSimple`):
`a₁ = 17`, `a₂ = 2`, `b₀ = 13.347`, `b₁ = 2`, `b₂ = 0`. -/
noncomputable def coeffsErfSimple : BiquadCoeffs :=
  ⟨17, 2, 13.347, 2, 0⟩

/-- Admissibility instance for `coeffsPhi127`. -/
instance instIsAdmissibleBiquadPhi127 : IsAdmissibleBiquad coeffsPhi127 where
  a1_pos := by norm_num [coeffsPhi127]
  a2_pos := by norm_num [coeffsPhi127]
  b0_pos := by norm_num [coeffsPhi127]
  b1_nonneg := by norm_num [coeffsPhi127]
  b2_nonneg := by norm_num [coeffsPhi127]
  det_pos := by norm_num [coeffsPhi127]

/-- Admissibility instance for `coeffsPhi735`. -/
instance instIsAdmissibleBiquadPhi735 : IsAdmissibleBiquad coeffsPhi735 where
  a1_pos := by dsimp [coeffsPhi735]; positivity
  a2_pos := by norm_num [coeffsPhi735]
  b0_pos := by norm_num [coeffsPhi735]
  b1_nonneg := by norm_num [coeffsPhi735]
  b2_nonneg := by norm_num [coeffsPhi735]
  det_pos := by
    dsimp [coeffsPhi735]
    rw [mul_zero]
    norm_num

/-- Admissibility instance for `coeffsErf147`. -/
instance instIsAdmissibleBiquadErf147 : IsAdmissibleBiquad coeffsErf147 where
  a1_pos := by dsimp [coeffsErf147]; positivity
  a2_pos := by norm_num [coeffsErf147]
  b0_pos := by norm_num [coeffsErf147]
  b1_nonneg := by norm_num [coeffsErf147]
  b2_nonneg := by norm_num [coeffsErf147]
  det_pos := by
    dsimp [coeffsErf147]
    rw [mul_zero]
    norm_num

/-- Admissibility instance for `coeffsPhiSimple`. -/
instance instIsAdmissibleBiquadPhiSimple : IsAdmissibleBiquad coeffsPhiSimple where
  a1_pos := by norm_num [coeffsPhiSimple]
  a2_pos := by norm_num [coeffsPhiSimple]
  b0_pos := by norm_num [coeffsPhiSimple]
  b1_nonneg := by norm_num [coeffsPhiSimple]
  b2_nonneg := by norm_num [coeffsPhiSimple]
  det_pos := by norm_num [coeffsPhiSimple]

/-- Admissibility instance for `coeffsErfSimple`. -/
instance instIsAdmissibleBiquadErfSimple : IsAdmissibleBiquad coeffsErfSimple where
  a1_pos := by norm_num [coeffsErfSimple]
  a2_pos := by norm_num [coeffsErfSimple]
  b0_pos := by norm_num [coeffsErfSimple]
  b1_nonneg := by norm_num [coeffsErfSimple]
  b2_nonneg := by norm_num [coeffsErfSimple]
  det_pos := by norm_num [coeffsErfSimple]

/-- Soranzo–Epure's 2012 formula $\Phi_{1.2735457}(x)$. -/
noncomputable def phi127 (x : ℝ) : ℝ :=
  biquadCdfApprox coeffsPhi127 x

/-- Winitzki-derived CDF formula $\Phi_{735}(x)$. -/
noncomputable def phi735 (x : ℝ) : ℝ :=
  biquadCdfApprox coeffsPhi735 x

/-- Winitzki's `0.147` error-function approximation $\mathrm{erf}_{147}(x)$. -/
noncomputable def erf147 (x : ℝ) : ℝ :=
  biquadErfApprox coeffsErf147 x

/-- The paper's simplified 4-decimal normal CDF approximation $\Phi_{\mathrm{simple}}(x)$. -/
noncomputable def phiSimple (x : ℝ) : ℝ :=
  biquadCdfApprox coeffsPhiSimple x

/-- The corresponding simplified `erf` approximation
$\mathrm{erf}_{\mathrm{simple}}(x) = 2\Phi_{\mathrm{simple}}(x\sqrt{2}) - 1$. -/
noncomputable def erfSimple (x : ℝ) : ℝ :=
  biquadErfApprox coeffsErfSimple x

/-- Full-line symmetric extension of `phiSimple` via $\Phi(-x) = 1 - \Phi(x)$. -/
noncomputable def phiSimpleSym (x : ℝ) : ℝ :=
  biquadCdfSym coeffsPhiSimple x

/-- Defining tuple for `coeffsPhi127`. -/
theorem coeffsPhi127_def :
    coeffsPhi127 = ⟨1.2735457, 0.0743968, 2, 0.1480931, 0.0002580⟩ := rfl

/-- Defining tuple for `coeffsPhi735`. -/
theorem coeffsPhi735_def :
    coeffsPhi735 = ⟨4 / Real.pi, 0.0735, 2, 0.147, 0⟩ := rfl

/-- Defining tuple for `coeffsErf147`. -/
theorem coeffsErf147_def :
    coeffsErf147 = ⟨4 / Real.pi, 0.147, 1, 0.147, 0⟩ := rfl

/-- Defining tuple for `coeffsPhiSimple`. -/
theorem coeffsPhiSimple_def :
    coeffsPhiSimple = ⟨17, 1, 26.694, 2, 0⟩ := rfl

/-- Defining tuple for `coeffsErfSimple`. -/
theorem coeffsErfSimple_def :
    coeffsErfSimple = ⟨17, 2, 13.347, 2, 0⟩ := rfl

/-- Defining formula for `phi127`. -/
theorem phi127_def (x : ℝ) : phi127 x = biquadCdfApprox coeffsPhi127 x := rfl

/-- Defining formula for `phi735`. -/
theorem phi735_def (x : ℝ) : phi735 x = biquadCdfApprox coeffsPhi735 x := rfl

/-- Defining formula for `erf147`. -/
theorem erf147_def (x : ℝ) : erf147 x = biquadErfApprox coeffsErf147 x := rfl

/-- Defining formula for `phiSimple`. -/
theorem phiSimple_def (x : ℝ) : phiSimple x = biquadCdfApprox coeffsPhiSimple x := rfl

/-- Defining formula for `erfSimple`. -/
theorem erfSimple_def (x : ℝ) : erfSimple x = biquadErfApprox coeffsErfSimple x := rfl

/-- Defining formula for `phiSimpleSym`. -/
theorem phiSimpleSym_def (x : ℝ) : phiSimpleSym x = biquadCdfSym coeffsPhiSimple x := rfl

/-- Explicit formula for `phi127 x` matching `\label{eq:Wini1.2735457}`. -/
theorem phi127_eq (x : ℝ) :
    phi127 x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp ((-1.2735457 * x ^ 2 - 0.0743968 * x ^ 4) /
        (2 + 0.1480931 * x ^ 2 + 0.0002580 * x ^ 4))) := by
  simp only [phi127, biquadCdfApprox, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsPhi127]
  congr 3
  ring_nf

/-- Explicit formula for `phi735 x` matching `\label{eq:Wini735}`. -/
theorem phi735_eq (x : ℝ) :
    phi735 x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp (-(x ^ 2 * (4 / Real.pi + 0.0735 * x ^ 2)) /
        (2 * (1 + 0.0735 * x ^ 2)))) := by
  simp only [phi735, biquadCdfApprox, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsPhi735]
  congr 3
  ring_nf

/-- Explicit formula for `erf147 x` matching `\label{eq:Wini147}`. -/
theorem erf147_eq (x : ℝ) :
    erf147 x = Real.sqrt
      (1 - Real.exp (-x ^ 2 * ((4 / Real.pi + 0.147 * x ^ 2) / (1 + 0.147 * x ^ 2)))) := by
  simp only [erf147, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsErf147]
  congr 3
  ring_nf

/-- Relation $\Phi_{735}(x) = \frac{1}{2} + \frac{1}{2}\,\mathrm{erf}_{147}(x/\sqrt{2})$ linking
`\label{eq:Wini735}` and `\label{eq:Wini147}`. -/
theorem phi735_eq_erf147 (x : ℝ) :
    phi735 x = 1 / 2 + 1 / 2 * erf147 (x / Real.sqrt 2) := by
  simp only [phi735, erf147, biquadCdfApprox, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsPhi735, coeffsErf147, zero_mul, add_zero]
  have hsq : (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
  have hexp :
      (4 / Real.pi * x ^ 2 + 0.0735 * (x ^ 2) ^ 2) / (2 + 0.147 * x ^ 2) =
      (4 / Real.pi * (x / Real.sqrt 2) ^ 2 + 0.147 * ((x / Real.sqrt 2) ^ 2) ^ 2) /
        (1 + 0.147 * (x / Real.sqrt 2) ^ 2) := by
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : 2 + 0.147 * x ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + 0.147 * (x ^ 2 / 2) ≠ 0 := by positivity
    field_simp [hpi, hden, hden2]
    ring
  rw [hexp]

/-- Explicit formula for `phiSimple x` matching `\label{eq:ourPhiSimple}`. -/
theorem phiSimple_eq (x : ℝ) :
    phiSimple x = 1 / 2 + 1 / 2 * Real.sqrt
      (1 - Real.exp (-x ^ 2 * ((17 + x ^ 2) / (26.694 + 2 * x ^ 2)))) := by
  simp only [phiSimple, biquadCdfApprox, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsPhiSimple]
  congr 3
  ring_nf

/-- Explicit formula for `erfSimple x`. -/
theorem erfSimple_eq (x : ℝ) :
    erfSimple x = Real.sqrt
      (1 - Real.exp (-x ^ 2 * ((17 + 2 * x ^ 2) / (13.347 + 2 * x ^ 2)))) := by
  simp only [erfSimple, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsErfSimple]
  congr 3
  ring_nf

/-- Coupling identity $\mathrm{erf}_{\mathrm{simple}}(x) =
2\Phi_{\mathrm{simple}}(x\sqrt{2}) - 1$. -/
theorem erfSimple_eq_phiSimple (x : ℝ) :
    erfSimple x = 2 * phiSimple (x * Real.sqrt 2) - 1 := by
  simp only [erfSimple, phiSimple, biquadCdfApprox, biquadErfApprox, biquadSqrtArg, biquadExponent,
    biquadNum, biquadDen, coeffsErfSimple, coeffsPhiSimple]
  have hsq : (x * Real.sqrt 2) ^ 2 = 2 * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [show 2 * (1 / 2 + 1 / 2 * Real.sqrt (1 - Real.exp _)) - 1 =
      Real.sqrt (1 - Real.exp _) by ring]
  congr 3
  rw [hsq]
  have hden1 : 13.347 + 2 * x ^ 2 ≠ 0 := by positivity
  have hden2 : 26.694 + 2 * (2 * x ^ 2) ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-- Reverse coupling identity $\Phi_{\mathrm{simple}}(x) =
\frac{1}{2} + \frac{1}{2}\mathrm{erf}_{\mathrm{simple}}(x/\sqrt{2})$. -/
theorem phiSimple_eq_erfSimple (x : ℝ) :
    phiSimple x = 1 / 2 + 1 / 2 * erfSimple (x / Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [erfSimple_eq_phiSimple, div_mul_cancel₀ x hs2]
  ring

end Papers.arxiv_1211_6403

end

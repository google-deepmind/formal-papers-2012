module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072v4, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import PaperLib.Analysis.Fourier.QuantumHarmonic.Basic
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The Affine Group and Its Left Regular, Quasi-Regular, and Co-Adjoint Representations

This module formalizes Section 2 and the group/representation foundations of Section 3 of
Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic Analysis from the Point of View
of Covariant Transform* (`arXiv:1209.5072v4`).

## Main declarations

* `Papers.arxiv_1209_5072.cauchyIntegral`, `Papers.arxiv_1209_5072.poissonIntegral`,
  `Papers.arxiv_1209_5072.cauchyPrincipalValue_eq_hilbertTransformPV`,
  `Papers.arxiv_1209_5072.cauchyRiemannOp`, `Papers.arxiv_1209_5072.planarLaplaceOp`,
  `Papers.arxiv_1209_5072.centeredHLMaximal`: classical Cauchy and Poisson integral
  transforms, Cauchy principal-value Hilbert transform relation, Cauchy–Riemann and Laplace
  differential operators, and centered Hardy–Littlewood maximal operator.
* `Papers.arxiv_1209_5072.AffGroup`: the one-dimensional real affine ($ax + b$) group on the
  upper half-plane $\{(a, b) \mid a > 0, b \in \mathbb{R}\}$ with left Haar measure
  $a^{-2}\,da\,db$, right Haar measure $a^{-1}\,da\,db$, non-unimodularity, dilation and
  translation subgroups $A$ and $N$, and upper-triangular embedding into
  $\mathrm{SL}_2(\mathbb{R})$.
* `Papers.arxiv_1209_5072.affLeftRegularL2`, `Papers.arxiv_1209_5072.affQuasiRegLp`,
  `Papers.arxiv_1209_5072.affQuasiRegL2`, `Papers.arxiv_1209_5072.affCoadjointL2`,
  `Papers.arxiv_1209_5072.reflectionL2`: left regular, quasi-regular, and co-adjoint
  representations of `AffGroup` together with spatial reflection $J$.

## Source correspondence

* Section 2 (`epal-real-complex-tech.tex:636-780`): Eqs. (2.1)–(2.6).
* Section 3.1–3.2 (`epal-real-complex-tech.tex:782-990`): Eqs. (3.1)–(3.9) and Remark 3.5.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate

/-! ### Section 2: Classical Integral Transforms, Differential Operators, and Maximal Function -/

/-- **Eq. (2.1)** (`\label{eq:cauchy-int}`): The Cauchy integral transform
$[\mathcal{C} f](z) = \frac{1}{2\pi i} \int_{\mathbb{R}} \frac{f(t)}{t - z}\,dt$ mapping functions
on $\mathbb{R}$ to functions on $\mathbb{C}$. -/
def cauchyIntegral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z)

theorem cauchyIntegral_def (f : ℝ → ℂ) (z : ℂ) :
    cauchyIntegral f z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t : ℝ, f t / ((t : ℂ) - z) := by
  rfl

/-- **Eq. (2.2)** (`\label{eq:poisson-int}`): The Poisson integral transform
$[\mathcal{P} f](x, y) = \frac{1}{\pi} \int_{\mathbb{R}} \frac{y}{(t - x)^2 + y^2} f(t)\,dt$ on
the upper half-plane. -/
def poissonIntegral (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((y / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * f t

theorem poissonIntegral_def (f : ℝ → ℂ) (x y : ℝ) :
    poissonIntegral f x y =
      (Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ((y / ((t - x) ^ 2 + y ^ 2) : ℝ) : ℂ) * f t := by rfl

/-- **Eq. (2.3)** (`\label{eq:CR-Laplace}`): The planar Cauchy–Riemann operator
$\partial_{\bar{z}} = \partial_x + i \partial_y$ acting on complex-valued functions on
$\mathbb{R}^2$. -/
def cauchyRiemannOp (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun x : ℝ ↦ u (x, p.2)) p.1 + Complex.I * deriv (fun y : ℝ ↦ u (p.1, y)) p.2

theorem cauchyRiemannOp_def (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    cauchyRiemannOp u p =
      deriv (fun x : ℝ ↦ u (x, p.2)) p.1 + Complex.I * deriv (fun y : ℝ ↦ u (p.1, y)) p.2 := by
  rfl

/-- **Eq. (2.3)** (`\label{eq:CR-Laplace}`): The two-dimensional Laplace operator
$\Delta = \partial_x^2 + \partial_y^2$ acting on complex-valued functions on $\mathbb{R}^2$. -/
def planarLaplaceOp (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  iteratedDeriv 2 (fun x : ℝ ↦ u (x, p.2)) p.1 + iteratedDeriv 2 (fun y : ℝ ↦ u (p.1, y)) p.2

theorem planarLaplaceOp_def (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    planarLaplaceOp u p =
      iteratedDeriv 2 (fun x : ℝ ↦ u (x, p.2)) p.1 +
        iteratedDeriv 2 (fun y : ℝ ↦ u (p.1, y)) p.2 := by rfl

/-- **Eq. (2.6)** (`\label{eq:hardy-littlewood}`): The centered Hardy–Littlewood maximal operator
$f^M(t) = \sup_{a > 0} \frac{1}{2a} \int_{t - a}^{t + a} \|f(x)\|_e\,dx$, evaluated via the lower
Lebesgue integral in $\mathbb{R}_{\ge 0}^\infty$ so non-integrable singular intervals evaluate to
$\infty$ rather than defaulting to $0$. -/
def centeredHLMaximal {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (t : ℝ) : ℝ≥0∞ :=
  ⨆ a : {a : ℝ // 0 < a},
    ENNReal.ofReal (2 * a.1)⁻¹ * ∫⁻ x in Icc (t - a.1) (t + a.1), ‖f x‖ₑ ∂volume

theorem centeredHLMaximal_def {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (t : ℝ) :
    centeredHLMaximal f t =
      ⨆ a : {a : ℝ // 0 < a},
        ENNReal.ofReal (2 * a.1)⁻¹ * ∫⁻ x in Icc (t - a.1) (t + a.1), ‖f x‖ₑ ∂volume := by rfl

/-- For fixed $t \in \mathbb{R}$, the Cauchy kernel $(x, y) \mapsto (t - (x + i y))^{-1}$ lies
in the kernel of `cauchyRiemannOp` at every point $(x, y)$ off the real axis ($y \neq 0$). -/
theorem cauchyRiemannOp_cauchyKernel (t : ℝ) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    cauchyRiemannOp (fun q : ℝ × ℝ ↦ ((t : ℂ) - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))⁻¹) p =
      0 := by
  have hne : (t : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [hp] at him
  have hx : HasDerivAt
      (fun x : ℝ ↦ ((t : ℂ) - ((x : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹)
      (((t : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ^ 2)⁻¹ p.1 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (t : ℂ) - ((x : ℂ) + (p.2 : ℂ) * Complex.I))
        (-1 : ℂ) p.1 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p.1)).add_const
        ((p.2 : ℂ) * Complex.I)).const_sub (t : ℂ)
    have hinv := h1.inv hne
    convert hinv using 1
    simp
  have hy : HasDerivAt
      (fun y : ℝ ↦ ((t : ℂ) - ((p.1 : ℂ) + (y : ℂ) * Complex.I))⁻¹)
      (Complex.I * (((t : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ^ 2)⁻¹) p.2 := by
    have h2 : HasDerivAt (fun y : ℝ ↦ (t : ℂ) - ((p.1 : ℂ) + (y : ℂ) * Complex.I))
        (-Complex.I) p.2 := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := p.2)).mul_const Complex.I
      simpa using (hm.const_add (p.1 : ℂ)).const_sub (t : ℂ)
    have hinv := h2.inv hne
    convert hinv using 1
    simp [div_eq_mul_inv]
  rw [cauchyRiemannOp_def, hx.deriv, hy.deriv, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    add_neg_cancel]

private lemma iteratedDeriv_two_inv_sub_mul (a c : ℂ) {u₀ : ℝ} (hne : a - c * (u₀ : ℂ) ≠ 0) :
    iteratedDeriv 2 (fun u : ℝ ↦ (a - c * (u : ℂ))⁻¹) u₀ =
      2 * c ^ 2 * ((a - c * (u₀ : ℂ))⁻¹) ^ 3 := by
  have hopen : IsOpen {u : ℝ | a - c * (u : ℂ) ≠ 0} :=
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
  have h1 : ∀ u : ℝ, a - c * (u : ℂ) ≠ 0 →
      HasDerivAt (fun x : ℝ ↦ (a - c * (x : ℂ))⁻¹)
        (c * ((a - c * (u : ℂ))⁻¹) ^ 2) u := by
    intro u hu
    have hlin : HasDerivAt (fun x : ℝ ↦ a - c * (x : ℂ)) (-c) u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c).const_sub a
    have hinv := hlin.inv hu
    convert hinv using 1
    rw [neg_neg, div_eq_mul_inv, inv_pow]
  have hev : deriv (fun x : ℝ ↦ (a - c * (x : ℂ))⁻¹) =ᶠ[𝓝 u₀]
      fun x : ℝ ↦ c * ((a - c * (x : ℂ))⁻¹) ^ 2 := by
    filter_upwards [hopen.mem_nhds hne] with u hu
    exact (h1 u hu).deriv
  have h2 : HasDerivAt (fun x : ℝ ↦ c * ((a - c * (x : ℂ))⁻¹) ^ 2)
      (2 * c ^ 2 * ((a - c * (u₀ : ℂ))⁻¹) ^ 3) u₀ := by
    have hpow := ((h1 u₀ hne).pow 2).const_mul c
    convert hpow using 1
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, h2.deriv]

private lemma planarLaplaceOp_inv_linear (t : ℝ) (s : ℂ) (hs : s ^ 2 = -1) {p : ℝ × ℝ}
    (hp : (t : ℂ) - ((p.1 : ℂ) + s * (p.2 : ℂ)) ≠ 0) :
    planarLaplaceOp (fun q : ℝ × ℝ ↦ ((t : ℂ) - ((q.1 : ℂ) + s * (q.2 : ℂ)))⁻¹) p = 0 := by
  have hx_eq : (fun x : ℝ ↦ ((t : ℂ) - ((x : ℂ) + s * (p.2 : ℂ)))⁻¹) =
      fun x : ℝ ↦ (((t : ℂ) - s * (p.2 : ℂ)) - 1 * (x : ℂ))⁻¹ := by
    ext x; ring_nf
  have hy_eq : (fun y : ℝ ↦ ((t : ℂ) - ((p.1 : ℂ) + s * (y : ℂ)))⁻¹) =
      fun y : ℝ ↦ (((t : ℂ) - (p.1 : ℂ)) - s * (y : ℂ))⁻¹ := by
    ext y; ring_nf
  have hnx : ((t : ℂ) - s * (p.2 : ℂ)) - 1 * (p.1 : ℂ) ≠ 0 := by
    convert hp using 1; ring
  have hny : ((t : ℂ) - (p.1 : ℂ)) - s * (p.2 : ℂ) ≠ 0 := by
    convert hp using 1; ring
  rw [planarLaplaceOp_def, hx_eq, hy_eq, iteratedDeriv_two_inv_sub_mul _ _ hnx,
    iteratedDeriv_two_inv_sub_mul _ _ hny, hs]
  have hz : ((t : ℂ) - s * (p.2 : ℂ)) - 1 * (p.1 : ℂ) =
      ((t : ℂ) - (p.1 : ℂ)) - s * (p.2 : ℂ) := by ring
  rw [hz]
  ring

/-- **Eq. (2.3)** (`\label{eq:CR-Laplace}`): For fixed $t \in \mathbb{R}$, the Poisson kernel
$(x, y) \mapsto \frac{y}{(t - x)^2 + y^2}$ lies in the kernel of `planarLaplaceOp` at every point
$(x, y)$ off the real axis ($y \neq 0$). -/
theorem planarLaplaceOp_poissonKernel (t : ℝ) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    planarLaplaceOp (fun q : ℝ × ℝ ↦ ((q.2 / ((t - q.1) ^ 2 + q.2 ^ 2) : ℝ) : ℂ)) p = 0 := by
  let k₁ : ℝ × ℝ → ℂ := fun q ↦ ((t : ℂ) - ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹
  let k₂ : ℝ × ℝ → ℂ := fun q ↦ ((t : ℂ) - ((q.1 : ℂ) + (-Complex.I) * (q.2 : ℂ)))⁻¹
  have hne₁ : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (t : ℂ) - ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ≠ 0 := by
    intro q hq h0
    have him := congrArg Complex.im h0
    simp [hq] at him
  have hne₂ : ∀ q : ℝ × ℝ, q.2 ≠ 0 → (t : ℂ) - ((q.1 : ℂ) + (-Complex.I) * (q.2 : ℂ)) ≠ 0 := by
    intro q hq h0
    have him := congrArg Complex.im h0
    simp [hq] at him
  have hdecomp : ∀ q : ℝ × ℝ, q.2 ≠ 0 →
      ((q.2 / ((t - q.1) ^ 2 + q.2 ^ 2) : ℝ) : ℂ) =
        (2 * Complex.I)⁻¹ * (k₁ q - k₂ q) := by
    intro q hq
    have hpos : 0 < (t - q.1) ^ 2 + q.2 ^ 2 := by positivity
    have hden : (((t - q.1) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hprod : ((t : ℂ) - ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) *
        ((t : ℂ) - ((q.1 : ℂ) + (-Complex.I) * (q.2 : ℂ))) =
        (((t - q.1) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc
        ((t : ℂ) - (q.1 + Complex.I * q.2)) * (t - (q.1 + -Complex.I * q.2))
          = (t - q.1) ^ 2 - Complex.I ^ 2 * (q.2 : ℂ) ^ 2 := by ring
        _ = (t - q.1) ^ 2 + (q.2 : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    have hsub : k₁ q - k₂ q =
        (2 * Complex.I * (q.2 : ℂ)) / (((t - q.1) ^ 2 + q.2 ^ 2 : ℝ) : ℂ) := by
      dsimp only [k₁, k₂]
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (hne₁ q hq) (hne₂ q hq), hprod]
      congr 1
      ring
    rw [hsub, ← mul_div_assoc]
    have h2I : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hnum : (2 * Complex.I)⁻¹ * (2 * Complex.I * (q.2 : ℂ)) = (q.2 : ℂ) := by
      rw [← mul_assoc, inv_mul_cancel₀ h2I, one_mul]
    rw [hnum, Complex.ofReal_div]
  let fx₁ : ℝ → ℂ := fun x ↦ k₁ (x, p.2)
  let fx₂ : ℝ → ℂ := fun x ↦ k₂ (x, p.2)
  let fy₁ : ℝ → ℂ := fun y ↦ k₁ (p.1, y)
  let fy₂ : ℝ → ℂ := fun y ↦ k₂ (p.1, y)
  have hx_eq : (fun x : ℝ ↦ ((p.2 / ((t - x) ^ 2 + p.2 ^ 2) : ℝ) : ℂ)) =
      (2 * Complex.I)⁻¹ • (fx₁ - fx₂) := by
    ext x; simp [fx₁, fx₂, smul_eq_mul, hdecomp (x, p.2) hp]
  have hy_ev : (fun y : ℝ ↦ ((y / ((t - p.1) ^ 2 + y ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 p.2]
      (2 * Complex.I)⁻¹ • (fy₁ - fy₂) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with y hy
    simp [fy₁, fy₂, smul_eq_mul, hdecomp (p.1, y) hy]
  have hcx₁ : ContDiffAt ℝ 2 fx₁ p.1 :=
    (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.add
      contDiffAt_const)).inv (hne₁ p hp)
  have hcx₂ : ContDiffAt ℝ 2 fx₂ p.1 :=
    (contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.add
      contDiffAt_const)).inv (hne₂ p hp)
  have hcy₁ : ContDiffAt ℝ 2 fy₁ p.2 :=
    (contDiffAt_const.sub (contDiffAt_const.add
      (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt))).inv (hne₁ p hp)
  have hcy₂ : ContDiffAt ℝ 2 fy₂ p.2 :=
    (contDiffAt_const.sub (contDiffAt_const.add
      (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt))).inv (hne₂ p hp)
  have hlap₁ := planarLaplaceOp_inv_linear t Complex.I Complex.I_sq (hne₁ p hp)
  have hlap₂ := planarLaplaceOp_inv_linear t (-Complex.I) (by rw [neg_sq, Complex.I_sq])
    (hne₂ p hp)
  rw [planarLaplaceOp_def, hx_eq, hy_ev.iteratedDeriv_eq 2,
    iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field,
    iteratedDeriv_sub hcx₁ hcx₂, iteratedDeriv_sub hcy₁ hcy₂]
  simp only [smul_eq_mul]
  rw [planarLaplaceOp_def] at hlap₁ hlap₂
  change (2 * Complex.I)⁻¹ * (iteratedDeriv 2 fx₁ p.1 - iteratedDeriv 2 fx₂ p.1) +
      (2 * Complex.I)⁻¹ * (iteratedDeriv 2 fy₁ p.2 - iteratedDeriv 2 fy₂ p.2) = 0
  have hlin : (2 * Complex.I)⁻¹ * (iteratedDeriv 2 fx₁ p.1 - iteratedDeriv 2 fx₂ p.1) +
      (2 * Complex.I)⁻¹ * (iteratedDeriv 2 fy₁ p.2 - iteratedDeriv 2 fy₂ p.2) =
      (2 * Complex.I)⁻¹ *
        ((iteratedDeriv 2 fx₁ p.1 + iteratedDeriv 2 fy₁ p.2) -
          (iteratedDeriv 2 fx₂ p.1 + iteratedDeriv 2 fy₂ p.2)) := by ring
  rw [hlin]
  change (2 * Complex.I)⁻¹ *
      ((iteratedDeriv 2 (fun x ↦ k₁ (x, p.2)) p.1 + iteratedDeriv 2 (fun y ↦ k₁ (p.1, y)) p.2) -
        (iteratedDeriv 2 (fun x ↦ k₂ (x, p.2)) p.1 +
          iteratedDeriv 2 (fun y ↦ k₂ (p.1, y)) p.2)) = 0
  rw [hlap₁, hlap₂, sub_zero, mul_zero]

/-- **Eqs. (2.4)–(2.5)** (`\label{eq:sokhotsky-plemelj}`, `\label{eq:pv-cauchy}`): Relationship
between the Sokhotsky–Plemelj singular integral
$\frac{1}{2\pi i}\,\mathrm{p.v.} \int_{\mathbb{R}} \frac{f(t)}{t - x}\,dt$ and
`Complex.hilbertTransformPV` for $C^1_c(\mathbb{R})$ functions. -/
theorem cauchyPrincipalValue_eq_hilbertTransformPV {f : ℝ → ℂ} (hsupp : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (x : ℝ) :
    limUnder (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((t - x : ℝ) : ℂ)) =
      (Complex.I / 2) * Complex.hilbertTransformPV f x := by
  have hconst : -((2 * (Real.pi : ℂ) * Complex.I)⁻¹) =
      (Complex.I / 2) * (Real.pi : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hrew : (fun ε : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((t - x : ℝ) : ℂ)) =
      fun ε : ℝ ↦ (Complex.I / 2) *
        ((Real.pi : ℂ)⁻¹ * ∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((x - t : ℝ) : ℂ)) := by
    ext ε
    have hint : (∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((t - x : ℝ) : ℂ)) =
        -∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((x - t : ℝ) : ℂ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hsub : ((t - x : ℝ) : ℂ) = -((x - t : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, div_neg]
    rw [hint, mul_neg, ← neg_mul, hconst, mul_assoc]
  rw [hrew]
  have ht := (Complex.tendsto_hilbertTransformPV_trunc hsupp hf x).const_mul (Complex.I / 2)
  rw [ht.limUnder_eq, Complex.hilbertTransformPV_eq_folded_integral hsupp hf x]

/-! ### Section 3: The Affine ($ax + b$) Group, Haar Measures, and Subgroups -/

/-- **Eq. (3.1)** (`\label{eq:ax+b-group-law}`): The one-dimensional real affine ($ax + b$) group
`Aff`, realized on the upper half-plane $\{(a, b) \mid a > 0, b \in \mathbb{R}\}$ with
multiplication $(a, b)(a', b') = (aa', ab' + b)$. -/
@[ext]
structure AffGroup where
  /-- Positive dilation coordinate $a \in (0, \infty)$. -/
  scale : ℝ
  /-- Strict positivity $a > 0$ of the dilation coordinate. -/
  scale_pos : 0 < scale
  /-- Real translation coordinate $b \in \mathbb{R}$. -/
  shift : ℝ

namespace AffGroup

theorem scale_ne_zero (g : AffGroup) : g.scale ≠ 0 := g.scale_pos.ne'

instance instOne : One AffGroup where
  one := ⟨1, one_pos, 0⟩

instance instMul : Mul AffGroup where
  mul g h := ⟨g.scale * h.scale, mul_pos g.scale_pos h.scale_pos, g.scale * h.shift + g.shift⟩

instance instInv : Inv AffGroup where
  inv g := ⟨g.scale⁻¹, inv_pos.mpr g.scale_pos, -(g.shift / g.scale)⟩

@[simp, grind =] theorem one_scale : (1 : AffGroup).scale = 1 := by rfl
@[simp, grind =] theorem one_shift : (1 : AffGroup).shift = 0 := by rfl
@[simp, grind =] theorem mul_scale (g h : AffGroup) : (g * h).scale = g.scale * h.scale := by rfl
@[simp, grind =] theorem mul_shift (g h : AffGroup) :
    (g * h).shift = g.scale * h.shift + g.shift := by rfl
@[simp, grind =] theorem inv_scale (g : AffGroup) : g⁻¹.scale = g.scale⁻¹ := by rfl
@[simp, grind =] theorem inv_shift (g : AffGroup) : g⁻¹.shift = -(g.shift / g.scale) := by rfl

instance instGroup : Group AffGroup where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext
    · exact inv_mul_cancel₀ g.scale_ne_zero
    · simp only [mul_shift, inv_scale, inv_shift, one_shift]
      field_simp [g.scale_ne_zero]
      ring

/-- Logarithmic coordinate bijection $\mathbb{R} \times \mathbb{R} \simeq \mathrm{Aff}$ sending
$(u, b) \mapsto (e^u, b)$. -/
def logEquiv : ℝ × ℝ ≃ AffGroup where
  toFun p := ⟨Real.exp p.1, Real.exp_pos p.1, p.2⟩
  invFun g := (Real.log g.scale, g.shift)
  left_inv p := by ext <;> simp
  right_inv g := by ext <;> simp [Real.exp_log g.scale_pos]

@[simp, grind =] theorem logEquiv_scale (p : ℝ × ℝ) : (logEquiv p).scale = Real.exp p.1 := by rfl
@[simp, grind =] theorem logEquiv_shift (p : ℝ × ℝ) : (logEquiv p).shift = p.2 := by rfl
@[simp, grind =] theorem logEquiv_symm_fst (g : AffGroup) :
    (logEquiv.symm g).1 = Real.log g.scale := by rfl
@[simp, grind =] theorem logEquiv_symm_snd (g : AffGroup) :
    (logEquiv.symm g).2 = g.shift := by rfl

instance instTopologicalSpace : TopologicalSpace AffGroup :=
  TopologicalSpace.induced logEquiv.symm inferInstance

/-- Homeomorphism $\mathbb{R} \times \mathbb{R} \simeq_t \mathrm{Aff}$ via
$(u, b) \mapsto (e^u, b)$. -/
def logHomeomorph : ℝ × ℝ ≃ₜ AffGroup :=
  Equiv.toHomeomorphOfIsInducing logEquiv
    { eq_induced := by
        change (inferInstance : TopologicalSpace (ℝ × ℝ)) =
          TopologicalSpace.induced logEquiv
            (TopologicalSpace.induced logEquiv.symm inferInstance)
        rw [induced_compose]
        have hid : logEquiv.symm ∘ logEquiv = id := funext logEquiv.left_inv
        rw [hid, induced_id] }

@[simp] theorem logHomeomorph_scale (p : ℝ × ℝ) : (logHomeomorph p).scale = Real.exp p.1 := by rfl
@[simp] theorem logHomeomorph_shift (p : ℝ × ℝ) : (logHomeomorph p).shift = p.2 := by rfl
@[simp] theorem logHomeomorph_symm_fst (g : AffGroup) :
    (logHomeomorph.symm g).1 = Real.log g.scale := by rfl
@[simp] theorem logHomeomorph_symm_snd (g : AffGroup) :
    (logHomeomorph.symm g).2 = g.shift := by rfl

theorem continuous_scale : Continuous AffGroup.scale := by
  have heq : AffGroup.scale = fun g : AffGroup ↦ Real.exp (logHomeomorph.symm g).1 := by
    ext g; simp [Real.exp_log g.scale_pos]
  rw [heq]
  exact Real.continuous_exp.comp (continuous_fst.comp logHomeomorph.symm.continuous)

theorem continuous_shift : Continuous AffGroup.shift :=
  continuous_snd.comp logHomeomorph.symm.continuous

theorem continuous_mk {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hpos : ∀ x, 0 < a x) :
    Continuous (fun x : X ↦ (⟨a x, hpos x, b x⟩ : AffGroup)) := by
  have heq : (fun x : X ↦ (⟨a x, hpos x, b x⟩ : AffGroup)) =
      fun x : X ↦ logHomeomorph (Real.log (a x), b x) := by
    ext x <;> simp [Real.exp_log (hpos x)]
  rw [heq]
  exact logHomeomorph.continuous.comp ((ha.log fun x ↦ (hpos x).ne').prodMk hb)

instance instIsTopologicalGroup : IsTopologicalGroup AffGroup where
  continuous_mul := continuous_mk
    ((continuous_scale.comp continuous_fst).mul (continuous_scale.comp continuous_snd))
    (((continuous_scale.comp continuous_fst).mul (continuous_shift.comp continuous_snd)).add
      (continuous_shift.comp continuous_fst))
    fun p ↦ mul_pos p.1.scale_pos p.2.scale_pos
  continuous_inv := continuous_mk
    (continuous_scale.inv₀ fun g ↦ g.scale_ne_zero)
    ((continuous_shift.div continuous_scale fun g ↦ g.scale_ne_zero).neg)
    fun g ↦ inv_pos.mpr g.scale_pos

instance instT2Space : T2Space AffGroup :=
  T2Space.of_injective_continuous logHomeomorph.symm.injective logHomeomorph.symm.continuous

instance instSecondCountableTopology : SecondCountableTopology AffGroup :=
  logHomeomorph.symm.isInducing.secondCountableTopology

instance instLocallyCompactSpace : LocallyCompactSpace AffGroup :=
  logHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

instance instMeasurableSpace : MeasurableSpace AffGroup := borel AffGroup
instance instBorelSpace : BorelSpace AffGroup := ⟨rfl⟩

/-- **Eq. (3.3)** (`\label{eq:subgroups-A-N}`): The dilation subgroup
$A = \{(a, 0) \in \mathrm{Aff} \mid a > 0\}$. -/
def dilationSubgroup : Subgroup AffGroup where
  carrier := {g : AffGroup | g.shift = 0}
  mul_mem' {g h} hg hh := by
    change g.shift = 0 at hg
    change h.shift = 0 at hh
    change (g * h).shift = 0
    simp [hg, hh]
  one_mem' := by simp
  inv_mem' {g} hg := by
    change g.shift = 0 at hg
    change g⁻¹.shift = 0
    simp [hg]

@[simp, grind =]
theorem mem_dilationSubgroup_iff {g : AffGroup} : g ∈ dilationSubgroup ↔ g.shift = 0 := by rfl

/-- **Eq. (3.3)** (`\label{eq:subgroups-A-N}`): The normal translation subgroup
$N = \{(1, b) \in \mathrm{Aff} \mid b \in \mathbb{R}\}$. -/
def translationSubgroup : Subgroup AffGroup where
  carrier := {g : AffGroup | g.scale = 1}
  mul_mem' {g h} hg hh := by
    change g.scale = 1 at hg
    change h.scale = 1 at hh
    change (g * h).scale = 1
    simp [hg, hh]
  one_mem' := by simp
  inv_mem' {g} hg := by
    change g.scale = 1 at hg
    change g⁻¹.scale = 1
    simp [hg]

@[simp, grind =]
theorem mem_translationSubgroup_iff {g : AffGroup} :
    g ∈ translationSubgroup ↔ g.scale = 1 := by rfl

instance instNormalTranslationSubgroup : translationSubgroup.Normal where
  conj_mem n hn g := by
    rw [mem_translationSubgroup_iff] at hn ⊢
    simp [hn, mul_inv_cancel₀ g.scale_ne_zero]

/-- Every element $(a, b) \in \mathrm{Aff}$ factors as $(1, b) \cdot (a, 0) \in N \cdot A$. -/
theorem mul_translation_dilation (g : AffGroup) :
    (⟨1, one_pos, g.shift⟩ : AffGroup) * ⟨g.scale, g.scale_pos, 0⟩ = g := by
  ext <;> simp

/-- The outer reflection automorphism $(a, b) \mapsto (a, -b)$ of `AffGroup`. -/
def reflectAut : AffGroup ≃ₜ* AffGroup where
  toFun g := ⟨g.scale, g.scale_pos, -g.shift⟩
  invFun g := ⟨g.scale, g.scale_pos, -g.shift⟩
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' g h := by
    ext
    · simp
    · simp; ring
  continuous_toFun := continuous_mk continuous_scale continuous_shift.neg fun g ↦ g.scale_pos
  continuous_invFun := continuous_mk continuous_scale continuous_shift.neg fun g ↦ g.scale_pos

@[simp, grind =] theorem reflectAut_scale (g : AffGroup) : (reflectAut g).scale = g.scale := by rfl
@[simp, grind =] theorem reflectAut_shift (g : AffGroup) :
    (reflectAut g).shift = -g.shift := by rfl

/-- Upper-triangular $2 \times 2$ real matrix associated to $(a, b) \in \mathrm{Aff}$. -/
def toSL2Matrix (g : AffGroup) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.sqrt g.scale
    | 0, 1 => g.shift / Real.sqrt g.scale
    | 1, 0 => 0
    | 1, 1 => (Real.sqrt g.scale)⁻¹

@[simp] theorem toSL2Matrix_00 (g : AffGroup) : toSL2Matrix g 0 0 = Real.sqrt g.scale := by rfl
@[simp] theorem toSL2Matrix_01 (g : AffGroup) :
    toSL2Matrix g 0 1 = g.shift / Real.sqrt g.scale := by rfl
@[simp] theorem toSL2Matrix_10 (g : AffGroup) : toSL2Matrix g 1 0 = 0 := by rfl
@[simp] theorem toSL2Matrix_11 (g : AffGroup) : toSL2Matrix g 1 1 = (Real.sqrt g.scale)⁻¹ := by rfl

/-- **Remark 3.5** (`\label{re:hardy-SL2}`): Injective homomorphism embedding `AffGroup` as
upper-triangular matrices in $\mathrm{SL}_2(\mathbb{R})$. -/
def toSL2 : AffGroup →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun g := ⟨toSL2Matrix g, by
    rw [Matrix.det_fin_two, toSL2Matrix_00, toSL2Matrix_01, toSL2Matrix_10, toSL2Matrix_11]
    simp only [mul_zero, sub_zero]
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr g.scale_pos)⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toSL2Matrix]
  map_mul' g h := by
    have hgs : 0 ≤ g.scale := g.scale_pos.le
    have hgne : Real.sqrt g.scale ≠ 0 := Real.sqrt_ne_zero'.mpr g.scale_pos
    have hhne : Real.sqrt h.scale ≠ 0 := Real.sqrt_ne_zero'.mpr h.scale_pos
    ext i j
    change toSL2Matrix (g * h) i j = (toSL2Matrix g * toSL2Matrix h) i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, toSL2Matrix, Real.sqrt_mul hgs]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, toSL2Matrix, Matrix.of_apply,
        mul_scale, mul_shift, Real.sqrt_mul hgs]
      field_simp [hgne, hhne]
      rw [Real.sq_sqrt hgs]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, toSL2Matrix]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, toSL2Matrix, Real.sqrt_mul hgs, mul_comm]

@[simp]
theorem coe_toSL2 (g : AffGroup) : (toSL2 g : Matrix (Fin 2) (Fin 2) ℝ) = toSL2Matrix g := by rfl

theorem toSL2_injective : Function.Injective toSL2 := by
  intro g h heq
  have hmat : (toSL2 g : Matrix (Fin 2) (Fin 2) ℝ) = (toSL2 h : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg Subtype.val heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmat
  simp only [coe_toSL2, toSL2Matrix_00, toSL2Matrix_01] at h00 h01
  have hsc : g.scale = h.scale := by
    rw [← Real.sq_sqrt g.scale_pos.le, ← Real.sq_sqrt h.scale_pos.le, h00]
  have hsh : g.shift = h.shift := by
    rw [h00] at h01
    exact (div_left_inj₀ (Real.sqrt_ne_zero'.mpr h.scale_pos)).mp h01
  exact AffGroup.ext hsc hsh

/-- **Eq. (3.5)** (`\label{eq:sl2r-action-rl}`): Fractional-linear $L^p$ action of
$\mathrm{SL}_2(\mathbb{R})$ on functions $\mathbb{R} \to \mathbb{C}$, matching Kisil's convention
$M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto
|a - c x|^{-2/p} f\bigl(\frac{d x - b}{a - c x}\bigr)$. -/
def sl2ActionFun (p : ℝ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((|((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) - ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * x| ^
      (-(2 / p)) : ℝ) : ℂ) *
    f ((((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * x - ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) /
      (((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) - ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * x))

/-- **Remark 3.5** (`\label{re:hardy-SL2}`): Restricting `sl2ActionFun` along `toSL2` recovers the
quasi-regular $ax + b$ formula $a^{-1/p} f((x - b)/a)$. -/
theorem sl2ActionFun_toSL2 (p : ℝ) (g : AffGroup) (f : ℝ → ℂ) (x : ℝ) :
    sl2ActionFun p (toSL2 g) f x =
      ((g.scale ^ (-(1 / p)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale) := by
  have hspos : 0 < Real.sqrt g.scale := Real.sqrt_pos.mpr g.scale_pos
  have hsne : Real.sqrt g.scale ≠ 0 := hspos.ne'
  simp only [sl2ActionFun, coe_toSL2, toSL2Matrix_00, toSL2Matrix_01, toSL2Matrix_10,
    toSL2Matrix_11, zero_mul, sub_zero, abs_of_pos hspos]
  congr 1
  · congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul g.scale_pos.le]
    ring_nf
  · congr 1
    have hsq : Real.sqrt g.scale * Real.sqrt g.scale = g.scale := Real.mul_self_sqrt g.scale_pos.le
    calc
      ((Real.sqrt g.scale)⁻¹ * x - g.shift / Real.sqrt g.scale) / Real.sqrt g.scale
        = (x - g.shift) / (Real.sqrt g.scale * Real.sqrt g.scale) := by
            field_simp [hsne]
      _ = (x - g.shift) / g.scale := by rw [hsq]

/-! ### Left and Right Haar Measures and Non-Unimodularity of `AffGroup` -/

/-- Right Haar measure $d_R g = a^{-1}\,da\,db$ on `AffGroup`, pushed forward from Lebesgue
measure on $\mathbb{R} \times \mathbb{R}$ via $(u, b) \mapsto (e^u, b)$. -/
def rightHaar : Measure AffGroup :=
  Measure.map logHomeomorph (volume : Measure (ℝ × ℝ))

theorem rightHaar_def :
    rightHaar = Measure.map logHomeomorph (volume : Measure (ℝ × ℝ)) := by rfl

instance instIsMulRightInvariantRightHaar : rightHaar.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [rightHaar_def, Measure.map_map (continuous_mul_const g).measurable
      logHomeomorph.continuous.measurable]
    have hcomp : ((· * g) ∘ logHomeomorph : ℝ × ℝ → AffGroup) =
        logHomeomorph ∘ fun p : ℝ × ℝ ↦ (p.1 + Real.log g.scale, Real.exp p.1 * g.shift + p.2) := by
      funext p
      ext
      · simp [Function.comp_apply, Real.exp_add, Real.exp_log g.scale_pos]
      · simp [Function.comp_apply]
    rw [hcomp, ← Measure.map_map logHomeomorph.continuous.measurable (by fun_prop)]
    congr 1
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf (by fun_prop)]
    change ∫⁻ p : ℝ × ℝ, f (p.1 + Real.log g.scale, Real.exp p.1 * g.shift + p.2)
        ∂(volume.prod volume) = ∫⁻ p : ℝ × ℝ, f p ∂(volume.prod volume)
    rw [MeasureTheory.lintegral_prod
        (fun p : ℝ × ℝ ↦ f (p.1 + Real.log g.scale, Real.exp p.1 * g.shift + p.2))
        (hf.comp (by fun_prop)).aemeasurable,
      MeasureTheory.lintegral_prod f hf.aemeasurable]
    refine (lintegral_congr fun u ↦ ?_).trans
      (lintegral_add_right_eq_self (fun u : ℝ ↦ ∫⁻ b : ℝ, f (u, b) ∂volume) (Real.log g.scale))
    simpa [add_comm] using
      lintegral_add_left_eq_self (fun b : ℝ ↦ f (u + Real.log g.scale, b)) (Real.exp u * g.shift)

instance instIsOpenPosMeasureRightHaar : rightHaar.IsOpenPosMeasure :=
  ⟨fun U hU ⟨g, hg⟩ ↦ by
    rw [rightHaar_def, Measure.map_apply logHomeomorph.continuous.measurable hU.measurableSet]
    exact ((hU.preimage logHomeomorph.continuous).measure_pos volume
      ⟨logHomeomorph.symm g, by simp [hg]⟩).ne'⟩

instance instIsFiniteMeasureOnCompactsRightHaar : IsFiniteMeasureOnCompacts rightHaar where
  lt_top_of_isCompact K hK := by
    rw [rightHaar_def, Measure.map_apply logHomeomorph.continuous.measurable hK.measurableSet]
    have himg : logHomeomorph ⁻¹' K = logHomeomorph.symm '' K := by
      ext p
      constructor
      · intro hp; exact ⟨logHomeomorph p, hp, logHomeomorph.symm_apply_apply p⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [himg]
    exact (hK.image logHomeomorph.symm.continuous).measure_lt_top

/-- Left Haar measure $dg = a^{-2}\,da\,db = e^{-u}\,du\,db$ on `AffGroup`, defined as the
group-inversion pushforward of `rightHaar`. -/
def leftHaar : Measure AffGroup :=
  Measure.map Inv.inv rightHaar

theorem leftHaar_def : leftHaar = Measure.map Inv.inv rightHaar := by rfl

instance instIsMulLeftInvariantLeftHaar : leftHaar.IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    rw [leftHaar_def, Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable]
    have hcomp : ((g * ·) ∘ Inv.inv : AffGroup → AffGroup) = Inv.inv ∘ (· * g⁻¹) := by
      funext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      map_mul_right_eq_self rightHaar g⁻¹]

instance instIsOpenPosMeasureLeftHaar : leftHaar.IsOpenPosMeasure :=
  ⟨fun U hU ⟨g, hg⟩ ↦ by
    rw [leftHaar_def, Measure.map_apply continuous_inv.measurable hU.measurableSet]
    exact ((hU.preimage continuous_inv).measure_pos rightHaar ⟨g⁻¹, by simp [hg]⟩).ne'⟩

instance instIsFiniteMeasureOnCompactsLeftHaar : IsFiniteMeasureOnCompacts leftHaar where
  lt_top_of_isCompact K hK := by
    rw [leftHaar_def, Measure.map_apply continuous_inv.measurable hK.measurableSet]
    have himg : Inv.inv ⁻¹' K = Inv.inv '' K := by
      ext x
      constructor
      · intro hx; exact ⟨x⁻¹, hx, inv_inv x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [himg]
    exact (hK.image continuous_inv).measure_lt_top

instance instIsHaarMeasureLeftHaar : leftHaar.IsHaarMeasure := {}

/-- Change of variables for Lebesgue `lintegral` on $\mathbb{R}$ under left multiplication by
$a \neq 0$. -/
theorem lintegral_real_mul_left {a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f (a * x) ∂volume = ENNReal.ofReal |a⁻¹| * ∫⁻ x : ℝ, f x ∂volume := by
  have hmap : Measure.map (fun x : ℝ ↦ a * x) (volume : Measure ℝ) =
      ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) hs, Real.volume_preimage_mul_left ha, smul_apply,
      smul_eq_mul]
  rw [← lintegral_map hf (by fun_prop), hmap, lintegral_smul_measure, smul_eq_mul]

/-- Explicit lintegral representation of `leftHaar` in logarithmic coordinates $(u, b) \mapsto
(e^u, b)$: $\int_{\mathrm{Aff}}^- f(g)\,dg = \int_{\mathbb{R}}^- \int_{\mathbb{R}}^- e^{-u}
f(e^u, b)\,db\,du$. -/
theorem lintegral_leftHaar_eq_log (f : AffGroup → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂leftHaar =
      ∫⁻ u : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) * f (logHomeomorph (u, b)) ∂volume
        ∂volume := by
  rw [leftHaar_def, rightHaar_def,
    Measure.map_map continuous_inv.measurable logHomeomorph.continuous.measurable,
    lintegral_map hf (continuous_inv.comp logHomeomorph.continuous).measurable]
  change ∫⁻ p : ℝ × ℝ, f (logHomeomorph p)⁻¹ ∂(volume.prod volume) = _
  rw [MeasureTheory.lintegral_prod (fun p : ℝ × ℝ ↦ f (logHomeomorph p)⁻¹)
    (hf.comp (continuous_inv.comp logHomeomorph.continuous).measurable).aemeasurable]
  have hm_inner : Measurable fun u : ℝ ↦ ∫⁻ b : ℝ, f (logHomeomorph (u, b))⁻¹ ∂volume :=
    Measurable.lintegral_prod_right'
      (hf.comp (continuous_inv.comp logHomeomorph.continuous).measurable)
  have hneg := lintegral_real_mul_left (a := -1) (by norm_num) hm_inner
  simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at hneg
  rw [← hneg]
  refine lintegral_congr fun u ↦ ?_
  have hinv_apply : ∀ b : ℝ, (logHomeomorph (-u, b))⁻¹ =
      logHomeomorph (u, -Real.exp u * b) := fun b ↦ by
    ext
    · simp [Real.exp_neg, inv_inv]
    · simp only [inv_shift, logHomeomorph_shift, logHomeomorph_scale, Real.exp_neg, div_inv_eq_mul]
      ring
  simp_rw [hinv_apply]
  have hm_uy : Measurable fun y : ℝ ↦ f (logHomeomorph (u, y)) :=
    hf.comp (logHomeomorph.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hmul := lintegral_real_mul_left (a := -Real.exp u)
    (neg_ne_zero.mpr (Real.exp_ne_zero u)) hm_uy
  simp only [inv_neg, abs_neg, ← Real.exp_neg, abs_of_pos (Real.exp_pos (-u))] at hmul
  rw [hmul, lintegral_const_mul _ hm_uy]

/-- Bochner integral representation of `leftHaar` in logarithmic coordinates $(u, b) \mapsto
(e^u, b)$, corresponding to $dg = e^{-u}\,du\,db = a^{-2}\,da\,db$. -/
theorem integral_leftHaar_eq_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : AffGroup → E) (hf : Integrable f leftHaar) :
    ∫ g, f g ∂leftHaar =
      ∫ u : ℝ, ∫ b : ℝ, Real.exp (-u) • f (logHomeomorph (u, b)) ∂volume ∂volume := by
  have hmeas_d : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1)) := by fun_prop
  have hmap : leftHaar = Measure.map logHomeomorph
      ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1))) := by
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [lintegral_leftHaar_eq_log g hg, lintegral_map hg logHomeomorph.continuous.measurable]
    change _ = ∫⁻ a : ℝ × ℝ, (g ∘ logHomeomorph) a
      ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1)))
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_d
        (hg.comp logHomeomorph.continuous.measurable)]
    exact (MeasureTheory.lintegral_prod
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1)) * g (logHomeomorph p))
      (hmeas_d.mul (hg.comp logHomeomorph.continuous.measurable)).aemeasurable).symm
  have hlt : ∀ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-p.1)) < ∞ := fun _ ↦ ENNReal.ofReal_lt_top
  rw [hmap] at hf ⊢
  have hf_wd : Integrable (f ∘ logHomeomorph)
      ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1))) :=
    (integrable_map_equiv logHomeomorph.toMeasurableEquiv f).mp hf
  rw [integral_map logHomeomorph.continuous.aemeasurable hf.aestronglyMeasurable]
  change ∫ p : ℝ × ℝ, (f ∘ logHomeomorph) p
      ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦ ENNReal.ofReal (Real.exp (-p.1))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d (Eventually.of_forall hlt)
      (f ∘ logHomeomorph)]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1) • f (logHomeomorph p))
      (volume.prod volume) := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hmeas_d.aemeasurable
      (Eventually.of_forall hlt)).mp hf_wd
    rw [Measure.volume_eq_prod] at h
    simpa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have hcongr : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (Real.exp (-p.1))).toReal •
      (f ∘ logHomeomorph) p) = fun p : ℝ × ℝ ↦ Real.exp (-p.1) • f (logHomeomorph p) := by
    funext p; simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [hcongr]
  exact MeasureTheory.integral_prod _ hint_prod

/-- `AffGroup` is **not unimodular**: `leftHaar` ($a^{-2}\,da\,db$) is not a scalar multiple of
`rightHaar` ($a^{-1}\,da\,db$). -/
theorem leftHaar_ne_smul_rightHaar (c : ℝ≥0∞) : leftHaar ≠ c • rightHaar := by
  intro heq
  let S₁ : Set AffGroup := logHomeomorph '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  let S₂ : Set AffGroup := logHomeomorph '' (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)
  have hm₁ : MeasurableSet S₁ :=
    (logHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  have hm₂ : MeasurableSet S₂ :=
    (logHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  have hr₁ : rightHaar S₁ = 1 := by
    rw [rightHaar_def, Measure.map_apply logHomeomorph.continuous.measurable hm₁,
      logHomeomorph.injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo]
    simp
  have hr₂ : rightHaar S₂ = 1 := by
    rw [rightHaar_def, Measure.map_apply logHomeomorph.continuous.measurable hm₂,
      logHomeomorph.injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hl₁ : ENNReal.ofReal (Real.exp (-1)) ≤ leftHaar S₁ := by
    rw [← lintegral_indicator_one hm₁, lintegral_leftHaar_eq_log _ (measurable_one.indicator hm₁)]
    have hge : ∀ u ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) ≤
        ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
          (S₁.indicator 1) (logHomeomorph (u, b)) ∂volume := by
      intro u hu
      calc
        ENNReal.ofReal (Real.exp (-1))
          = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) ∂volume := by
              simp [Real.volume_Ioo]
        _ ≤ ∫⁻ b in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-u)) *
              (S₁.indicator 1) (logHomeomorph (u, b)) ∂volume := by
              refine setLIntegral_mono' measurableSet_Ioo fun b hb ↦ ?_
              have hmem : logHomeomorph (u, b) ∈ S₁ := ⟨(u, b), ⟨hu, hb⟩, rfl⟩
              rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hu.2]))
        _ ≤ ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
              (S₁.indicator 1) (logHomeomorph (u, b)) ∂volume :=
              setLIntegral_le_lintegral _ _
    calc
      ENNReal.ofReal (Real.exp (-1))
        = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-1)) ∂volume := by
            simp [Real.volume_Ioo]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
            (S₁.indicator 1) (logHomeomorph (u, b)) ∂volume ∂volume :=
            setLIntegral_mono' measurableSet_Ioo hge
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hl₂_lt : leftHaar S₂ < ENNReal.ofReal (Real.exp (-1)) := by
    rw [← lintegral_indicator_one hm₂, lintegral_leftHaar_eq_log _ (measurable_one.indicator hm₂)]
    have hsupp : (fun u : ℝ ↦ ∫⁻ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
        (S₂.indicator 1) (logHomeomorph (u, b)) ∂volume) =
        (Ioo (1 : ℝ) 2).indicator fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u)) := by
      funext u
      by_cases hu : u ∈ Ioo (1 : ℝ) 2
      · rw [indicator_of_mem hu]
        have hb_eq : (fun b : ℝ ↦ ENNReal.ofReal (Real.exp (-u)) *
            (S₂.indicator 1) (logHomeomorph (u, b))) =
            (Ioo (0 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (Real.exp (-u)) := by
          funext b
          by_cases hb : b ∈ Ioo (0 : ℝ) 1
          · have hmem : logHomeomorph (u, b) ∈ S₂ := ⟨(u, b), ⟨hu, hb⟩, rfl⟩
            rw [indicator_of_mem hmem, indicator_of_mem hb, Pi.one_apply, mul_one]
          · have hnot : logHomeomorph (u, b) ∉ S₂ := by
              rintro ⟨⟨u', b'⟩, ⟨_, hb'⟩, heq'⟩
              cases logHomeomorph.injective heq'
              exact hb hb'
            rw [indicator_of_notMem hnot, indicator_of_notMem hb, mul_zero]
        rw [hb_eq, lintegral_indicator measurableSet_Ioo]
        simp [Real.volume_Ioo]
      · rw [indicator_of_notMem hu]
        have hb_zero : ∀ b : ℝ, ENNReal.ofReal (Real.exp (-u)) *
            (S₂.indicator 1) (logHomeomorph (u, b)) = 0 := by
          intro b
          have hnot : logHomeomorph (u, b) ∉ S₂ := by
            rintro ⟨⟨u', b'⟩, ⟨hu', _⟩, heq'⟩
            cases logHomeomorph.injective heq'
            exact hu hu'
          rw [indicator_of_notMem hnot, mul_zero]
        simp [hb_zero]
    rw [hsupp, lintegral_indicator measurableSet_Ioo]
    have hunion : Ioo (1 : ℝ) 2 = Ioo (1 : ℝ) (3 / 2) ∪ Ico (3 / 2 : ℝ) 2 := by
      ext x; simp only [mem_union, mem_Ioo, mem_Ico]; constructor
      · intro hx
        by_cases h : x < 3 / 2
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨by linarith, hx.2⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, by linarith [hx.2]⟩
        · exact ⟨by linarith [hx.1], hx.2⟩
    have hdisj : Disjoint (Ioo (1 : ℝ) (3 / 2)) (Ico (3 / 2 : ℝ) 2) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
    rw [hunion, lintegral_union measurableSet_Ico hdisj]
    have hb₁ : ∫⁻ u in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal (Real.exp (-u)) ∂volume ≤
        ENNReal.ofReal (Real.exp (-1) / 2) := by
      calc
        ∫⁻ u in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal (Real.exp (-u)) ∂volume
          ≤ ∫⁻ _ in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal (Real.exp (-1)) ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun u hu ↦
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hu.1]))
        _ = ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (3 / 2 - 1) := by
              rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ = ENNReal.ofReal (Real.exp (-1) / 2) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; norm_num; ring_nf
    have hb₂ : ∫⁻ u in Ico (3 / 2 : ℝ) 2, ENNReal.ofReal (Real.exp (-u)) ∂volume ≤
        ENNReal.ofReal (Real.exp (-3 / 2) / 2) := by
      calc
        ∫⁻ u in Ico (3 / 2 : ℝ) 2, ENNReal.ofReal (Real.exp (-u)) ∂volume
          ≤ ∫⁻ _ in Ico (3 / 2 : ℝ) 2, ENNReal.ofReal (Real.exp (-3 / 2)) ∂volume :=
              setLIntegral_mono' measurableSet_Ico fun u hu ↦
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hu.1]))
        _ = ENNReal.ofReal (Real.exp (-3 / 2)) * ENNReal.ofReal (2 - 3 / 2) := by
              rw [setLIntegral_const, Real.volume_Ico, mul_comm]
        _ = ENNReal.ofReal (Real.exp (-3 / 2) / 2) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; norm_num; ring_nf
    calc
      (∫⁻ u in Ioo (1 : ℝ) (3 / 2), ENNReal.ofReal (Real.exp (-u)) ∂volume) +
          ∫⁻ u in Ico (3 / 2 : ℝ) 2, ENNReal.ofReal (Real.exp (-u)) ∂volume
        ≤ ENNReal.ofReal (Real.exp (-1) / 2) + ENNReal.ofReal (Real.exp (-3 / 2) / 2) :=
          add_le_add hb₁ hb₂
      _ = ENNReal.ofReal (Real.exp (-1) / 2 + Real.exp (-3 / 2) / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal (Real.exp (-1)) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr ?_
          have hexp : Real.exp (-3 / 2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
          linarith
  have heq₁ : leftHaar S₁ = c := by simp [heq, hr₁]
  have heq₂ : leftHaar S₂ = c := by simp [heq, hr₂]
  rw [heq₁] at hl₁
  rw [heq₂] at hl₂_lt
  exact not_lt_of_ge hl₁ hl₂_lt

end AffGroup

/-! ### Left Regular, Quasi-Regular, and Co-Adjoint Representations of `AffGroup` -/

/-- **Eqs. (3.2), (5.1)** (`\label{eq:ax+b-left-regular}`, `\label{eq:left-reg-repr}`): Left regular
shift action $\Lambda(g) f(h) = f(g^{-1} h)$ of a group $G$ on functions $G \to U$. -/
def leftRegularFun {G U : Type*} [Group G] (g : G) (f : G → U) (h : G) : U :=
  f (g⁻¹ * h)

theorem leftRegularFun_def {G U : Type*} [Group G] (g : G) (f : G → U) :
    leftRegularFun g f = fun h ↦ f (g⁻¹ * h) := by rfl

@[simp, grind =]
theorem leftRegularFun_apply {G U : Type*} [Group G] (g : G) (f : G → U) (h : G) :
    leftRegularFun g f h = f (g⁻¹ * h) := by rfl

@[simp]
theorem leftRegularFun_one {G U : Type*} [Group G] (f : G → U) :
    leftRegularFun (1 : G) f = f := by ext h; simp

theorem leftRegularFun_mul {G U : Type*} [Group G] (g₁ g₂ : G) (f : G → U) :
    leftRegularFun (g₁ * g₂) f = leftRegularFun g₁ (leftRegularFun g₂ f) := by
  ext h; simp [mul_assoc]

theorem ae_of_ae_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α} {g₁ g₂ : α → β}
    (h : g₁ =ᵐ[μ] g₂) : ∀ᵐ x ∂μ, g₁ x = g₂ x :=
  h

private lemma memLp_leftRegular_aff (g : AffGroup) (f : Lp ℂ 2 AffGroup.leftHaar) :
    MemLp (fun h : AffGroup ↦ f (g⁻¹ * h)) 2 AffGroup.leftHaar :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_mul_left AffGroup.leftHaar g⁻¹)

/-- **Eq. (3.2)** (`\label{eq:ax+b-left-regular}`): Unitary left regular operator $\Lambda(g)$ on
$L^2(\mathrm{Aff}, dg)$. -/
def affLeftRegularEquiv (g : AffGroup) :
    Lp ℂ 2 AffGroup.leftHaar ≃ₗᵢ[ℂ] Lp ℂ 2 AffGroup.leftHaar where
  toFun f := (memLp_leftRegular_aff g f).toLp (fun h ↦ f (g⁻¹ * h))
  invFun f := (memLp_leftRegular_aff g⁻¹ f).toLp (fun h ↦ f (g⁻¹⁻¹ * h))
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_leftRegular_aff g (f₁ + f₂)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_add ((memLp_leftRegular_aff g f₁).toLp _)
        ((memLp_leftRegular_aff g f₂).toLp _)),
      ae_of_ae_eq (memLp_leftRegular_aff g f₁).coeFn_toLp,
      ae_of_ae_eq (memLp_leftRegular_aff g f₂).coeFn_toLp,
      (eventually_mul_left_iff AffGroup.leftHaar g⁻¹).mpr (ae_of_ae_eq (Lp.coeFn_add f₁ f₂))]
      with h h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_leftRegular_aff g (c • f)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_smul c ((memLp_leftRegular_aff g f).toLp _)),
      ae_of_ae_eq (memLp_leftRegular_aff g f).coeFn_toLp,
      (eventually_mul_left_iff AffGroup.leftHaar g⁻¹).mpr (ae_of_ae_eq (Lp.coeFn_smul c f))]
      with h h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  left_inv f := Lp.ext <| by
    let tf := (memLp_leftRegular_aff g f).toLp (fun h ↦ f (g⁻¹ * h))
    filter_upwards [ae_of_ae_eq (memLp_leftRegular_aff g⁻¹ tf).coeFn_toLp,
      (eventually_mul_left_iff AffGroup.leftHaar g).mpr
        (ae_of_ae_eq (memLp_leftRegular_aff g f).coeFn_toLp)] with h h1 h2
    rw [h1, inv_inv, h2, inv_mul_cancel_left]
  right_inv f := Lp.ext <| by
    let tf := (memLp_leftRegular_aff g⁻¹ f).toLp (fun h ↦ f (g⁻¹⁻¹ * h))
    filter_upwards [ae_of_ae_eq (memLp_leftRegular_aff g tf).coeFn_toLp,
      (eventually_mul_left_iff AffGroup.leftHaar g⁻¹).mpr
        (ae_of_ae_eq (memLp_leftRegular_aff g⁻¹ f).coeFn_toLp)] with h h1 h2
    rw [h1, h2, inv_inv, mul_inv_cancel_left]
  norm_map' f := by
    change ‖(memLp_leftRegular_aff g f).toLp (fun h ↦ f (g⁻¹ * h))‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_leftRegular_aff g f).coeFn_toLp, ← Function.comp_def,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        (measurePreserving_mul_left AffGroup.leftHaar g⁻¹)]

theorem coeFn_affLeftRegularEquiv (g : AffGroup) (f : Lp ℂ 2 AffGroup.leftHaar) :
    ⇑(affLeftRegularEquiv g f) =ᵐ[AffGroup.leftHaar] fun h ↦ f (g⁻¹ * h) :=
  (memLp_leftRegular_aff g f).coeFn_toLp

/-- Unitary left regular representation $\Lambda$ of `AffGroup` on $L^2(\mathrm{Aff}, dg)$. -/
def affLeftRegularL2 : ContRepresentation ℂ AffGroup (Lp ℂ 2 AffGroup.leftHaar) :=
  .ofMonoidHom
    { toFun g := (affLeftRegularEquiv g).toLinearIsometry.toContinuousLinearMap
      map_one' := by
        ext f : 1
        refine Lp.ext ?_
        filter_upwards [coeFn_affLeftRegularEquiv 1 f] with h hh
        change (affLeftRegularEquiv 1 f) h = f h
        rw [hh, inv_one, one_mul]
      map_mul' g₁ g₂ := by
        ext f : 1
        refine Lp.ext ?_
        let f₂ := affLeftRegularEquiv g₂ f
        filter_upwards [ae_of_ae_eq (coeFn_affLeftRegularEquiv (g₁ * g₂) f),
          ae_of_ae_eq (coeFn_affLeftRegularEquiv g₁ f₂),
          (eventually_mul_left_iff AffGroup.leftHaar g₁⁻¹).mpr
            (ae_of_ae_eq (coeFn_affLeftRegularEquiv g₂ f))] with h h1 h2 h3
        change (affLeftRegularEquiv (g₁ * g₂) f) h = (affLeftRegularEquiv g₁ f₂) h
        rw [h1, h2, h3, mul_inv_rev, mul_assoc] }

theorem coeFn_affLeftRegularL2 (g : AffGroup) (f : Lp ℂ 2 AffGroup.leftHaar) :
    ⇑(affLeftRegularL2 g f) =ᵐ[AffGroup.leftHaar] fun h ↦ f (g⁻¹ * h) :=
  (memLp_leftRegular_aff g f).coeFn_toLp

theorem isUnitary_affLeftRegularL2 : affLeftRegularL2.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦
    (affLeftRegularEquiv g).norm_map f

/-- **Eq. (3.4)** (`\label{eq:ax+b-repr-quasi-reg}`): Pointwise quasi-regular action
$[\rho_p(a, b) f](x) = a^{-1/p} f((x - b)/a)$ on functions $\mathbb{R} \to \mathbb{C}$. For
$p = \infty$ ($1/p = 0$), use `affQuasiRegInftyFun`. -/
def affQuasiRegFun (p : ℝ) (g : AffGroup) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((g.scale ^ (-(1 / p)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale)

theorem affQuasiRegFun_def (p : ℝ) (g : AffGroup) (f : ℝ → ℂ) (x : ℝ) :
    affQuasiRegFun p g f x =
      ((g.scale ^ (-(1 / p)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale) := by rfl

/-- Pointwise $L^\infty$ quasi-regular action $[\rho_\infty(a, b) f](x) = f((x - b)/a)$. -/
def affQuasiRegInftyFun (g : AffGroup) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f ((x - g.shift) / g.scale)

@[simp, grind =]
theorem affQuasiRegInftyFun_apply (g : AffGroup) (f : ℝ → ℂ) (x : ℝ) :
    affQuasiRegInftyFun g f x = f ((x - g.shift) / g.scale) := by rfl

@[simp]
theorem affQuasiRegInftyFun_one (f : ℝ → ℂ) : affQuasiRegInftyFun 1 f = f := by
  ext x; simp [affQuasiRegInftyFun]

theorem affQuasiRegInftyFun_mul (g₁ g₂ : AffGroup) (f : ℝ → ℂ) :
    affQuasiRegInftyFun (g₁ * g₂) f = affQuasiRegInftyFun g₁ (affQuasiRegInftyFun g₂ f) := by
  ext x
  simp only [affQuasiRegInftyFun_apply, AffGroup.mul_scale, AffGroup.mul_shift]
  congr 1
  field_simp [g₁.scale_ne_zero, g₂.scale_ne_zero]
  ring

theorem ae_eq_comp_qmp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {f : α → β} (hf : QuasiMeasurePreserving f μa μb)
    {g₁ g₂ : β → γ} (h : g₁ =ᵐ[μb] g₂) :
    ∀ᵐ x ∂μa, g₁ (f x) = g₂ (f x) :=
  hf.tendsto_ae.eventually (ae_of_ae_eq h)

theorem ae_comp_qmp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {f : α → β} (hf : QuasiMeasurePreserving f μa μb)
    {p : β → Prop} (h : ∀ᵐ y ∂μb, p y) :
    ∀ᵐ x ∂μa, p (f x) :=
  hf.tendsto_ae.eventually h

theorem quasiMeasurePreserving_affineMap (g : AffGroup) :
    QuasiMeasurePreserving (fun x : ℝ ↦ (x - g.shift) / g.scale) volume volume := by
  have heq : (fun x : ℝ ↦ (x - g.shift) / g.scale) =
      (fun y : ℝ ↦ g.scale⁻¹ * y) ∘ (fun x : ℝ ↦ x - g.shift) := by
    ext x; simp [div_eq_inv_mul]
  rw [heq]
  refine QuasiMeasurePreserving.comp ?_
    (measurePreserving_sub_right volume g.shift).quasiMeasurePreserving
  exact { aemeasurable := (by fun_prop : Measurable _).aemeasurable
          absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
            rw [Measure.map_apply (by fun_prop) hs,
              Real.volume_preimage_mul_left (inv_ne_zero g.scale_ne_zero)]
            simp [h0] }

theorem quasiMeasurePreserving_scaleMul (a : ℝ) (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun lam : ℝ ↦ a * lam) volume volume :=
  { aemeasurable := (by fun_prop : Measurable _).aemeasurable
    absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.map_apply (by fun_prop) hs, Real.volume_preimage_mul_left ha, h0, mul_zero] }

theorem quasiMeasurePreserving_neg_real :
    QuasiMeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving

private lemma enorm_complex_of_pos {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private lemma eLpNorm_affQuasiRegFun_eq {p : ℝ≥0∞} (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm (affQuasiRegFun p.toReal g f) p volume = eLpNorm f p volume := by
  have hc_pos : 0 < g.scale ^ (-(1 / p.toReal)) := Real.rpow_pos_of_pos g.scale_pos _
  have hrew : affQuasiRegFun p.toReal g f =
      ((g.scale ^ (-(1 / p.toReal)) : ℝ) : ℂ) •
        ((⇑f ∘ fun y : ℝ ↦ g.scale⁻¹ • y) ∘ fun x : ℝ ↦ x - g.shift) := by
    ext x; simp [affQuasiRegFun, div_eq_inv_mul, smul_eq_mul]
  have hqmp_dil : QuasiMeasurePreserving (fun y : ℝ ↦ g.scale⁻¹ • y) volume volume := by
    simpa only [smul_eq_mul] using
      quasiMeasurePreserving_scaleMul g.scale⁻¹ (inv_ne_zero g.scale_ne_zero)
  rw [hrew, eLpNorm_const_smul,
    eLpNorm_comp_measurePreserving ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      hqmp_dil) (measurePreserving_sub_right volume g.shift),
    Function.comp_def, (volume : Measure ℝ).eLpNorm_comp_inv_smul f g.scale_ne_zero p,
    enorm_complex_of_pos hc_pos]
  simp only [Module.finrank_self, Nat.cast_one, abs_of_pos g.scale_pos, ← mul_assoc,
    ← ENNReal.ofReal_mul hc_pos.le, ← Real.rpow_add g.scale_pos, neg_add_cancel, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

private lemma memLp_affQuasiRegFun {p : ℝ≥0∞} (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    MemLp (affQuasiRegFun p.toReal g f) p volume :=
  memLp_iff.mpr ((eLpNorm_affQuasiRegFun_eq g f).trans_lt (Lp.eLpNorm_lt_top f))

/-- **Eq. (3.4)** (`\label{eq:ax+b-repr-quasi-reg}`): Isometric quasi-regular operator
$\rho_p(a, b)$ on $L^p(\mathbb{R})$ for $1 \le p \le \infty$. -/
def affQuasiRegLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : AffGroup) :
    Lp ℂ p (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℝ) where
  toFun f := (memLp_affQuasiRegFun g f).toLp (affQuasiRegFun p.toReal g f)
  invFun f := (memLp_affQuasiRegFun g⁻¹ f).toLp (affQuasiRegFun p.toReal g⁻¹ f)
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_affQuasiRegFun g (f₁ + f₂)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_add ((memLp_affQuasiRegFun g f₁).toLp _)
        ((memLp_affQuasiRegFun g f₂).toLp _)),
      ae_of_ae_eq (memLp_affQuasiRegFun g f₁).coeFn_toLp,
      ae_of_ae_eq (memLp_affQuasiRegFun g f₂).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g) (Lp.coeFn_add f₁ f₂)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    dsimp only [affQuasiRegFun, Pi.add_apply] at h5 ⊢
    rw [h5, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_affQuasiRegFun g (c • f)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_smul c ((memLp_affQuasiRegFun g f).toLp _)),
      ae_of_ae_eq (memLp_affQuasiRegFun g f).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g) (Lp.coeFn_smul c f)]
      with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    dsimp only [affQuasiRegFun, Pi.smul_apply] at h4 ⊢
    rw [h4, smul_eq_mul, smul_eq_mul, mul_left_comm]
  left_inv f := Lp.ext <| by
    let tf := (memLp_affQuasiRegFun g f).toLp (affQuasiRegFun p.toReal g f)
    filter_upwards [ae_of_ae_eq (memLp_affQuasiRegFun g⁻¹ tf).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g⁻¹)
        (memLp_affQuasiRegFun g f).coeFn_toLp] with x h1 h2
    rw [h1]; change _ * tf ((x - g⁻¹.shift) / g⁻¹.scale) = f x; rw [h2]
    simp only [affQuasiRegFun, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le, ← mul_assoc]
    have hmul : ((g.scale ^ (-(1 / p.toReal)))⁻¹ : ℝ) * g.scale ^ (-(1 / p.toReal)) = 1 :=
      inv_mul_cancel₀ (Real.rpow_pos_of_pos g.scale_pos _).ne'
    have harg : ((x - -(g.shift / g.scale)) / g.scale⁻¹ - g.shift) / g.scale = x := by
      field_simp [g.scale_ne_zero]; ring
    rw [← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul, harg]
  right_inv f := Lp.ext <| by
    let tf := (memLp_affQuasiRegFun g⁻¹ f).toLp (affQuasiRegFun p.toReal g⁻¹ f)
    filter_upwards [ae_of_ae_eq (memLp_affQuasiRegFun g tf).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g)
        (memLp_affQuasiRegFun g⁻¹ f).coeFn_toLp] with x h1 h2
    rw [h1]; change _ * tf ((x - g.shift) / g.scale) = f x; rw [h2]
    simp only [affQuasiRegFun, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le, ← mul_assoc]
    have hmul : g.scale ^ (-(1 / p.toReal)) * (g.scale ^ (-(1 / p.toReal)))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos g.scale_pos _).ne'
    have harg : (((x - g.shift) / g.scale) - -(g.shift / g.scale)) / g.scale⁻¹ = x := by
      field_simp [g.scale_ne_zero]; ring
    rw [← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul, harg]
  norm_map' f := by
    change ‖(memLp_affQuasiRegFun g f).toLp (affQuasiRegFun p.toReal g f)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_affQuasiRegFun g f).coeFn_toLp,
      eLpNorm_affQuasiRegFun_eq]

theorem coeFn_affQuasiRegLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    ⇑(affQuasiRegLp p g f) =ᵐ[volume] affQuasiRegFun p.toReal g f :=
  (memLp_affQuasiRegFun g f).coeFn_toLp

/-- **Eq. (3.4)** (`\label{eq:ax+b-repr-quasi-reg}`): Unitary quasi-regular representation $\rho_2$
of `AffGroup` on $L^2(\mathbb{R})$. -/
def affQuasiRegL2 : ContRepresentation ℂ AffGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  .ofMonoidHom
    { toFun g := (affQuasiRegLp 2 g).toLinearIsometry.toContinuousLinearMap
      map_one' := by
        ext f : 1
        refine Lp.ext ?_
        filter_upwards [ae_of_ae_eq (coeFn_affQuasiRegLp 1 f)] with x hx
        change affQuasiRegLp 2 1 f x = f x
        rw [hx]; simp [affQuasiRegFun]
      map_mul' g₁ g₂ := by
        ext f : 1
        refine Lp.ext ?_
        let f₂ := affQuasiRegLp 2 g₂ f
        filter_upwards [ae_of_ae_eq (coeFn_affQuasiRegLp (g₁ * g₂) f),
          ae_of_ae_eq (coeFn_affQuasiRegLp g₁ f₂),
          ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g₁)
            (coeFn_affQuasiRegLp g₂ f)] with x h1 h2 h3
        change affQuasiRegLp 2 (g₁ * g₂) f x = affQuasiRegLp 2 g₁ f₂ x
        rw [h1, h2]; change _ = _ * f₂ ((x - g₁.shift) / g₁.scale); rw [h3]
        simp only [affQuasiRegFun, AffGroup.mul_scale, AffGroup.mul_shift, ENNReal.toReal_ofNat]
        rw [Real.mul_rpow g₁.scale_pos.le g₂.scale_pos.le, Complex.ofReal_mul, mul_assoc]
        have harg : (x - (g₁.scale * g₂.shift + g₁.shift)) / (g₁.scale * g₂.scale) =
            ((x - g₁.shift) / g₁.scale - g₂.shift) / g₂.scale := by
          field_simp [g₁.scale_ne_zero, g₂.scale_ne_zero]; ring
        rw [harg] }

@[simp]
theorem affQuasiRegL2_apply (g : AffGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affQuasiRegL2 g f = affQuasiRegLp 2 g f := by rfl

theorem coeFn_affQuasiRegL2 (g : AffGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(affQuasiRegL2 g f) =ᵐ[volume]
      fun x : ℝ ↦ ((g.scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f ((x - g.shift) / g.scale) := by
  rw [affQuasiRegL2_apply]
  exact (coeFn_affQuasiRegLp g f).trans (Eventually.of_forall fun x ↦ by simp [affQuasiRegFun])

theorem isUnitary_affQuasiRegL2 : affQuasiRegL2.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ (affQuasiRegLp 2 g).norm_map f

/-- **Eq. (3.6)** (`\label{eq:ax+b-repr-co-adj}`): Pointwise co-adjoint action
$[\hat{\rho}_p(a, b) f](\lambda) = a^{1/p} e^{-2\pi i b \lambda} f(a \lambda)$. -/
def affCoadjointFun (p : ℝ) (g : AffGroup) (f : ℝ → ℂ) (lam : ℝ) : ℂ :=
  ((g.scale ^ (1 / p) : ℝ) : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) *
    f (g.scale * lam)

theorem affCoadjointFun_def (p : ℝ) (g : AffGroup) (f : ℝ → ℂ) (lam : ℝ) :
    affCoadjointFun p g f lam =
      ((g.scale ^ (1 / p) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) *
        f (g.scale * lam) := by rfl

private lemma norm_exp_neg_two_pi_I_mul (b lam : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (lam : ℂ))‖ = 1 := by
  have heq : -2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (lam : ℂ) =
      ((-2 * Real.pi * b * lam : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma eLpNorm_affCoadjointFun_eq {p : ℝ≥0∞} (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm (affCoadjointFun p.toReal g f) p volume = eLpNorm f p volume := by
  have hc_pos : 0 < g.scale ^ (1 / p.toReal) := Real.rpow_pos_of_pos g.scale_pos _
  have hqmp_smul : QuasiMeasurePreserving (fun lam : ℝ ↦ g.scale⁻¹⁻¹ • lam) volume volume := by
    simpa only [inv_inv, smul_eq_mul] using
      quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero
  have hm_dil : AEStronglyMeasurable (fun lam : ℝ ↦ f (g.scale⁻¹⁻¹ • lam)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hqmp_smul
  have hm_phase : Continuous (fun lam : ℝ ↦
      ((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ))) := by fun_prop
  have hm : AEStronglyMeasurable (affCoadjointFun p.toReal g f) volume :=
    hm_phase.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero))
  have hnorm_eq : ∀ lam : ℝ, ‖affCoadjointFun p.toReal g f lam‖ =
      ‖(((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) • fun x : ℝ ↦ f (g.scale⁻¹⁻¹ • x)) lam‖ :=
    fun lam ↦ by
      simp only [affCoadjointFun, Pi.smul_apply, norm_mul, norm_exp_neg_two_pi_I_mul, mul_one,
        inv_inv, smul_eq_mul]
  rw [eLpNorm_congr_norm_ae hm (hm_dil.const_smul _) (Eventually.of_forall hnorm_eq),
    eLpNorm_const_smul, (volume : Measure ℝ).eLpNorm_comp_inv_smul f
      (inv_ne_zero g.scale_ne_zero) p, enorm_complex_of_pos hc_pos]
  simp only [Module.finrank_self, Nat.cast_one, abs_inv, abs_of_pos g.scale_pos,
    Real.inv_rpow g.scale_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le,
    mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma memLp_affCoadjointFun {p : ℝ≥0∞} (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    MemLp (affCoadjointFun p.toReal g f) p volume :=
  memLp_iff.mpr ((eLpNorm_affCoadjointFun_eq g f).trans_lt (Lp.eLpNorm_lt_top f))

/-- **Eq. (3.6)** (`\label{eq:ax+b-repr-co-adj}`): Isometric co-adjoint operator
$\hat{\rho}_p(a, b)$ on $L^p(\mathbb{R})$ for $1 \le p \le \infty$. -/
def affCoadjointLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : AffGroup) :
    Lp ℂ p (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℝ) where
  toFun f := (memLp_affCoadjointFun g f).toLp (affCoadjointFun p.toReal g f)
  invFun f := (memLp_affCoadjointFun g⁻¹ f).toLp (affCoadjointFun p.toReal g⁻¹ f)
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_affCoadjointFun g (f₁ + f₂)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_add ((memLp_affCoadjointFun g f₁).toLp _)
        ((memLp_affCoadjointFun g f₂).toLp _)),
      ae_of_ae_eq (memLp_affCoadjointFun g f₁).coeFn_toLp,
      ae_of_ae_eq (memLp_affCoadjointFun g f₂).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
        (Lp.coeFn_add f₁ f₂)] with lam h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    dsimp only [affCoadjointFun, Pi.add_apply] at h5 ⊢
    rw [h5, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_affCoadjointFun g (c • f)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_smul c ((memLp_affCoadjointFun g f).toLp _)),
      ae_of_ae_eq (memLp_affCoadjointFun g f).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
        (Lp.coeFn_smul c f)] with lam h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    dsimp only [affCoadjointFun, Pi.smul_apply] at h4 ⊢
    rw [h4, smul_eq_mul, smul_eq_mul]; ring
  left_inv f := Lp.ext <| by
    let tf := (memLp_affCoadjointFun g f).toLp (affCoadjointFun p.toReal g f)
    filter_upwards [ae_of_ae_eq (memLp_affCoadjointFun g⁻¹ tf).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g⁻¹.scale g⁻¹.scale_ne_zero)
        (memLp_affCoadjointFun g f).coeFn_toLp] with lam h1 h2
    rw [h1]; change _ * _ * tf (g⁻¹.scale * lam) = f lam; rw [h2]
    simp only [affCoadjointFun, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le]
    have harg : g.scale * (g.scale⁻¹ * lam) = lam := mul_inv_cancel_left₀ g.scale_ne_zero lam
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) * ↑lam) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑(g.scale⁻¹ * lam)) = 1 := by
      rw [← Complex.exp_add]
      have hz : -2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) * ↑lam +
          -2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑(g.scale⁻¹ * lam) = 0 := by
        have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_ne_zero
        push_cast; field_simp [hsc]; ring
      rw [hz, Complex.exp_zero]
    have hsc : (((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ) * ((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) =
        1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos g.scale_pos _).ne',
        Complex.ofReal_one]
    rw [harg]
    calc
      (((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) * ↑lam) *
          (((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑(g.scale⁻¹ * lam)) * f lam)
        = ((((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ) * ((g.scale ^ (1 / p.toReal) : ℝ) : ℂ)) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) * ↑lam) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑(g.scale⁻¹ * lam))) *
            f lam := by ring
      _ = f lam := by rw [hsc, hexp, one_mul, one_mul]
  right_inv f := Lp.ext <| by
    let tf := (memLp_affCoadjointFun g⁻¹ f).toLp (affCoadjointFun p.toReal g⁻¹ f)
    filter_upwards [ae_of_ae_eq (memLp_affCoadjointFun g tf).coeFn_toLp,
      ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
        (memLp_affCoadjointFun g⁻¹ f).coeFn_toLp] with lam h1 h2
    rw [h1]; change _ * _ * tf (g.scale * lam) = f lam; rw [h2]
    simp only [affCoadjointFun, AffGroup.inv_scale, AffGroup.inv_shift,
      Real.inv_rpow g.scale_pos.le]
    have harg : g.scale⁻¹ * (g.scale * lam) = lam := inv_mul_cancel_left₀ g.scale_ne_zero lam
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) *
          ↑(g.scale * lam)) = 1 := by
      rw [← Complex.exp_add]
      have hz : -2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam +
          -2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) * ↑(g.scale * lam) = 0 := by
        have hsc : (g.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.scale_ne_zero
        push_cast; field_simp [hsc]; ring
      rw [hz, Complex.exp_zero]
    have hsc : ((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) *
        (((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.rpow_pos_of_pos g.scale_pos _).ne',
        Complex.ofReal_one]
    rw [harg]
    calc
      ((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam) *
          ((((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) *
              ↑(g.scale * lam)) * f lam)
        = (((g.scale ^ (1 / p.toReal) : ℝ) : ℂ) * (((g.scale ^ (1 / p.toReal))⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g.shift * ↑lam) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑(-(g.shift / g.scale)) *
                ↑(g.scale * lam))) * f lam := by ring
      _ = f lam := by rw [hsc, hexp, one_mul, one_mul]
  norm_map' f := by
    change ‖(memLp_affCoadjointFun g f).toLp (affCoadjointFun p.toReal g f)‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_affCoadjointFun g f).coeFn_toLp,
      eLpNorm_affCoadjointFun_eq]

theorem coeFn_affCoadjointLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : AffGroup)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    ⇑(affCoadjointLp p g f) =ᵐ[volume] affCoadjointFun p.toReal g f :=
  (memLp_affCoadjointFun g f).coeFn_toLp

/-- **Eq. (3.6)** (`\label{eq:ax+b-repr-co-adj}`): Unitary co-adjoint representation $\hat{\rho}_2$
of `AffGroup` on $L^2(\mathbb{R})$. -/
def affCoadjointL2 : ContRepresentation ℂ AffGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  .ofMonoidHom
    { toFun g := (affCoadjointLp 2 g).toLinearIsometry.toContinuousLinearMap
      map_one' := by
        ext f : 1
        refine Lp.ext ?_
        filter_upwards [ae_of_ae_eq (coeFn_affCoadjointLp 1 f)] with lam hlam
        change affCoadjointLp 2 1 f lam = f lam
        rw [hlam]; simp [affCoadjointFun]
      map_mul' g₁ g₂ := by
        ext f : 1
        refine Lp.ext ?_
        let f₂ := affCoadjointLp 2 g₂ f
        filter_upwards [ae_of_ae_eq (coeFn_affCoadjointLp (g₁ * g₂) f),
          ae_of_ae_eq (coeFn_affCoadjointLp g₁ f₂),
          ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g₁.scale g₁.scale_ne_zero)
            (coeFn_affCoadjointLp g₂ f)] with lam h1 h2 h3
        change affCoadjointLp 2 (g₁ * g₂) f lam = affCoadjointLp 2 g₁ f₂ lam
        rw [h1, h2]; change _ = _ * _ * f₂ (g₁.scale * lam); rw [h3]
        simp only [affCoadjointFun, AffGroup.mul_scale, AffGroup.mul_shift, ENNReal.toReal_ofNat]
        rw [Real.mul_rpow g₁.scale_pos.le g₂.scale_pos.le, Complex.ofReal_mul]
        have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ↑(g₁.scale * g₂.shift + g₁.shift) * ↑lam) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g₁.shift * ↑lam) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ↑g₂.shift * ↑(g₁.scale * lam)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have harg : g₁.scale * g₂.scale * lam = g₂.scale * (g₁.scale * lam) := by ring
        rw [hexp, harg]; ring }

@[simp]
theorem affCoadjointL2_apply (g : AffGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affCoadjointL2 g f = affCoadjointLp 2 g f := by rfl

theorem coeFn_affCoadjointL2 (g : AffGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(affCoadjointL2 g f) =ᵐ[volume]
      fun lam : ℝ ↦ ((g.scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (g.shift : ℂ) * (lam : ℂ)) *
        f (g.scale * lam) := by
  rw [affCoadjointL2_apply]
  exact (coeFn_affCoadjointLp g f).trans (Eventually.of_forall fun lam ↦ by
    simp [affCoadjointFun])

theorem isUnitary_affCoadjointL2 : affCoadjointL2.IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ (affCoadjointLp 2 g).norm_map f

private lemma memLp_reflect_real {p : ℝ≥0∞} (f : Lp ℂ p (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ f (-x)) p volume :=
  (Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_neg volume)

/-- **Eq. (3.8)** (`\label{eq:J-map}`): Unitary reflection operator
$J : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ given by $(J f)(\lambda) = f(-\lambda)$. -/
def reflectionL2 : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_reflect_real f).toLp (fun x : ℝ ↦ f (-x))
  invFun f := (memLp_reflect_real f).toLp (fun x : ℝ ↦ f (-x))
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_reflect_real (f₁ + f₂)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_add ((memLp_reflect_real f₁).toLp _)
        ((memLp_reflect_real f₂).toLp _)),
      ae_of_ae_eq (memLp_reflect_real f₁).coeFn_toLp,
      ae_of_ae_eq (memLp_reflect_real f₂).coeFn_toLp,
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (Lp.coeFn_add f₁ f₂)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]; exact h5
  map_smul' c f := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_reflect_real (c • f)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_smul c ((memLp_reflect_real f).toLp _)),
      ae_of_ae_eq (memLp_reflect_real f).coeFn_toLp,
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (Lp.coeFn_smul c f)]
      with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; exact h4
  left_inv f := Lp.ext <| by
    let tf := (memLp_reflect_real f).toLp (fun x : ℝ ↦ f (-x))
    filter_upwards [ae_of_ae_eq (memLp_reflect_real tf).coeFn_toLp,
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (memLp_reflect_real f).coeFn_toLp]
      with x h1 h2
    rw [h1, h2]; simp
  right_inv f := Lp.ext <| by
    let tf := (memLp_reflect_real f).toLp (fun x : ℝ ↦ f (-x))
    filter_upwards [ae_of_ae_eq (memLp_reflect_real tf).coeFn_toLp,
      ae_eq_comp_qmp quasiMeasurePreserving_neg_real (memLp_reflect_real f).coeFn_toLp]
      with x h1 h2
    rw [h1, h2]; simp
  norm_map' f := by
    change ‖(memLp_reflect_real f).toLp (fun x : ℝ ↦ f (-x))‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (memLp_reflect_real f).coeFn_toLp, ← Function.comp_def,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        (Measure.measurePreserving_neg volume)]

theorem coeFn_reflectionL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(reflectionL2 f) =ᵐ[volume] fun x : ℝ ↦ f (-x) :=
  (memLp_reflect_real f).coeFn_toLp

@[simp]
theorem reflectionL2_reflectionL2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    reflectionL2 (reflectionL2 f) = f :=
  reflectionL2.symm_apply_apply f

/-- **Eq. (3.9)** (`\label{eq:J-swaps-reps}`): Reflection $J$ intertwines $\hat{\rho}_2(a, b)$ and
$\hat{\rho}_2(a, -b)$ via the outer automorphism `AffGroup.reflectAut`. -/
theorem affCoadjointL2_reflectAut_reflectionL2 (g : AffGroup)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    affCoadjointL2 (AffGroup.reflectAut g) (reflectionL2 f) =
      reflectionL2 (affCoadjointL2 g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_affCoadjointL2 (AffGroup.reflectAut g) (reflectionL2 f),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
      (coeFn_reflectionL2 f),
    coeFn_reflectionL2 (affCoadjointL2 g f),
    ae_eq_comp_qmp quasiMeasurePreserving_neg_real (coeFn_affCoadjointL2 g f)]
    with lam h1 h2 h3 h4
  rw [h1, h3]
  change _ * _ * (reflectionL2 f) (g.scale * lam) = (affCoadjointL2 g f) (-lam)
  rw [h2, h4]
  simp only [AffGroup.reflectAut_scale, AffGroup.reflectAut_shift]
  congr 2
  · congr 1; push_cast; ring
  · ring

end Papers.arxiv_1209_5072

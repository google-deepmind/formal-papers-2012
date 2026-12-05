/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.HermiteDeficiency

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Weighted Phase-Space Differential Operators and Plane-Wave Kernels

Formalization of Remark 2.1 and the phase-space differential realizations in Section 2b of
M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and S. Arjika,
*$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase space*
(`arXiv:1211.0308v1`, `main.tex`, lines 527–563) in Lean with
standard Lean axioms.

Building on `SelfAdjointExtensions` and `HermiteDeficiency`, this module formalizes:
1. **Weighted inner product and formal Hermiticity**:
   `weightedInner`, `weightedMomDiffOp`, and `weightedPosDiffOp`, formal Hermiticity under
   integration by parts with vanishing boundary product (`weightedMomDiffOp_symm`,
   `weightedPosDiffOp_symm`), and canonical deformed commutation relations at $\beta = 0$ and
   $\alpha = 0$ (`comm_mul_x_weightedMomDiffOp`, `comm_weightedPosDiffOp_mul_p`).
2. **Plane-wave Fourier kernels and eigenkernel ODEs**:
   `sigmaKernel`, `posToMomKernel`, `momToPosKernel`, the general-$(\alpha, \beta)$ extensions
   `sigmaGen`, `sigmaMomGen`, `repairedPosToMomKernel`, and `repairedMomToPosKernel` (coinciding
   with `posToMomKernel` and `momToPosKernel` when $\beta = \alpha > 0$), exact eigenkernel
   differential equations (`weightedMomDiffOp_repairedPosToMomKernel`,
   `weightedPosDiffOp_repairedMomToPosKernel`, `weightedMomDiffOp_posToMomKernel_eq`,
   `weightedPosDiffOp_momToPosKernel_eq`), and disproofs for $\alpha \ne \beta$
   (`weightedMomDiffOp_posToMomKernel_ne_of_ne`, `weightedPosDiffOp_momToPosKernel_ne_of_ne`,
   `erratum_posToMomKernel_witness`, `erratum_momToPosKernel_witness`).
3. **Intended-domain joint witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$)**:
   `section2b_intended_domain_witness_half_half` combining Theorem 2.1, deficiency states, and
   phase-space eigenkernel ODEs.

## Main declarations

* `Papers.arxiv_1211_0308.weightedInner`, `Papers.arxiv_1211_0308.weightedMomDiffOp`,
  `Papers.arxiv_1211_0308.weightedPosDiffOp`,
  `Papers.arxiv_1211_0308.phaseSpaceWeight_ne_zero`,
  `Papers.arxiv_1211_0308.weightedMomDiffOp_symm`,
  `Papers.arxiv_1211_0308.weightedPosDiffOp_symm`,
  `Papers.arxiv_1211_0308.comm_mul_x_weightedMomDiffOp`,
  `Papers.arxiv_1211_0308.comm_weightedPosDiffOp_mul_p`.
* `Papers.arxiv_1211_0308.sigmaKernel`, `Papers.arxiv_1211_0308.posToMomKernel`,
  `Papers.arxiv_1211_0308.momToPosKernel`, `Papers.arxiv_1211_0308.sigmaGen`,
  `Papers.arxiv_1211_0308.sigmaMomGen`,
  `Papers.arxiv_1211_0308.repairedPosToMomKernel`,
  `Papers.arxiv_1211_0308.repairedMomToPosKernel`,
  `Papers.arxiv_1211_0308.weightedMomDiffOp_repairedPosToMomKernel`,
  `Papers.arxiv_1211_0308.weightedPosDiffOp_repairedMomToPosKernel`,
  `Papers.arxiv_1211_0308.weightedMomDiffOp_posToMomKernel_eq`,
  `Papers.arxiv_1211_0308.weightedPosDiffOp_momToPosKernel_eq`,
  `Papers.arxiv_1211_0308.weightedMomDiffOp_posToMomKernel_ne_of_ne`,
  `Papers.arxiv_1211_0308.weightedPosDiffOp_momToPosKernel_ne_of_ne`,
  `Papers.arxiv_1211_0308.erratum_posToMomKernel_witness`,
  `Papers.arxiv_1211_0308.erratum_momToPosKernel_witness`,
  `Papers.arxiv_1211_0308.section2b_intended_domain_witness_half_half`.

## Source correspondence

Corresponds to `main.tex` (Section 2b, Remark 2.1, lines 527–563):
* `\label{aa1}`, Remark 2.1 (lines 527–563):
  `weightedInner`, `weightedMomDiffOp`, `weightedPosDiffOp`, `weightedMomDiffOp_symm`,
  `weightedPosDiffOp_symm`, `comm_mul_x_weightedMomDiffOp`, `sigmaKernel`, `posToMomKernel`,
  `momToPosKernel`, `sigmaGen`, `sigmaMomGen`, `repairedPosToMomKernel`,
  `repairedMomToPosKernel`, `weightedMomDiffOp_repairedPosToMomKernel`,
  `weightedPosDiffOp_repairedMomToPosKernel`, `weightedMomDiffOp_posToMomKernel_eq`,
  `weightedPosDiffOp_momToPosKernel_eq`, `weightedMomDiffOp_posToMomKernel_ne_of_ne`,
  `weightedPosDiffOp_momToPosKernel_ne_of_ne`.
-/

public section

noncomputable section

open scoped LinearPMap

namespace Papers.arxiv_1211_0308

/-! ### Weighted Phase-Space Differential Operators and Plane-Wave Kernels -/

section Remark21

/-- The $\theta$-weighted formal inner product $\langle f, g \rangle_w =
\int_{\mathbb{R}} w(x)^{-1} \overline{f(x)}\, g(x)\, dx$ (lines 543 and 558). -/
def weightedInner (w : ℝ → ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ x : ℝ, ((w x)⁻¹ : ℂ) * starRingEnd ℂ (f x) * g x

lemma weightedInner_def (w : ℝ → ℝ) (f g : ℝ → ℂ) :
    weightedInner w f g = ∫ x : ℝ, ((w x)⁻¹ : ℂ) * starRingEnd ℂ (f x) * g x := by rfl

/-- Position-space momentum differential operator $\hat{p}_w f(x) = -i\, w(x)\, f'(x)$
(`\label{aa1}`, line 533). -/
def weightedMomDiffOp (w : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (w x : ℂ) * deriv f x

lemma weightedMomDiffOp_def (w : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weightedMomDiffOp w f x = -Complex.I * (w x : ℂ) * deriv f x := by rfl

/-- Momentum-space position differential operator $\hat{x}_w f(p) = i\, w(p)\, f'(p)$
(`\label{aa2}`, line 549). -/
def weightedPosDiffOp (w : ℝ → ℝ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  Complex.I * (w p : ℂ) * deriv f p

lemma weightedPosDiffOp_def (w : ℝ → ℝ) (f : ℝ → ℂ) (p : ℝ) :
    weightedPosDiffOp w f p = Complex.I * (w p : ℂ) * deriv f p := by rfl

lemma weightedPosDiffOp_eq_neg_weightedMomDiffOp (w : ℝ → ℝ) (f : ℝ → ℂ) (u : ℝ) :
    weightedPosDiffOp w f u = -weightedMomDiffOp w f u := by
  rw [weightedPosDiffOp_def, weightedMomDiffOp_def]; ring

/-- Nonvanishing of the deformation weight $\theta(x, p_0) = 1 + \alpha x^2 + \beta p_0^2$ for
$\alpha, \beta \ge 0$. -/
theorem phaseSpaceWeight_ne_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (p₀ x : ℝ) :
    1 + α * x ^ 2 + β * p₀ ^ 2 ≠ 0 :=
  (by positivity : 0 < 1 + α * x ^ 2 + β * p₀ ^ 2).ne'

private lemma integral_conj_mul_deriv_eq_neg {f g : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (hf'g : MeasureTheory.Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv f x) * g x))
    (hfg' : MeasureTheory.Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * deriv g x))
    (hbot : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) Filter.atBot (nhds 0))
    (htop : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) Filter.atTop (nhds 0)) :
    (∫ x : ℝ, starRingEnd ℂ (f x) * deriv g x) =
      -(∫ x : ℝ, starRingEnd ℂ (deriv f x) * g x) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (f y) * g y)
      (starRingEnd ℂ (deriv f x) * g x + starRingEnd ℂ (f x) * deriv g x) x := fun x ↦
    ((hf x).hasDerivAt.star).mul (hg x).hasDerivAt
  have hsum0 :
      (∫ x : ℝ, (starRingEnd ℂ (deriv f x) * g x + starRingEnd ℂ (f x) * deriv g x)) =
        (0 : ℂ) - 0 :=
    MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hf'g.add hfg') hbot htop
  rw [MeasureTheory.integral_add hf'g hfg', sub_self] at hsum0
  exact eq_neg_of_add_eq_zero_right hsum0

/-- **Formal Hermiticity of `weightedMomDiffOp` (`\label{aa1}`, lines 543–545, 561).** -/
theorem weightedMomDiffOp_symm {w : ℝ → ℝ} (hw : ∀ x : ℝ, w x ≠ 0) {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf'g : MeasureTheory.Integrable (fun x : ℝ ↦ starRingEnd ℂ (deriv f x) * g x))
    (hfg' : MeasureTheory.Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * deriv g x))
    (hbot : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) Filter.atBot (nhds 0))
    (htop : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) Filter.atTop (nhds 0)) :
    weightedInner w f (weightedMomDiffOp w g) =
      weightedInner w (weightedMomDiffOp w f) g := by
  have hibp := integral_conj_mul_deriv_eq_neg hf hg hf'g hfg' hbot htop
  have hlhs : (fun x : ℝ ↦ ((w x)⁻¹ : ℂ) * starRingEnd ℂ (f x) * weightedMomDiffOp w g x) =
      fun x : ℝ ↦ (-Complex.I) * (starRingEnd ℂ (f x) * deriv g x) := by
    ext x; have hwx : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x)
    rw [weightedMomDiffOp_def]; field_simp [hwx]
  have hrhs : (fun x : ℝ ↦ ((w x)⁻¹ : ℂ) * starRingEnd ℂ (weightedMomDiffOp w f x) * g x) =
      fun x : ℝ ↦ Complex.I * (starRingEnd ℂ (deriv f x) * g x) := by
    ext x; have hwx : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x)
    rw [weightedMomDiffOp_def, map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]; field_simp [hwx]
  rw [weightedInner_def, weightedInner_def, hlhs, hrhs, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hibp]; ring

/-- **Formal Hermiticity of `weightedPosDiffOp` (`\label{aa2}`, lines 557–561).** -/
theorem weightedPosDiffOp_symm {w : ℝ → ℝ} (hw : ∀ p : ℝ, w p ≠ 0) {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf'g : MeasureTheory.Integrable (fun p : ℝ ↦ starRingEnd ℂ (deriv f p) * g p))
    (hfg' : MeasureTheory.Integrable (fun p : ℝ ↦ starRingEnd ℂ (f p) * deriv g p))
    (hbot : Filter.Tendsto (fun p : ℝ ↦ starRingEnd ℂ (f p) * g p) Filter.atBot (nhds 0))
    (htop : Filter.Tendsto (fun p : ℝ ↦ starRingEnd ℂ (f p) * g p) Filter.atTop (nhds 0)) :
    weightedInner w f (weightedPosDiffOp w g) =
      weightedInner w (weightedPosDiffOp w f) g := by
  have hibp := integral_conj_mul_deriv_eq_neg hf hg hf'g hfg' hbot htop
  have hlhs : (fun p : ℝ ↦ ((w p)⁻¹ : ℂ) * starRingEnd ℂ (f p) * weightedPosDiffOp w g p) =
      fun p : ℝ ↦ Complex.I * (starRingEnd ℂ (f p) * deriv g p) := by
    ext p; have hwp : (w p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw p)
    rw [weightedPosDiffOp_def]; field_simp [hwp]
  have hrhs : (fun p : ℝ ↦ ((w p)⁻¹ : ℂ) * starRingEnd ℂ (weightedPosDiffOp w f p) * g p) =
      fun p : ℝ ↦ (-Complex.I) * (starRingEnd ℂ (deriv f p) * g p) := by
    ext p; have hwp : (w p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw p)
    rw [weightedPosDiffOp_def, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp [hwp]
  rw [weightedInner_def, weightedInner_def, hlhs, hrhs, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hibp]; ring

private lemma deriv_ofReal_mul {f : ℝ → ℂ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun y : ℝ ↦ (y : ℂ) * f y) x = f x + (x : ℂ) * deriv f x := by
  have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
    have h := (hasDerivAt_id x).ofReal_comp; rw [Complex.ofReal_one] at h; exact h
  rw [deriv_fun_mul hid.differentiableAt (hf x), hid.deriv, one_mul]

/-- **Deformed commutation in the $\beta = 0$ position representation**:
$([x, \hat{p}_w] f)(x) = i (1 + \alpha x^2) f(x)$ for $w(x) = 1 + \alpha x^2$. -/
theorem comm_mul_x_weightedMomDiffOp (α : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) (x : ℝ) :
    (x : ℂ) * weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2) f x -
        weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2) (fun y ↦ (y : ℂ) * f y) x =
      Complex.I * ((1 + α * x ^ 2 : ℝ) : ℂ) * f x := by
  rw [weightedMomDiffOp_def, weightedMomDiffOp_def, deriv_ofReal_mul hf x]; ring

/-- **Deformed commutation in the $\alpha = 0$ momentum representation**:
$([\hat{x}_w, p] f)(p) = i (1 + \beta p^2) f(p)$ for $w(p) = 1 + \beta p^2$. -/
theorem comm_weightedPosDiffOp_mul_p (β : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) (p : ℝ) :
    weightedPosDiffOp (fun q ↦ 1 + β * q ^ 2) (fun q ↦ (q : ℂ) * f q) p -
        (p : ℂ) * weightedPosDiffOp (fun q ↦ 1 + β * q ^ 2) f p =
      Complex.I * ((1 + β * p ^ 2 : ℝ) : ℂ) * f p := by
  rw [weightedPosDiffOp_def, weightedPosDiffOp_def, deriv_ofReal_mul hf p]; ring

/-- Plane-wave scale function $\sigma_\alpha(u) = \sqrt{u^2 + \alpha^{-1}}$ (line 541). -/
def sigmaKernel (α u : ℝ) : ℝ := Real.sqrt (u ^ 2 + α⁻¹)

lemma sigmaKernel_def (α u : ℝ) : sigmaKernel α u = Real.sqrt (u ^ 2 + α⁻¹) := by rfl

/-- Position-to-momentum plane-wave kernel (line 539). -/
def posToMomKernel (α p x : ℝ) : ℂ :=
  Complex.exp (((Complex.I * (p : ℂ)) / ((α * sigmaKernel α p : ℝ) : ℂ)) *
    (Real.arctan (x / sigmaKernel α p) : ℂ))

lemma posToMomKernel_def (α p x : ℝ) :
    posToMomKernel α p x =
      Complex.exp (((Complex.I * (p : ℂ)) / ((α * sigmaKernel α p : ℝ) : ℂ)) *
        (Real.arctan (x / sigmaKernel α p) : ℂ)) := by rfl

/-- Momentum-to-position plane-wave kernel (line 553). -/
def momToPosKernel (α x p : ℝ) : ℂ :=
  Complex.exp (((-Complex.I * (x : ℂ)) / ((α * sigmaKernel α x : ℝ) : ℂ)) *
    (Real.arctan (p / sigmaKernel α x) : ℂ))

lemma momToPosKernel_def (α x p : ℝ) :
    momToPosKernel α x p =
      Complex.exp (((-Complex.I * (x : ℂ)) / ((α * sigmaKernel α x : ℝ) : ℂ)) *
        (Real.arctan (p / sigmaKernel α x) : ℂ)) := by rfl

/-- General-$(\alpha, \beta)$ scale function $\sigma_{\alpha, \beta}(p) =
\sqrt{(1 + \beta p^2) / \alpha}$. -/
def sigmaGen (α β p : ℝ) : ℝ := Real.sqrt ((1 + β * p ^ 2) / α)

lemma sigmaGen_def (α β p : ℝ) : sigmaGen α β p = Real.sqrt ((1 + β * p ^ 2) / α) := by rfl

/-- General-$(\alpha, \beta)$ momentum-space scale function
$\tilde{\sigma}_{\alpha, \beta}(x) = \sqrt{(1 + \alpha x^2) / \beta}$. -/
def sigmaMomGen (α β x : ℝ) : ℝ := Real.sqrt ((1 + α * x ^ 2) / β)

lemma sigmaMomGen_def (α β x : ℝ) :
    sigmaMomGen α β x = Real.sqrt ((1 + α * x ^ 2) / β) := by rfl

lemma sigmaMomGen_eq_sigmaGen_swap (α β x : ℝ) :
    sigmaMomGen α β x = sigmaGen β α x := by rfl

/-- General-$(\alpha, \beta)$ position-to-momentum plane-wave eigenkernel. -/
def repairedPosToMomKernel (α β p x : ℝ) : ℂ :=
  Complex.exp (((Complex.I * (p : ℂ)) / ((α * sigmaGen α β p : ℝ) : ℂ)) *
    (Real.arctan (x / sigmaGen α β p) : ℂ))

lemma repairedPosToMomKernel_def (α β p x : ℝ) :
    repairedPosToMomKernel α β p x =
      Complex.exp (((Complex.I * (p : ℂ)) / ((α * sigmaGen α β p : ℝ) : ℂ)) *
        (Real.arctan (x / sigmaGen α β p) : ℂ)) := by rfl

/-- General-$(\alpha, \beta)$ momentum-to-position plane-wave eigenkernel. -/
def repairedMomToPosKernel (α β x p : ℝ) : ℂ :=
  Complex.exp (((-Complex.I * (x : ℂ)) / ((β * sigmaMomGen α β x : ℝ) : ℂ)) *
    (Real.arctan (p / sigmaMomGen α β x) : ℂ))

lemma repairedMomToPosKernel_def (α β x p : ℝ) :
    repairedMomToPosKernel α β x p =
      Complex.exp (((-Complex.I * (x : ℂ)) / ((β * sigmaMomGen α β x : ℝ) : ℂ)) *
        (Real.arctan (p / sigmaMomGen α β x) : ℂ)) := by rfl

lemma repairedMomToPosKernel_eq_repairedPosToMomKernel_neg (α β x p : ℝ) :
    repairedMomToPosKernel α β x p = repairedPosToMomKernel β α (-x) p := by
  have hsig : sigmaGen β α (-x) = sigmaMomGen α β x := by
    rw [sigmaGen_def, sigmaMomGen_def, neg_sq]
  rw [repairedMomToPosKernel_def, repairedPosToMomKernel_def, hsig, Complex.ofReal_neg,
    mul_neg, neg_mul]

/-- At equal deformation parameters $\beta = \alpha > 0$, `sigmaGen α α p = sigmaKernel α p`. -/
theorem sigmaGen_self {α : ℝ} (hα : 0 < α) (p : ℝ) :
    sigmaGen α α p = sigmaKernel α p := by
  rw [sigmaGen_def, sigmaKernel_def]; congr 1; field_simp [hα.ne']; ring

/-- At equal deformation parameters $\beta = \alpha > 0$, `sigmaMomGen α α x = sigmaKernel α x`. -/
theorem sigmaMomGen_self {α : ℝ} (hα : 0 < α) (x : ℝ) :
    sigmaMomGen α α x = sigmaKernel α x :=
  sigmaGen_self hα x

/-- At equal deformation parameters $\beta = \alpha > 0$, `repairedPosToMomKernel α α p x`
coincides with `posToMomKernel α p x` of line 539. -/
theorem repairedPosToMomKernel_self {α : ℝ} (hα : 0 < α) (p x : ℝ) :
    repairedPosToMomKernel α α p x = posToMomKernel α p x := by
  rw [repairedPosToMomKernel_def, posToMomKernel_def, sigmaGen_self hα p]

/-- At equal deformation parameters $\beta = \alpha > 0$, `repairedMomToPosKernel α α x p`
coincides with `momToPosKernel α x p` of line 553. -/
theorem repairedMomToPosKernel_self {α : ℝ} (hα : 0 < α) (x p : ℝ) :
    repairedMomToPosKernel α α x p = momToPosKernel α x p := by
  rw [repairedMomToPosKernel_def, momToPosKernel_def, sigmaMomGen_self hα x]

lemma momToPosKernel_eq_posToMomKernel_neg (α x p : ℝ) :
    momToPosKernel α x p = posToMomKernel α (-x) p := by
  have hsig : sigmaKernel α (-x) = sigmaKernel α x := by
    rw [sigmaKernel_def, sigmaKernel_def, neg_sq]
  rw [momToPosKernel_def, posToMomKernel_def, hsig, Complex.ofReal_neg, mul_neg, neg_mul]

theorem repairedPosToMomKernel_ne_zero (α β p x : ℝ) : repairedPosToMomKernel α β p x ≠ 0 :=
  Complex.exp_ne_zero _

theorem repairedMomToPosKernel_ne_zero (α β x p : ℝ) : repairedMomToPosKernel α β x p ≠ 0 :=
  Complex.exp_ne_zero _

theorem posToMomKernel_ne_zero (α p x : ℝ) : posToMomKernel α p x ≠ 0 :=
  Complex.exp_ne_zero _

theorem momToPosKernel_ne_zero (α x p : ℝ) : momToPosKernel α x p ≠ 0 :=
  Complex.exp_ne_zero _

private lemma deriv_repairedPosToMomKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (p x : ℝ) :
    deriv (repairedPosToMomKernel α β p) x =
      repairedPosToMomKernel α β p x *
        ((Complex.I * (p : ℂ)) / ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ)) := by
  let σ : ℝ := sigmaGen α β p
  have hrad_pos : 0 < (1 + β * p ^ 2) / α := div_pos (by positivity) hα
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hrad_pos
  have hσ_sq : σ ^ 2 = (1 + β * p ^ 2) / α := by
    dsimp only [σ]; rw [sigmaGen_def]; exact Real.sq_sqrt hrad_pos.le
  have hασ_sq : α * σ ^ 2 = 1 + β * p ^ 2 := by rw [hσ_sq, mul_div_cancel₀ _ hα.ne']
  let c : ℂ := (Complex.I * (p : ℂ)) / ((α * σ : ℝ) : ℂ)
  have hd_inner : HasDerivAt (fun y : ℝ ↦ Real.arctan (y / σ))
      ((1 / (1 + (x / σ) ^ 2)) * (1 / σ)) x :=
    ((hasDerivAt_id x).div_const σ).arctan
  have hd_exp : HasDerivAt (repairedPosToMomKernel α β p)
      (repairedPosToMomKernel α β p x *
        (c * (((1 / (1 + (x / σ) ^ 2)) * (1 / σ) : ℝ) : ℂ))) x :=
    (hd_inner.ofReal_comp.const_mul c).cexp
  rw [hd_exp.deriv]
  congr 1
  have hreal_simp :
      (1 / (1 + (x / σ) ^ 2)) * (1 / σ) = (α * σ) / (1 + α * x ^ 2 + β * p ^ 2) := by
    have hden1 : σ ^ 2 + x ^ 2 ≠ 0 := (by positivity : 0 < σ ^ 2 + x ^ 2).ne'
    have hden2 : 1 + α * x ^ 2 + β * p ^ 2 ≠ 0 := phaseSpaceWeight_ne_zero hα.le hβ p x
    field_simp [hσ_pos.ne', hden1, hden2]; linarith [hασ_sq]
  have hασ_ne : ((α * σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hα hσ_pos).ne'
  have hw_ne : ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (phaseSpaceWeight_ne_zero hα.le hβ p x)
  dsimp only [c]; rw [hreal_simp, Complex.ofReal_div]; field_simp [hασ_ne, hw_ne]

/-- **General-$(\alpha, \beta)$ position-to-momentum eigenkernel equation**: for $\alpha > 0$
and $\beta \ge 0$,
$-i (1 + \alpha x^2 + \beta p^2) \partial_x K_{\alpha, \beta}^+(p, x) =
p\, K_{\alpha, \beta}^+(p, x)$. -/
theorem weightedMomDiffOp_repairedPosToMomKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (p x : ℝ) :
    weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2 + β * p ^ 2) (repairedPosToMomKernel α β p) x =
      (p : ℂ) * repairedPosToMomKernel α β p x := by
  have hw_ne : ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (phaseSpaceWeight_ne_zero hα.le hβ p x)
  rw [weightedMomDiffOp_def, deriv_repairedPosToMomKernel hα hβ p x]
  calc -Complex.I * ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) *
          (repairedPosToMomKernel α β p x *
            (Complex.I * (p : ℂ) / ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ)))
      = (-(Complex.I * Complex.I)) * (p : ℂ) * repairedPosToMomKernel α β p x *
          (((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) /
            ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ)) := by ring
    _ = (p : ℂ) * repairedPosToMomKernel α β p x := by rw [Complex.I_mul_I, div_self hw_ne]; ring

/-- **General-$(\alpha, \beta)$ momentum-to-position eigenkernel equation**: for $\alpha \ge 0$
and $\beta > 0$,
$i (1 + \alpha x^2 + \beta p^2) \partial_p K_{\alpha, \beta}^-(x, p) =
x\, K_{\alpha, \beta}^-(x, p)$. -/
theorem weightedPosDiffOp_repairedMomToPosKernel {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (x p : ℝ) :
    weightedPosDiffOp (fun q ↦ 1 + α * x ^ 2 + β * q ^ 2) (repairedMomToPosKernel α β x) p =
      (x : ℂ) * repairedMomToPosKernel α β x p := by
  have hfun : repairedMomToPosKernel α β x = repairedPosToMomKernel β α (-x) :=
    funext fun q ↦ repairedMomToPosKernel_eq_repairedPosToMomKernel_neg α β x q
  have hw_eq : (fun q : ℝ ↦ 1 + α * x ^ 2 + β * q ^ 2) =
      (fun q : ℝ ↦ 1 + β * q ^ 2 + α * (-x) ^ 2) := by ext q; ring
  rw [hfun, hw_eq, weightedPosDiffOp_eq_neg_weightedMomDiffOp,
    weightedMomDiffOp_repairedPosToMomKernel hβ hα (-x) p, Complex.ofReal_neg]
  ring

/-- **Position-to-momentum eigenkernel equation (`\label{aa1}`, line 539)** at
$\beta = \alpha > 0$:
$-i (1 + \alpha x^2 + \alpha p^2) \partial_x K_\alpha^+(p, x) = p\, K_\alpha^+(p, x)$. -/
theorem weightedMomDiffOp_posToMomKernel_eq {α : ℝ} (hα : 0 < α) (p x : ℝ) :
    weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2 + α * p ^ 2) (posToMomKernel α p) x =
      (p : ℂ) * posToMomKernel α p x := by
  have hfun : posToMomKernel α p = repairedPosToMomKernel α α p :=
    funext fun y ↦ (repairedPosToMomKernel_self hα p y).symm
  rw [hfun]
  exact weightedMomDiffOp_repairedPosToMomKernel hα hα.le p x

/-- **Momentum-to-position eigenkernel equation (`\label{aa2}`, line 553)** at
$\beta = \alpha > 0$:
$i (1 + \alpha x^2 + \alpha p^2) \partial_p K_\alpha^-(x, p) = x\, K_\alpha^-(x, p)$. -/
theorem weightedPosDiffOp_momToPosKernel_eq {α : ℝ} (hα : 0 < α) (x p : ℝ) :
    weightedPosDiffOp (fun q ↦ 1 + α * x ^ 2 + α * q ^ 2) (momToPosKernel α x) p =
      (x : ℂ) * momToPosKernel α x p := by
  have hfun : momToPosKernel α x = posToMomKernel α (-x) :=
    funext fun q ↦ momToPosKernel_eq_posToMomKernel_neg α x q
  have hw_eq : (fun q : ℝ ↦ 1 + α * x ^ 2 + α * q ^ 2) =
      (fun q : ℝ ↦ 1 + α * q ^ 2 + α * (-x) ^ 2) := by ext q; ring
  rw [hfun, hw_eq, weightedPosDiffOp_eq_neg_weightedMomDiffOp,
    weightedMomDiffOp_posToMomKernel_eq hα (-x) p, Complex.ofReal_neg]
  ring

/-- **Disproof of general-$\beta$ eigenkernel claim for `posToMomKernel` (`main.tex:539`)**:
whenever $\alpha > 0$, $\beta \in \mathbb{R}$, $\alpha \ne \beta$, and $p \ne 0$, the literal kernel
$K_\alpha^+(p, x)$ with $\sigma(p) = \sqrt{p^2 + 1/\alpha}$ fails the eigenkernel ODE at
$x = 0$. -/
theorem weightedMomDiffOp_posToMomKernel_ne_of_ne {α β : ℝ} (hα : 0 < α)
    (hne : α ≠ β) {p : ℝ} (hp : p ≠ 0) :
    weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2 + β * p ^ 2) (posToMomKernel α p) 0 ≠
      (p : ℂ) * posToMomKernel α p 0 := by
  have hfun : posToMomKernel α p = repairedPosToMomKernel α α p :=
    funext fun y ↦ (repairedPosToMomKernel_self hα p y).symm
  have hd : deriv (posToMomKernel α p) 0 =
      posToMomKernel α p 0 * ((Complex.I * (p : ℂ)) / ((1 + α * p ^ 2 : ℝ) : ℂ)) := by
    rw [hfun]
    simpa [repairedPosToMomKernel_self hα p 0] using
      deriv_repairedPosToMomKernel hα hα.le p 0
  have hw_a : ((1 + α * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hk_ne : posToMomKernel α p 0 ≠ 0 := posToMomKernel_ne_zero α p 0
  have hp_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  intro hEq
  rw [weightedMomDiffOp_def, hd] at hEq
  have hscale :
      ((1 + α * 0 ^ 2 + β * p ^ 2 : ℝ) : ℂ) = ((1 + α * p ^ 2 : ℝ) : ℂ) := by
    have hmul :
        (((1 + α * 0 ^ 2 + β * p ^ 2 : ℝ) : ℂ) / ((1 + α * p ^ 2 : ℝ) : ℂ)) *
          ((p : ℂ) * posToMomKernel α p 0) =
        (1 : ℂ) * ((p : ℂ) * posToMomKernel α p 0) := by
      calc (((1 + α * 0 ^ 2 + β * p ^ 2 : ℝ) : ℂ) / ((1 + α * p ^ 2 : ℝ) : ℂ)) *
              ((p : ℂ) * posToMomKernel α p 0)
          = (-(Complex.I * Complex.I)) *
              (((1 + α * 0 ^ 2 + β * p ^ 2 : ℝ) : ℂ) / ((1 + α * p ^ 2 : ℝ) : ℂ)) *
              ((p : ℂ) * posToMomKernel α p 0) := by rw [Complex.I_mul_I]; ring
        _ = -Complex.I * ((1 + α * 0 ^ 2 + β * p ^ 2 : ℝ) : ℂ) *
              (posToMomKernel α p 0 *
                ((Complex.I * (p : ℂ)) / ((1 + α * p ^ 2 : ℝ) : ℂ))) := by ring
        _ = (1 : ℂ) * ((p : ℂ) * posToMomKernel α p 0) := by rw [one_mul]; exact hEq
    have hdiv1 := mul_right_cancel₀ (mul_ne_zero hp_c hk_ne) hmul
    rw [div_eq_one_iff_eq hw_a] at hdiv1
    exact hdiv1
  have hreal := Complex.ofReal_injective hscale
  have hpow : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  exact hne (mul_right_cancel₀ hpow (by linarith)).symm

/-- Concrete counterexample witness for `posToMomKernel` (`main.tex:539`) at $\alpha = 1$,
$\beta = 2$, $p = 1$, $x = 0$: LHS equals $3/2 \ne 1 =$ RHS. -/
theorem erratum_posToMomKernel_witness :
    weightedMomDiffOp (fun y ↦ 1 + 1 * y ^ 2 + 2 * (1 : ℝ) ^ 2) (posToMomKernel 1 1) 0 =
        (3 / 2 : ℂ) ∧
      (1 : ℂ) * posToMomKernel 1 1 0 = 1 ∧
      weightedMomDiffOp (fun y ↦ 1 + 1 * y ^ 2 + 2 * (1 : ℝ) ^ 2) (posToMomKernel 1 1) 0 ≠
        (1 : ℂ) * posToMomKernel 1 1 0 := by
  have hk0 : posToMomKernel 1 1 0 = 1 := by simp [posToMomKernel_def]
  have hfun : posToMomKernel 1 1 = repairedPosToMomKernel 1 1 1 :=
    funext fun y ↦ (repairedPosToMomKernel_self one_pos 1 y).symm
  have hd : deriv (posToMomKernel 1 1) 0 = Complex.I / 2 := by
    rw [hfun, deriv_repairedPosToMomKernel one_pos one_pos.le 1 0,
      repairedPosToMomKernel_self one_pos 1 0, hk0]
    push_cast; norm_num
  have hlhs :
      weightedMomDiffOp (fun y ↦ 1 + 1 * y ^ 2 + 2 * (1 : ℝ) ^ 2) (posToMomKernel 1 1) 0 =
        (3 / 2 : ℂ) := by
    rw [weightedMomDiffOp_def, hd]
    calc -Complex.I * ((1 + 1 * 0 ^ 2 + 2 * (1 : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I / 2)
        = (-(Complex.I * Complex.I)) * (3 / 2 : ℂ) := by push_cast; ring
      _ = (3 / 2 : ℂ) := by rw [Complex.I_mul_I]; norm_num
  have hrhs : (1 : ℂ) * posToMomKernel 1 1 0 = 1 := by rw [hk0, mul_one]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- **Disproof of general-$\beta$ eigenkernel claim for `momToPosKernel` (`main.tex:553`)**:
whenever $\alpha > 0$, $\beta \in \mathbb{R}$, $\alpha \ne \beta$, $x \ne 0$, and $p \ne 0$, the
literal kernel $K_\alpha^-(x, p)$ with $\sigma(x) = \sqrt{x^2 + 1/\alpha}$ fails the eigenkernel
ODE. -/
theorem weightedPosDiffOp_momToPosKernel_ne_of_ne {α β : ℝ} (hα : 0 < α)
    (hne : α ≠ β) {x p : ℝ} (hx : x ≠ 0) (hp : p ≠ 0) :
    weightedPosDiffOp (fun q ↦ 1 + α * x ^ 2 + β * q ^ 2) (momToPosKernel α x) p ≠
      (x : ℂ) * momToPosKernel α x p := by
  have hfun : momToPosKernel α x = repairedPosToMomKernel α α (-x) :=
    funext fun q ↦ by
      rw [momToPosKernel_eq_posToMomKernel_neg, repairedPosToMomKernel_self hα (-x) q]
  have hd : deriv (momToPosKernel α x) p =
      momToPosKernel α x p *
        ((-Complex.I * (x : ℂ)) / ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ)) := by
    rw [hfun, deriv_repairedPosToMomKernel hα hα.le (-x) p,
      repairedPosToMomKernel_self hα (-x) p, ← momToPosKernel_eq_posToMomKernel_neg]
    congr 1; push_cast; ring
  have hw_a : ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hk_ne : momToPosKernel α x p ≠ 0 := momToPosKernel_ne_zero α x p
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  intro hEq
  rw [weightedPosDiffOp_def, hd] at hEq
  have hscale :
      ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) = ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ) := by
    have hmul :
        (((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) / ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ)) *
          ((x : ℂ) * momToPosKernel α x p) =
        (1 : ℂ) * ((x : ℂ) * momToPosKernel α x p) := by
      calc (((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) / ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ)) *
              ((x : ℂ) * momToPosKernel α x p)
          = (-(Complex.I * Complex.I)) *
              (((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) /
                ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ)) *
              ((x : ℂ) * momToPosKernel α x p) := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * ((1 + α * x ^ 2 + β * p ^ 2 : ℝ) : ℂ) *
              (momToPosKernel α x p *
                ((-Complex.I * (x : ℂ)) / ((1 + α * x ^ 2 + α * p ^ 2 : ℝ) : ℂ))) := by ring
        _ = (1 : ℂ) * ((x : ℂ) * momToPosKernel α x p) := by rw [one_mul]; exact hEq
    have hdiv1 := mul_right_cancel₀ (mul_ne_zero hx_c hk_ne) hmul
    rw [div_eq_one_iff_eq hw_a] at hdiv1
    exact hdiv1
  have hreal := Complex.ofReal_injective hscale
  have hpow : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  exact hne (mul_right_cancel₀ hpow (by linarith)).symm

/-- Concrete counterexample witness for `momToPosKernel` (`main.tex:553`) at $\alpha = 1$,
$\beta = 2$, $x = 1$, $p = 1$: LHS equals $\frac{4}{3} K_1^-(1, 1) \ne K_1^-(1, 1)$. -/
theorem erratum_momToPosKernel_witness :
    weightedPosDiffOp (fun q ↦ 1 + 1 * (1 : ℝ) ^ 2 + 2 * q ^ 2) (momToPosKernel 1 1) 1 =
        (4 / 3 : ℂ) * momToPosKernel 1 1 1 ∧
      weightedPosDiffOp (fun q ↦ 1 + 1 * (1 : ℝ) ^ 2 + 2 * q ^ 2) (momToPosKernel 1 1) 1 ≠
        (1 : ℂ) * momToPosKernel 1 1 1 := by
  have hfun : momToPosKernel 1 1 = repairedPosToMomKernel 1 1 (-1) :=
    funext fun q ↦ by
      rw [momToPosKernel_eq_posToMomKernel_neg, repairedPosToMomKernel_self one_pos (-1) q]
  have hd : deriv (momToPosKernel 1 1) 1 =
      momToPosKernel 1 1 1 * ((-Complex.I) / 3) := by
    rw [hfun, deriv_repairedPosToMomKernel one_pos one_pos.le (-1) 1,
      repairedPosToMomKernel_self one_pos (-1) 1, ← momToPosKernel_eq_posToMomKernel_neg]
    congr 1; push_cast; norm_num
  have hlhs :
      weightedPosDiffOp (fun q ↦ 1 + 1 * (1 : ℝ) ^ 2 + 2 * q ^ 2) (momToPosKernel 1 1) 1 =
        (4 / 3 : ℂ) * momToPosKernel 1 1 1 := by
    rw [weightedPosDiffOp_def, hd]
    calc Complex.I * ((1 + 1 * (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 : ℝ) : ℂ) *
            (momToPosKernel 1 1 1 * (-Complex.I / 3))
        = (-(Complex.I * Complex.I)) * (4 / 3 : ℂ) * momToPosKernel 1 1 1 := by push_cast; ring
      _ = (4 / 3 : ℂ) * momToPosKernel 1 1 1 := by rw [Complex.I_mul_I]; ring
  refine ⟨hlhs, ?_⟩
  rw [hlhs]
  intro hEq
  have h1 : (4 / 3 : ℂ) = 1 := mul_right_cancel₀ (momToPosKernel_ne_zero 1 1 1) hEq
  norm_num at h1

end Remark21

/-! ### Intended-Domain Joint Non-Vacuity Witness at $\alpha = \beta = 1/2$ -/

section Witness

/-- **Intended-domain joint witness for Section 2b** at $\alpha = \beta = \frac{1}{2}$ ($q = 3$,
$m_\alpha = m_\beta = 1$): verifies simultaneously non-essential-self-adjointness, $(1, 1)$
closure deficiency indices, distinct self-adjoint extensions, non-triviality and adjoint
eigenvalue equations of `posEigenState` and `momEigenState` at $z = i$, and exact eigenkernel ODEs
for `posToMomKernel` and `momToPosKernel`. -/
theorem section2b_intended_domain_witness_half_half :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    have hα : 0 < α := by norm_num
    have hβ : 0 < β := by norm_num
    have hαβ : α * β < 1 := by norm_num
    ¬ (posPMap α β).IsEssentiallySelfAdjoint ∧
    ¬ (momPMap α β).IsEssentiallySelfAdjoint ∧
    (posPMap α β).closure.HasDeficiencyIndicesOneOne ∧
    (momPMap α β).closure.HasDeficiencyIndicesOneOne ∧
    (∃ A₁ A₂ : FockSpace →ₗ.[ℂ] FockSpace,
      posPMap α β ≤ A₁ ∧ IsSelfAdjoint A₁ ∧ posPMap α β ≤ A₂ ∧ IsSelfAdjoint A₂ ∧ A₁ ≠ A₂) ∧
    (∃ B₁ B₂ : FockSpace →ₗ.[ℂ] FockSpace,
      momPMap α β ≤ B₁ ∧ IsSelfAdjoint B₁ ∧ momPMap α β ≤ B₂ ∧ IsSelfAdjoint B₂ ∧ B₁ ≠ B₂) ∧
    posEigenState α β hα hβ hαβ Complex.I ≠ 0 ∧
    momEigenState α β hα hβ hαβ Complex.I ≠ 0 ∧
    (posPMap α β)† ⟨posEigenState α β hα hβ hαβ Complex.I,
        posEigenState_mem_adjoint_domain hα hβ hαβ Complex.I⟩ =
      Complex.I • posEigenState α β hα hβ hαβ Complex.I ∧
    (momPMap α β)† ⟨momEigenState α β hα hβ hαβ Complex.I,
        momEigenState_mem_adjoint_domain hα hβ hαβ Complex.I⟩ =
      Complex.I • momEigenState α β hα hβ hαβ Complex.I ∧
    (∀ p x : ℝ,
      weightedMomDiffOp (fun y ↦ 1 + α * y ^ 2 + α * p ^ 2) (posToMomKernel α p) x =
        (p : ℂ) * posToMomKernel α p x) ∧
    (∀ x p : ℝ,
      weightedPosDiffOp (fun q ↦ 1 + α * x ^ 2 + α * q ^ 2) (momToPosKernel α x) p =
        (x : ℂ) * momToPosKernel α x p) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  exact ⟨not_isEssentiallySelfAdjoint_posPMap hα hβ hαβ,
    not_isEssentiallySelfAdjoint_momPMap hα hβ hαβ,
    hasDeficiencyIndicesOneOne_closure_posPMap hα hβ hαβ,
    hasDeficiencyIndicesOneOne_closure_momPMap hα hβ hαβ,
    exists_distinct_selfAdjoint_extensions_posPMap hα hβ hαβ,
    exists_distinct_selfAdjoint_extensions_momPMap hα hβ hαβ,
    posEigenState_ne_zero hα hβ hαβ Complex.I,
    momEigenState_ne_zero hα hβ hαβ Complex.I,
    posPMap_adjoint_posEigenState hα hβ hαβ Complex.I,
    momPMap_adjoint_momEigenState hα hβ hαβ Complex.I,
    weightedMomDiffOp_posToMomKernel_eq hα,
    weightedPosDiffOp_momToPosKernel_eq hα⟩

end Witness

end Papers.arxiv_1211_0308

end

end

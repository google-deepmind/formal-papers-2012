module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Jensen, "A novel isospectral
   deformation chain in supersymmetric quantum mechanics", arXiv:1208.1243 (v1),
   https://arxiv.org/abs/1208.1243. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.ODE.SpinTeukolsky.ChandrasekharDarboux
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.IntegratingFactor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Supersymmetric Partner Potentials and Darboux–Riccati Calculus

Core definitions and calculus tools for the supersymmetric quantum mechanics deformation chain in
`arXiv:1208.1243v1`.

## Main declarations

* `Papers.arxiv_1208_1243.plusPotential`, `Papers.arxiv_1208_1243.minusPotential`: the
  supersymmetric partner potentials $V_+(x) = W(x)^2 + W'(x)$ and $V_-(x) = W(x)^2 - W'(x)$.
* `Papers.arxiv_1208_1243.IsIsospectralOn`: predicate expressing that two differentiable
  superpotentials share the same partner potential $V_+$ on a set $U \subseteq \mathbb{R}$.
* `Papers.arxiv_1208_1243.multiplicativeDeform`, `Papers.arxiv_1208_1243.additiveDeform`:
  multiplicative and additive superpotential deformations.
* `Papers.arxiv_1208_1243.antideriv`: interval-integral antiderivative anchored at $x_0$.
* `Papers.arxiv_1208_1243.plusPotential_logDeriv`,
  `Papers.arxiv_1208_1243.plusPotential_logDeriv_eq_iff_schrodingerOp`: equivalence between
  $V_+(\text{logDeriv } U_0) = V$ and the linear zero-energy Schrödinger equation.
* `Papers.arxiv_1208_1243.plusPotential_add_exp_div`: invariance of $V_+$ and shift formula for
  $V_-$ under a logarithmic Darboux perturbation $W + D'/D$.
* `Papers.arxiv_1208_1243.eq_const_add_const_mul_integral_of_second_order`: uniqueness and
  explicit quadrature of $U'' + 2 W U' = 0$ on convex open sets.

## Source correspondence

* `main.tex:44-52` (Eqs. (1)–(3)), `main.tex:94` (Eq. (11)): `plusPotential`, `minusPotential`,
  `IsIsospectralOn`, `multiplicativeDeform`, `additiveDeform`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_1208_1243

/-! ### Supersymmetric Partner Potentials and Deformations -/

/-- Supersymmetric plus partner potential $V_+(x) = W(x)^2 + W'(x)$. -/
def plusPotential (W : ℝ → ℝ) (x : ℝ) : ℝ := W x ^ 2 + deriv W x

/-- Function-level defining formula for `plusPotential`. -/
theorem plusPotential_def (W : ℝ → ℝ) :
    plusPotential W = fun x ↦ W x ^ 2 + deriv W x := by rfl

/-- Pointwise evaluation of `plusPotential`. -/
@[simp, grind =]
theorem plusPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    plusPotential W x = W x ^ 2 + deriv W x := by rfl

/-- Supersymmetric minus partner potential $V_-(x) = W(x)^2 - W'(x)$. -/
def minusPotential (W : ℝ → ℝ) (x : ℝ) : ℝ := W x ^ 2 - deriv W x

/-- Function-level defining formula for `minusPotential`. -/
theorem minusPotential_def (W : ℝ → ℝ) :
    minusPotential W = fun x ↦ W x ^ 2 - deriv W x := by rfl

/-- Pointwise evaluation of `minusPotential`. -/
@[simp, grind =]
theorem minusPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    minusPotential W x = W x ^ 2 - deriv W x := by rfl

/-- Congruence of `plusPotential` on an open set `U`. -/
theorem plusPotential_congr_open {U : Set ℝ} (hU : IsOpen U) {W₁ W₂ : ℝ → ℝ}
    (hEq : EqOn W₁ W₂ U) {x : ℝ} (hx : x ∈ U) :
    plusPotential W₁ x = plusPotential W₂ x := by
  have hev : W₁ =ᶠ[𝓝 x] W₂ := eventuallyEq_of_mem (hU.mem_nhds hx) hEq
  simp only [plusPotential_apply, hEq hx, hev.deriv_eq]

/-- Congruence of `minusPotential` on an open set `U`. -/
theorem minusPotential_congr_open {U : Set ℝ} (hU : IsOpen U) {W₁ W₂ : ℝ → ℝ}
    (hEq : EqOn W₁ W₂ U) {x : ℝ} (hx : x ∈ U) :
    minusPotential W₁ x = minusPotential W₂ x := by
  have hev : W₁ =ᶠ[𝓝 x] W₂ := eventuallyEq_of_mem (hU.mem_nhds hx) hEq
  simp only [minusPotential_apply, hEq hx, hev.deriv_eq]

/-- Complex compatibility with `PaperLib.SpinTeukolsky.riccatiPlusPotential`. -/
theorem ofReal_plusPotential {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    (plusPotential W x : ℂ) =
      PaperLib.SpinTeukolsky.riccatiPlusPotential (fun y ↦ (W y : ℂ)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (W y : ℂ)) ((deriv W x : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hW.hasDerivAt
  simp only [plusPotential_apply, PaperLib.SpinTeukolsky.riccatiPlusPotential_def, hd.deriv]
  push_cast
  ring

/-- Complex compatibility with `PaperLib.SpinTeukolsky.riccatiMinusPotential`. -/
theorem ofReal_minusPotential {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    (minusPotential W x : ℂ) =
      PaperLib.SpinTeukolsky.riccatiMinusPotential (fun y ↦ (W y : ℂ)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (W y : ℂ)) ((deriv W x : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hW.hasDerivAt
  simp only [minusPotential_apply, PaperLib.SpinTeukolsky.riccatiMinusPotential_def, hd.deriv]
  push_cast
  ring

/-- Sum of partner potentials $V_+(x) + V_-(x) = 2 W(x)^2$. -/
theorem plusPotential_add_minusPotential (W : ℝ → ℝ) (x : ℝ) :
    plusPotential W x + minusPotential W x = 2 * W x ^ 2 := by
  simp only [plusPotential_apply, minusPotential_apply]
  ring

/-- Difference of partner potentials $V_+(x) - V_-(x) = 2 W'(x)$. -/
theorem plusPotential_sub_minusPotential (W : ℝ → ℝ) (x : ℝ) :
    plusPotential W x - minusPotential W x = 2 * deriv W x := by
  simp only [plusPotential_apply, minusPotential_apply]
  ring

/-- Isospectrality predicate on `U ⊆ ℝ`: both superpotentials are differentiable on `U` and induce
identical plus partner potentials `plusPotential W_hat x = plusPotential W x` for all `x ∈ U`. -/
def IsIsospectralOn (U : Set ℝ) (W W_hat : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ W U ∧ DifferentiableOn ℝ W_hat U ∧
    EqOn (plusPotential W_hat) (plusPotential W) U

/-- Defining formula for `IsIsospectralOn`. -/
theorem isIsospectralOn_def (U : Set ℝ) (W W_hat : ℝ → ℝ) :
    IsIsospectralOn U W W_hat =
      (DifferentiableOn ℝ W U ∧ DifferentiableOn ℝ W_hat U ∧
        EqOn (plusPotential W_hat) (plusPotential W) U) := by rfl

/-- Characterization of `IsIsospectralOn`. -/
@[simp, grind =]
theorem isIsospectralOn_iff {U : Set ℝ} {W W_hat : ℝ → ℝ} :
    IsIsospectralOn U W W_hat ↔
      DifferentiableOn ℝ W U ∧ DifferentiableOn ℝ W_hat U ∧
        EqOn (plusPotential W_hat) (plusPotential W) U := by exact Iff.rfl

/-- Reflexivity of `IsIsospectralOn` for differentiable superpotentials. -/
theorem isIsospectralOn_refl {U : Set ℝ} {W : ℝ → ℝ} (hW : DifferentiableOn ℝ W U) :
    IsIsospectralOn U W W :=
  ⟨hW, hW, eqOn_refl _ _⟩

/-- Symmetry of `IsIsospectralOn`. -/
theorem IsIsospectralOn.symm {U : Set ℝ} {W W_hat : ℝ → ℝ} (h : IsIsospectralOn U W W_hat) :
    IsIsospectralOn U W_hat W :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Transitivity of `IsIsospectralOn`. -/
theorem IsIsospectralOn.trans {U : Set ℝ} {W₁ W₂ W₃ : ℝ → ℝ}
    (h₁₂ : IsIsospectralOn U W₁ W₂) (h₂₃ : IsIsospectralOn U W₂ W₃) :
    IsIsospectralOn U W₁ W₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₂₃.2.2.trans h₁₂.2.2⟩

/-- Subset monotonicity of `IsIsospectralOn`. -/
theorem IsIsospectralOn.mono {U V : Set ℝ} {W W_hat : ℝ → ℝ}
    (h : IsIsospectralOn V W W_hat) (hUV : U ⊆ V) :
    IsIsospectralOn U W W_hat :=
  ⟨h.1.mono hUV, h.2.1.mono hUV, h.2.2.mono hUV⟩

/-- Multiplicative superpotential deformation $\hat{W}(x) = F(x) W(x)$. -/
def multiplicativeDeform (F W : ℝ → ℝ) (x : ℝ) : ℝ := F x * W x

/-- Function-level defining formula for `multiplicativeDeform`. -/
theorem multiplicativeDeform_def (F W : ℝ → ℝ) :
    multiplicativeDeform F W = fun x ↦ F x * W x := by rfl

/-- Pointwise evaluation of `multiplicativeDeform`. -/
@[simp, grind =]
theorem multiplicativeDeform_apply (F W : ℝ → ℝ) (x : ℝ) :
    multiplicativeDeform F W x = F x * W x := by rfl

/-- Additive superpotential deformation $\hat{W}(x) = W(x) + f(x)$. -/
def additiveDeform (f W : ℝ → ℝ) (x : ℝ) : ℝ := W x + f x

/-- Function-level defining formula for `additiveDeform`. -/
theorem additiveDeform_def (f W : ℝ → ℝ) :
    additiveDeform f W = fun x ↦ W x + f x := by rfl

/-- Pointwise evaluation of `additiveDeform`. -/
@[simp, grind =]
theorem additiveDeform_apply (f W : ℝ → ℝ) (x : ℝ) :
    additiveDeform f W x = W x + f x := by rfl

/-! ### Antiderivatives, Logarithmic Derivatives, and Schrödinger Bridge -/

/-- Canonical antiderivative anchored at `x₀` via interval integration `∫ t in x₀..x, g t`. -/
def antideriv (x₀ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x₀..x, g t

/-- Function-level defining formula for `antideriv`. -/
theorem antideriv_def (x₀ : ℝ) (g : ℝ → ℝ) :
    antideriv x₀ g = fun x ↦ ∫ t in x₀..x, g t := by rfl

/-- Pointwise evaluation of `antideriv`. -/
@[simp, grind =]
theorem antideriv_apply (x₀ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    antideriv x₀ g x = ∫ t in x₀..x, g t := by rfl

/-- Evaluation of `antideriv` at its anchor point `x₀`. -/
@[grind =]
theorem antideriv_self (x₀ : ℝ) (g : ℝ → ℝ) : antideriv x₀ g x₀ = 0 :=
  intervalIntegral.integral_same

/-- Fundamental theorem of calculus for `antideriv` on an open convex set `U` containing `x₀`. -/
theorem hasDerivAt_antideriv {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    HasDerivAt (antideriv x₀ g) (g x) x := by
  have h := ODE.hasDerivAt_forwardIntegratingFactor_of_mem_interior hUc.ordConnected hx₀
    (by rwa [hU.interior_eq]) (continuousOn_const (c := (0 : ℝ))) hg 0
  have hfun : ODE.forwardIntegratingFactor x₀ (fun _ ↦ (0 : ℝ)) g 0 = antideriv x₀ g := by
    ext t
    simp [ODE.forwardIntegratingFactor_apply, antideriv_apply]
  rw [hfun] at h
  simpa using h

/-- Continuous differentiability of `antideriv` on an open convex set `U`. -/
theorem differentiableOn_antideriv {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    DifferentiableOn ℝ (antideriv x₀ g) U := fun _ hx ↦
  (hasDerivAt_antideriv hU hUc hg hx₀ hx).differentiableAt.differentiableWithinAt

/-- Derivative of `antideriv` on an open convex set `U`. -/
theorem deriv_antideriv {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    deriv (antideriv x₀ g) x = g x :=
  (hasDerivAt_antideriv hU hUc hg hx₀ hx).deriv

/-- Derivative of `logDeriv f` at a point where `f` is twice differentiable and nonvanishing. -/
theorem hasDerivAt_logDeriv {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hf2 : DifferentiableAt ℝ (deriv f) x) (hf0 : f x ≠ 0) :
    HasDerivAt (logDeriv f) ((deriv (deriv f) x * f x - deriv f x ^ 2) / f x ^ 2) x := by
  have hdiv : HasDerivAt (fun y ↦ deriv f y / f y)
      ((deriv (deriv f) x * f x - deriv f x * deriv f x) / f x ^ 2) x :=
    hf2.hasDerivAt.div hf.hasDerivAt hf0
  have heq : (fun y ↦ deriv f y / f y) = logDeriv f := by
    ext y; exact (logDeriv_apply f y).symm
  rw [heq] at hdiv
  exact hdiv.congr_deriv (by ring)

/-- Differentiability of `logDeriv f` on an open set `U` where `f` is twice differentiable and
nonvanishing. -/
theorem differentiableOn_logDeriv {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f U) (hf2 : DifferentiableOn ℝ (deriv f) U)
    (hf0 : ∀ x ∈ U, f x ≠ 0) :
    DifferentiableOn ℝ (logDeriv f) U := fun x hx ↦
  (hasDerivAt_logDeriv (hf.differentiableAt (hU.mem_nhds hx))
    (hf2.differentiableAt (hU.mem_nhds hx)) (hf0 x hx)).differentiableAt.differentiableWithinAt

/-- Formula for `plusPotential (logDeriv U₀) x = U₀''(x) / U₀(x)`. -/
theorem plusPotential_logDeriv {U₀ : ℝ → ℝ} {x : ℝ}
    (hU₀ : DifferentiableAt ℝ U₀ x) (hU₀2 : DifferentiableAt ℝ (deriv U₀) x)
    (hU₀_ne : U₀ x ≠ 0) :
    plusPotential (logDeriv U₀) x = deriv (deriv U₀) x / U₀ x := by
  have hd := (hasDerivAt_logDeriv hU₀ hU₀2 hU₀_ne).deriv
  simp only [plusPotential_apply, logDeriv_apply, hd]
  field_simp [hU₀_ne]
  ring

/-- Equivalence between `plusPotential (logDeriv U₀) x = V x` and `ODE.schrodingerOp V U₀ x = 0`.
-/
theorem plusPotential_logDeriv_eq_iff_schrodingerOp {U₀ V : ℝ → ℝ} {x : ℝ}
    (hU₀ : DifferentiableAt ℝ U₀ x) (hU₀2 : DifferentiableAt ℝ (deriv U₀) x)
    (hU₀_ne : U₀ x ≠ 0) :
    plusPotential (logDeriv U₀) x = V x ↔ ODE.schrodingerOp V U₀ x = 0 := by
  rw [plusPotential_logDeriv hU₀ hU₀2 hU₀_ne, ODE.schrodingerOp_apply]
  rw [div_eq_iff hU₀_ne]
  constructor <;> intro h <;> linarith

/-- At any $C^2$ nonvanishing point `x`, `minusPotential (logDeriv U₀) x` coincides with
`ODE.darbouxPotential` applied to `plusPotential (logDeriv U₀)` and `U₀`. -/
theorem minusPotential_logDeriv_eq_darbouxPotential {U₀ : ℝ → ℝ} {x : ℝ}
    (hU₀ : ContDiffAt ℝ 2 U₀ x) (hU₀_ne : U₀ x ≠ 0) :
    minusPotential (logDeriv U₀) x =
      ODE.darbouxPotential (plusPotential (logDeriv U₀)) U₀ x := by
  have hd1 : DifferentiableAt ℝ U₀ x := hU₀.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv U₀) x :=
    (hU₀.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv U₀) x).differentiableAt (by norm_num)
  have hlog : deriv (deriv (fun t ↦ Real.log |U₀ t|)) x =
      (deriv (deriv U₀) x * U₀ x - deriv U₀ x ^ 2) / U₀ x ^ 2 :=
    ODE.deriv_deriv_log_abs hU₀ hU₀_ne
  rw [ODE.darbouxPotential_def, hlog, minusPotential_apply,
    plusPotential_logDeriv hd1 hd2 hU₀_ne, (hasDerivAt_logDeriv hd1 hd2 hU₀_ne).deriv,
    logDeriv_apply]
  field_simp [hU₀_ne]
  ring

/-- Derivative of `Real.log |f t|` at a point where `f` is differentiable and nonvanishing. -/
theorem hasDerivAt_log_abs {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log |f t|) (f' / f x) x := by
  have hfun : (fun t ↦ Real.log |f t|) = fun t ↦ Real.log (f t) := by
    ext t; exact Real.log_abs (f t)
  rw [hfun]
  exact (hf.log hx).congr_deriv (by ring)

/-- Core Darboux–Riccati logarithmic shift identity: if `W` is differentiable at `x`, `Φ` has
derivative `W x` at `x`, and `D` has derivative `c * exp (-2 * Φ x)` with `D x ≠ 0` on a
neighborhood of `x` (specifically `HasDerivAt D ...`), then `W_new = W + D'/D` satisfies
`plusPotential W_new x = plusPotential W x` and the `minusPotential` shift formula. -/
theorem plusPotential_add_exp_div {U : Set ℝ} (hU : IsOpen U) {W Φ D : ℝ → ℝ} (c : ℝ)
    (hW : DifferentiableOn ℝ W U)
    (hΦ : ∀ x ∈ U, HasDerivAt Φ (W x) x)
    (hD : ∀ x ∈ U, HasDerivAt D (c * Real.exp (-2 * Φ x)) x)
    (hD_ne : ∀ x ∈ U, D x ≠ 0) {x : ℝ} (hx : x ∈ U) :
    plusPotential (fun y ↦ W y + c * Real.exp (-2 * Φ y) / D y) x = plusPotential W x ∧
      minusPotential (fun y ↦ W y + c * Real.exp (-2 * Φ y) / D y) x =
        minusPotential W x + 4 * W x * (c * Real.exp (-2 * Φ x) / D x) +
          2 * (c * Real.exp (-2 * Φ x) / D x) ^ 2 := by
  have hWx : HasDerivAt W (deriv W x) x := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hΦx : HasDerivAt Φ (W x) x := hΦ x hx
  have hDx : HasDerivAt D (c * Real.exp (-2 * Φ x)) x := hD x hx
  have hExp : HasDerivAt (fun y ↦ c * Real.exp (-2 * Φ y))
      (c * (Real.exp (-2 * Φ x) * (-2 * W x))) x :=
    (hΦx.const_mul (-2)).exp.const_mul c
  have hFrac : HasDerivAt (fun y ↦ c * Real.exp (-2 * Φ y) / D y)
      ((c * (Real.exp (-2 * Φ x) * (-2 * W x)) * D x -
        (c * Real.exp (-2 * Φ x)) * (c * Real.exp (-2 * Φ x))) / D x ^ 2) x :=
    hExp.div hDx (hD_ne x hx)
  have hSum : HasDerivAt (fun y ↦ W y + c * Real.exp (-2 * Φ y) / D y)
      (deriv W x + (c * (Real.exp (-2 * Φ x) * (-2 * W x)) * D x -
        (c * Real.exp (-2 * Φ x)) * (c * Real.exp (-2 * Φ x))) / D x ^ 2) x :=
    hWx.add hFrac
  have hne := hD_ne x hx
  simp only [plusPotential_apply, minusPotential_apply, hSum.deriv]
  constructor <;> · field_simp [hne]; ring

/-- Differentiability of `W + c * exp (-2 * Φ) / D` on an open set `U`. -/
theorem differentiableOn_add_exp_div {U : Set ℝ} (hU : IsOpen U) {W Φ D : ℝ → ℝ} (c : ℝ)
    (hW : DifferentiableOn ℝ W U)
    (hΦ : ∀ x ∈ U, HasDerivAt Φ (W x) x)
    (hD : ∀ x ∈ U, HasDerivAt D (c * Real.exp (-2 * Φ x)) x)
    (hD_ne : ∀ x ∈ U, D x ≠ 0) :
    DifferentiableOn ℝ (fun y ↦ W y + c * Real.exp (-2 * Φ y) / D y) U := by
  intro x hx
  have hWx := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hΦx := hΦ x hx
  have hDx := hD x hx
  have hExp := ((hΦx.const_mul (-2)).exp.const_mul c).differentiableAt
  exact (hWx.differentiableAt.add (hExp.div hDx.differentiableAt (hD_ne x hx)))
    |>.differentiableWithinAt

/-- Fundamental uniqueness and quadrature theorem for $U'' + 2 W U' = 0$ on an open convex set
`U` containing `x₀`. -/
theorem eq_const_add_const_mul_integral_of_second_order {U : Set ℝ} (hU : IsOpen U)
    (hUc : Convex ℝ U) {W U_fn : ℝ → ℝ} (hW : ContinuousOn W U)
    (hU1 : DifferentiableOn ℝ U_fn U) (hU2 : DifferentiableOn ℝ (deriv U_fn) U)
    (hODE : ∀ x ∈ U, deriv (deriv U_fn) x + 2 * W x * deriv U_fn x = 0)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    U_fn x = U_fn x₀ + deriv U_fn x₀ *
      ∫ u in x₀..x, Real.exp (-2 * antideriv x₀ W u) := by
  let V : ℝ → ℝ := deriv U_fn
  let g : ℝ → ℝ := fun t ↦ -2 * W t
  have hg : ContinuousOn g U := continuousOn_const.mul hW
  have hV : ∀ t ∈ U, HasDerivWithinAt V (g t * V t + 0) U t := fun t ht ↦ by
    have hd : HasDerivWithinAt V (deriv V t) U t :=
      (hU2.differentiableAt (hU.mem_nhds ht)).hasDerivAt.hasDerivWithinAt
    have heq := hODE t ht
    exact hd.congr_deriv (by dsimp only [V, g]; linarith)
  have hV_eq : ∀ t ∈ U, V t = ODE.forwardIntegratingFactor x₀ g 0 (V x₀) t :=
    ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt hUc.ordConnected hx₀ hg
      continuousOn_const rfl hV
  have hV_exp : ∀ t ∈ U, deriv U_fn t = V x₀ * Real.exp (-2 * antideriv x₀ W t) := fun t ht ↦ by
    rw [show deriv U_fn t = V t from rfl, hV_eq t ht, ODE.forwardIntegratingFactor_hom]
    congr 1
    rw [antideriv_apply, ← intervalIntegral.integral_const_mul]
  have hker_cont : ContinuousOn (fun u ↦ V x₀ * Real.exp (-2 * antideriv x₀ W u)) U :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (differentiableOn_antideriv hU hUc hW hx₀).continuousOn))
  let F : ℝ → ℝ := fun y ↦ U_fn y -
    (U_fn x₀ + antideriv x₀ (fun u ↦ V x₀ * Real.exp (-2 * antideriv x₀ W u)) y)
  have hF_deriv : ∀ y ∈ U, HasDerivWithinAt F 0 U y := fun y hy ↦ by
    have hd1 : HasDerivAt U_fn (deriv U_fn y) y :=
      (hU1.differentiableAt (hU.mem_nhds hy)).hasDerivAt
    have hd2 : HasDerivAt
        (fun z ↦ U_fn x₀ + antideriv x₀ (fun u ↦ V x₀ * Real.exp (-2 * antideriv x₀ W u)) z)
        (V x₀ * Real.exp (-2 * antideriv x₀ W y)) y :=
      (hasDerivAt_antideriv hU hUc hker_cont hx₀ hy).const_add (U_fn x₀)
    have hsub := (hd1.sub hd2).hasDerivWithinAt (s := U)
    exact hsub.congr_deriv (by rw [hV_exp y hy, sub_self])
  have hF_const : F x = F x₀ := by
    have h := hUc.norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv
      (C := 0) (fun _ _ ↦ norm_zero.le) hx₀ hx
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hFx₀ : F x₀ = 0 := by simp [F]
  rw [hFx₀] at hF_const
  have hU_eq : U_fn x = U_fn x₀ +
      ∫ u in x₀..x, V x₀ * Real.exp (-2 * antideriv x₀ W u) := by
    have := sub_eq_zero.mp hF_const
    simpa [F, antideriv_apply] using this
  rw [hU_eq, intervalIntegral.integral_const_mul]

/-- Explicit derivative formula for `D(x) = C₁ + C₂ * ∫ u in x₀..x, exp (-2 * Φ u)`. -/
theorem hasDerivAt_const_add_const_mul_integral {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {Φ : ℝ → ℝ} (hΦ_cont : ContinuousOn Φ U) (C₁ C₂ : ℝ) {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) :
    HasDerivAt (fun y ↦ C₁ + C₂ * antideriv x₀ (fun u ↦ Real.exp (-2 * Φ u)) y)
      (C₂ * Real.exp (-2 * Φ x)) x := by
  have hker : ContinuousOn (fun u ↦ Real.exp (-2 * Φ u)) U :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ_cont)
  exact ((hasDerivAt_antideriv hU hUc hker hx₀ hx).const_mul C₂).const_add C₁

end Papers.arxiv_1208_1243

end

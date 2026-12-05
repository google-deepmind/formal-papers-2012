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

public import Papers.arxiv_1208_1243.Basic
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Base Isospectral Deformations in Supersymmetric Quantum Mechanics

Formalization of Section 2 of `arXiv:1208.1243v1`: the generalized Riccati equation for the
multiplicative factor $F_0$, Euler–Bernoulli reciprocal linearization from a particular solution
$F_{00}$, the explicit integral solution $\hat{W}_0$ and its partner potential $\hat{V}_-$, the
$C_{01} \to \infty$ base limit, and the logarithmic-derivative reduction to the zero-energy
Schrödinger equation.

## Main declarations

* `Papers.arxiv_1208_1243.IsBaseRiccatiSolOn`: generalized Riccati equation for $F_0$.
* `Papers.arxiv_1208_1243.isBaseRiccatiSolOn_iff_isospectral`: equivalence between the
  generalized Riccati equation and isospectrality of $\hat{W}_0 = F_0 W$.
* `Papers.arxiv_1208_1243.IsBaseReciprocalLinearSolOn`,
  `Papers.arxiv_1208_1243.isBaseRiccatiSolOn_add_inv_iff`: Euler–Bernoulli linearization
  $F_0 = F_{00} + X_0^{-1}$.
* `Papers.arxiv_1208_1243.baseReciprocalExplicit`,
  `Papers.arxiv_1208_1243.isIsospectralOn_baseReciprocalExplicit`,
  `Papers.arxiv_1208_1243.tendsto_baseReciprocalExplicit_atTop`: explicit integral family
  $\hat{W}_0$, its isospectrality, and the $C_{01} \to \infty$ base limit.
* `Papers.arxiv_1208_1243.schrodingerSubstitution`,
  `Papers.arxiv_1208_1243.isBaseRiccatiSolOn_schrodingerSubstitution_iff`,
  `Papers.arxiv_1208_1243.identityEigenfunction`: second-order Schrödinger reduction and the
  exponential solution corresponding to $F_0 = 1$.
* `Papers.arxiv_1208_1243.minusPotential_baseReciprocalExplicit`: partner potential $\hat{V}_-$.

## Source correspondence

* `main.tex:63` (Eq. (4)): `IsBaseRiccatiSolOn`, `isBaseRiccatiSolOn_iff_isospectral`.
* `main.tex:67-71` (Eqs. (5)–(6)): `IsBaseReciprocalLinearSolOn`,
  `isBaseRiccatiSolOn_add_inv_iff`.
* `main.tex:75-78` (Eq. (7)): `baseReciprocalX0`, `baseReciprocalExplicit`,
  `isIsospectralOn_baseReciprocalExplicit`, `tendsto_baseReciprocalExplicit_atTop`.
* `main.tex:82-100` (Eqs. (8)–(12)): `schrodingerSubstitution`,
  `isBaseRiccatiSolOn_schrodingerSubstitution_iff`, `identityEigenfunction`,
  `minusPotential_baseReciprocalExplicit`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1208_1243

/-! ### Generalized Riccati Equation and Euler–Bernoulli Linearization -/

/-- Generalized Riccati equation for the multiplicative deformation factor $F_0$:
$F_0' + (\logDeriv W) F_0 + W F_0^2 = W + \logDeriv W$ on `U`. -/
def IsBaseRiccatiSolOn (W F₀ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ODE.IsRiccatiSolOn (fun x ↦ W x + logDeriv W x) (fun x ↦ -logDeriv W x) (fun x ↦ -W x) F₀ U

/-- Defining formula for `IsBaseRiccatiSolOn`. -/
theorem isBaseRiccatiSolOn_def (W F₀ : ℝ → ℝ) (U : Set ℝ) :
    IsBaseRiccatiSolOn W F₀ U =
      ODE.IsRiccatiSolOn (fun x ↦ W x + logDeriv W x) (fun x ↦ -logDeriv W x)
        (fun x ↦ -W x) F₀ U := by rfl

/-- Characterization of `IsBaseRiccatiSolOn`. -/
@[simp, grind =]
theorem isBaseRiccatiSolOn_iff {W F₀ : ℝ → ℝ} {U : Set ℝ} :
    IsBaseRiccatiSolOn W F₀ U ↔
      ODE.IsRiccatiSolOn (fun x ↦ W x + logDeriv W x) (fun x ↦ -logDeriv W x)
        (fun x ↦ -W x) F₀ U := by exact Iff.rfl

/-- Derivative form of `IsBaseRiccatiSolOn` on an open set `U`. -/
theorem isBaseRiccatiSolOn_iff_deriv {U : Set ℝ} (hU : IsOpen U) {W F₀ : ℝ → ℝ}
    (hF₀ : DifferentiableOn ℝ F₀ U) :
    IsBaseRiccatiSolOn W F₀ U ↔
      ∀ x ∈ U, deriv F₀ x + logDeriv W x * F₀ x + W x * F₀ x ^ 2 = W x + logDeriv W x := by
  rw [isBaseRiccatiSolOn_iff, ODE.isRiccatiSolOn_iff]
  constructor
  · intro h x hx
    have hd := (h x hx).hasDerivAt (hU.mem_nhds hx)
    linarith [hd.deriv]
  · intro h x hx
    have hd := (hF₀.differentiableAt (hU.mem_nhds hx)).hasDerivAt.hasDerivWithinAt (s := U)
    refine hd.congr_deriv ?_
    linarith [h x hx]

/-- Equivalence between the generalized Riccati equation for $F_0$ and isospectrality of
$\hat{W}_0 = F_0 W$ on an open set `U` where `W` is differentiable and nonvanishing. -/
theorem isBaseRiccatiSolOn_iff_isospectral {U : Set ℝ} (hU : IsOpen U) {W F₀ : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hF₀ : DifferentiableOn ℝ F₀ U) :
    IsBaseRiccatiSolOn W F₀ U ↔ IsIsospectralOn U W (multiplicativeDeform F₀ W) := by
  rw [isBaseRiccatiSolOn_iff_deriv hU hF₀, isIsospectralOn_iff]
  have hFW : DifferentiableOn ℝ (multiplicativeDeform F₀ W) U := by
    rw [multiplicativeDeform_def]
    intro x hx
    exact ((hF₀.differentiableAt (hU.mem_nhds hx)).mul
      (hW.differentiableAt (hU.mem_nhds hx))).differentiableWithinAt
  refine ⟨fun h ↦ ⟨hW, hFW, fun x hx ↦ ?_⟩, fun ⟨_, _, hEq⟩ x hx ↦ ?_⟩
  · have hWx := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hFx := (hF₀.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hProd : HasDerivAt (multiplicativeDeform F₀ W)
        (deriv F₀ x * W x + F₀ x * deriv W x) x := by
      rw [multiplicativeDeform_def]; exact hFx.mul hWx
    have hEq_at := h x hx
    have hne := hW_ne x hx
    simp only [plusPotential_apply, multiplicativeDeform_apply, logDeriv_apply] at hEq_at ⊢
    rw [hProd.deriv]
    have hmul : deriv F₀ x * W x + deriv W x * F₀ x + W x ^ 2 * F₀ x ^ 2 =
        W x ^ 2 + deriv W x := by
      have h1 : (deriv F₀ x + deriv W x / W x * F₀ x + W x * F₀ x ^ 2) * W x =
          (W x + deriv W x / W x) * W x := congrArg (· * W x) hEq_at
      field_simp [hne] at h1
      linarith
    linarith
  · have hWx := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hFx := (hF₀.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hProd : HasDerivAt (multiplicativeDeform F₀ W)
        (deriv F₀ x * W x + F₀ x * deriv W x) x := by
      rw [multiplicativeDeform_def]; exact hFx.mul hWx
    have hEq_at := hEq hx
    have hne := hW_ne x hx
    simp only [plusPotential_apply, multiplicativeDeform_apply] at hEq_at
    rw [hProd.deriv] at hEq_at
    rw [logDeriv_apply]
    field_simp [hne]
    linarith

/-- The identity deformation $F_0 \equiv 1$ always solves the generalized Riccati equation on `U`.
-/
theorem isBaseRiccatiSolOn_one (W : ℝ → ℝ) (U : Set ℝ) : IsBaseRiccatiSolOn W 1 U := by
  rw [isBaseRiccatiSolOn_iff, ODE.isRiccatiSolOn_iff]
  intro x _
  refine (hasDerivWithinAt_const x U (1 : ℝ)).congr_deriv ?_
  simp only [Pi.one_apply, mul_one, one_pow]
  ring

/-- First-order linear ODE for $X_0$ obtained from $F_0 = F_{00} + X_0^{-1}$:
$X_0'(x) = (\logDeriv W(x) + 2 F_{00}(x) W(x)) X_0(x) + W(x)$ within `U`. -/
def IsBaseReciprocalLinearSolOn (W F₀₀ X₀ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, HasDerivWithinAt X₀ ((logDeriv W x + 2 * F₀₀ x * W x) * X₀ x + W x) U x

/-- Defining formula for `IsBaseReciprocalLinearSolOn`. -/
theorem isBaseReciprocalLinearSolOn_def (W F₀₀ X₀ : ℝ → ℝ) (U : Set ℝ) :
    IsBaseReciprocalLinearSolOn W F₀₀ X₀ U =
      (∀ x ∈ U, HasDerivWithinAt X₀ ((logDeriv W x + 2 * F₀₀ x * W x) * X₀ x + W x) U x) := by rfl

/-- Characterization of `IsBaseReciprocalLinearSolOn`. -/
@[simp, grind =]
theorem isBaseReciprocalLinearSolOn_iff {W F₀₀ X₀ : ℝ → ℝ} {U : Set ℝ} :
    IsBaseReciprocalLinearSolOn W F₀₀ X₀ U ↔
      ∀ x ∈ U, HasDerivWithinAt X₀ ((logDeriv W x + 2 * F₀₀ x * W x) * X₀ x + W x) U x := by
  exact Iff.rfl

/-- Euler–Bernoulli reciprocal linearization equivalence: given a particular solution $F_{00}$ of
the generalized Riccati equation and a nonvanishing $X_0$ on `U`, $F_{00} + X_0^{-1}$ solves the
generalized Riccati equation on `U` if and only if $X_0$ solves the first-order linear equation. -/
theorem isBaseRiccatiSolOn_add_inv_iff {W F₀₀ X₀ : ℝ → ℝ} {U : Set ℝ}
    (hF₀₀ : IsBaseRiccatiSolOn W F₀₀ U) (hX₀ : ∀ x ∈ U, X₀ x ≠ 0) :
    IsBaseRiccatiSolOn W (fun x ↦ F₀₀ x + (X₀ x)⁻¹) U ↔
      IsBaseReciprocalLinearSolOn W F₀₀ X₀ U := by
  have hF₀₀' : ODE.IsRiccatiSolOn (fun x ↦ W x + logDeriv W x) (fun x ↦ -logDeriv W x)
      (fun x ↦ -W x) F₀₀ U := isBaseRiccatiSolOn_iff.mp hF₀₀
  rw [isBaseRiccatiSolOn_iff, ODE.isRiccatiSolOn_add_inv_iff hF₀₀' hX₀,
    isBaseReciprocalLinearSolOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have heq : -(-logDeriv W x + 2 * (-W x) * F₀₀ x) * X₀ x - (-W x) =
      (logDeriv W x + 2 * F₀₀ x * W x) * X₀ x + W x := by ring
  rw [heq]

/-! ### Explicit Integral Solution $\hat{W}_0$, $C_{01} \to \infty$ Limit, and $\hat{V}_-$ -/

/-- Integrating-factor denominator
$C_{01} + \int_{x_0}^x \exp(-2 \int_{x_0}^u \hat{W}_{00}(t)\,dt)\,du$. -/
def baseDenominator (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) : ℝ :=
  C₀₁ + antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) x

/-- Function-level defining formula for `baseDenominator`. -/
theorem baseDenominator_def (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ : ℝ) :
    baseDenominator W_hat₀₀ x₀ C₀₁ = fun x ↦
      C₀₁ + antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) x := by rfl

/-- Pointwise evaluation of `baseDenominator`. -/
@[simp, grind =]
theorem baseDenominator_apply (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) :
    baseDenominator W_hat₀₀ x₀ C₀₁ x =
      C₀₁ + antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) x := by rfl

/-- Explicit integral solution $X_0(x)$ to the linear equation associated to $F_{00}$ and $W$. -/
def baseReciprocalX0 (W F₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) : ℝ :=
  W x * Real.exp (2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x) *
    baseDenominator (multiplicativeDeform F₀₀ W) x₀ C₀₁ x

/-- Function-level defining formula for `baseReciprocalX0`. -/
theorem baseReciprocalX0_def (W F₀₀ : ℝ → ℝ) (x₀ C₀₁ : ℝ) :
    baseReciprocalX0 W F₀₀ x₀ C₀₁ = fun x ↦
      W x * Real.exp (2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x) *
        baseDenominator (multiplicativeDeform F₀₀ W) x₀ C₀₁ x := by rfl

/-- Pointwise evaluation of `baseReciprocalX0`. -/
@[simp, grind =]
theorem baseReciprocalX0_apply (W F₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) :
    baseReciprocalX0 W F₀₀ x₀ C₀₁ x =
      W x * Real.exp (2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x) *
        baseDenominator (multiplicativeDeform F₀₀ W) x₀ C₀₁ x := by rfl

/-- Explicit deformed superpotential
$\hat{W}_0(x) = \hat{W}_{00}(x) + \frac{\exp(-2\int_{x_0}^x \hat{W}_{00}(t)\,dt)}{D(x)}$. -/
def baseReciprocalExplicit (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) : ℝ :=
  W_hat₀₀ x + Real.exp (-2 * antideriv x₀ W_hat₀₀ x) / baseDenominator W_hat₀₀ x₀ C₀₁ x

/-- Function-level defining formula for `baseReciprocalExplicit`. -/
theorem baseReciprocalExplicit_def (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ : ℝ) :
    baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ = fun x ↦
      W_hat₀₀ x + Real.exp (-2 * antideriv x₀ W_hat₀₀ x) /
        baseDenominator W_hat₀₀ x₀ C₀₁ x := by rfl

/-- Pointwise evaluation of `baseReciprocalExplicit`. -/
@[simp, grind =]
theorem baseReciprocalExplicit_apply (W_hat₀₀ : ℝ → ℝ) (x₀ C₀₁ x : ℝ) :
    baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ x =
      W_hat₀₀ x + Real.exp (-2 * antideriv x₀ W_hat₀₀ x) /
        baseDenominator W_hat₀₀ x₀ C₀₁ x := by rfl

/-- `baseReciprocalX0` satisfies the linear ODE for $X_0$ on an open convex set `U`. -/
theorem isBaseReciprocalLinearSolOn_baseReciprocalX0 {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W F₀₀ : ℝ → ℝ} (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hF₀₀ : DifferentiableOn ℝ F₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C₀₁ : ℝ) :
    IsBaseReciprocalLinearSolOn W F₀₀ (baseReciprocalX0 W F₀₀ x₀ C₀₁) U := by
  intro x hx
  let W₀₀ := multiplicativeDeform F₀₀ W
  have hW₀₀_cont : ContinuousOn W₀₀ U := by
    dsimp only [W₀₀]; rw [multiplicativeDeform_def]
    exact hF₀₀.continuousOn.mul hW.continuousOn
  have hI_cont : ContinuousOn (antideriv x₀ W₀₀) U :=
    (differentiableOn_antideriv hU hUc hW₀₀_cont hx₀).continuousOn
  have hWx : HasDerivAt W (deriv W x) x := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hIx : HasDerivAt (antideriv x₀ W₀₀) (W₀₀ x) x :=
    hasDerivAt_antideriv hU hUc hW₀₀_cont hx₀ hx
  have hEx : HasDerivAt (fun y ↦ Real.exp (2 * antideriv x₀ W₀₀ y))
      (Real.exp (2 * antideriv x₀ W₀₀ x) * (2 * W₀₀ x)) x :=
    (hIx.const_mul 2).exp
  have hDx : HasDerivAt (baseDenominator W₀₀ x₀ C₀₁)
      (Real.exp (-2 * antideriv x₀ W₀₀ x)) x := by
    have hd := hasDerivAt_const_add_const_mul_integral hU hUc hI_cont C₀₁ 1 hx₀ hx
    have hfun : (fun y ↦
        C₀₁ + 1 * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W₀₀ u)) y) =
        baseDenominator W₀₀ x₀ C₀₁ := by
      ext y; simp [baseDenominator_apply]
    rw [hfun] at hd
    exact hd.congr_deriv (by ring)
  have hProd : HasDerivAt (baseReciprocalX0 W F₀₀ x₀ C₀₁)
      ((deriv W x * Real.exp (2 * antideriv x₀ W₀₀ x) +
          W x * (Real.exp (2 * antideriv x₀ W₀₀ x) * (2 * W₀₀ x))) *
        baseDenominator W₀₀ x₀ C₀₁ x +
      W x * Real.exp (2 * antideriv x₀ W₀₀ x) * Real.exp (-2 * antideriv x₀ W₀₀ x)) x := by
    have hP := (hWx.mul hEx).mul hDx
    have hfun : (fun y ↦ W y * Real.exp (2 * antideriv x₀ W₀₀ y) * baseDenominator W₀₀ x₀ C₀₁ y) =
        baseReciprocalX0 W F₀₀ x₀ C₀₁ := by
      ext y; simp [baseReciprocalX0_apply, W₀₀]
    exact hP.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrFun hfun y)
  have hne := hW_ne x hx
  have hexp_cancel :
      Real.exp (2 * antideriv x₀ W₀₀ x) * Real.exp (-2 * antideriv x₀ W₀₀ x) = 1 := by
    rw [← Real.exp_add, show (2 * antideriv x₀ W₀₀ x + -2 * antideriv x₀ W₀₀ x : ℝ) = 0 by ring,
      Real.exp_zero]
  refine hProd.hasDerivWithinAt.congr_deriv ?_
  simp only [baseReciprocalX0_apply, logDeriv_apply]
  rw [mul_assoc (W x), hexp_cancel, mul_one]
  simp only [W₀₀, multiplicativeDeform_apply]
  field_simp [hne]

/-- Algebraic equivalence $(F_{00}(x) + X_0(x)^{-1}) W(x) = \hat{W}_0(x)$. -/
theorem multiplicativeDeform_add_inv_baseReciprocalX0_eq {W F₀₀ : ℝ → ℝ} (x₀ C₀₁ x : ℝ)
    (hW : W x ≠ 0) (hD : baseDenominator (multiplicativeDeform F₀₀ W) x₀ C₀₁ x ≠ 0) :
    multiplicativeDeform (fun y ↦ F₀₀ y + (baseReciprocalX0 W F₀₀ x₀ C₀₁ y)⁻¹) W x =
      baseReciprocalExplicit (multiplicativeDeform F₀₀ W) x₀ C₀₁ x := by
  simp only [multiplicativeDeform_apply, baseReciprocalX0_apply, baseReciprocalExplicit_apply]
  have hexp : Real.exp (2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x) ≠ 0 := Real.exp_ne_zero _
  have hinv : (Real.exp (2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x))⁻¹ =
      Real.exp (-2 * antideriv x₀ (multiplicativeDeform F₀₀ W) x) := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [add_mul]
  congr 1
  field_simp [hW, hexp, hD]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Isospectrality of the explicit integral deformation $\hat{W}_0$ whenever $\hat{W}_{00}$ is
isospectral to $W$ and the denominator is nonvanishing on the open convex set `U`. -/
theorem isIsospectralOn_baseReciprocalExplicit {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W W_hat₀₀ : ℝ → ℝ} (hBase : IsIsospectralOn U W W_hat₀₀) {x₀ : ℝ} (hx₀ : x₀ ∈ U) (C₀₁ : ℝ)
    (hD_ne : ∀ x ∈ U, baseDenominator W_hat₀₀ x₀ C₀₁ x ≠ 0) :
    IsIsospectralOn U W (baseReciprocalExplicit W_hat₀₀ x₀ C₀₁) := by
  rcases isIsospectralOn_iff.mp hBase with ⟨hW, hW₀₀, hEq⟩
  have hΦ : ∀ x ∈ U, HasDerivAt (antideriv x₀ W_hat₀₀) (W_hat₀₀ x) x := fun x hx ↦
    hasDerivAt_antideriv hU hUc hW₀₀.continuousOn hx₀ hx
  have hI_cont : ContinuousOn (antideriv x₀ W_hat₀₀) U :=
    (differentiableOn_antideriv hU hUc hW₀₀.continuousOn hx₀).continuousOn
  have hD : ∀ x ∈ U, HasDerivAt (baseDenominator W_hat₀₀ x₀ C₀₁)
      (1 * Real.exp (-2 * antideriv x₀ W_hat₀₀ x)) x := fun x hx ↦ by
    have hd := hasDerivAt_const_add_const_mul_integral hU hUc hI_cont C₀₁ 1 hx₀ hx
    have hfun : (fun y ↦
        C₀₁ + 1 * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) y) =
        baseDenominator W_hat₀₀ x₀ C₀₁ := by
      ext y; simp [baseDenominator_apply]
    rw [hfun] at hd
    exact hd
  have hfun : baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ =
      fun y ↦ W_hat₀₀ y + 1 * Real.exp (-2 * antideriv x₀ W_hat₀₀ y) /
        baseDenominator W_hat₀₀ x₀ C₀₁ y := by
    ext y; simp [baseReciprocalExplicit_apply]
  rw [hfun, isIsospectralOn_iff]
  refine ⟨hW, differentiableOn_add_exp_div hU 1 hW₀₀ hΦ hD hD_ne, fun x hx ↦ ?_⟩
  rw [(plusPotential_add_exp_div hU 1 hW₀₀ hΦ hD hD_ne hx).1, hEq hx]

/-- Partner potential formula $\hat{V}_-(x)$ for the explicit base deformation $\hat{W}_0$. -/
theorem minusPotential_baseReciprocalExplicit {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W_hat₀₀ : ℝ → ℝ} (hW₀₀ : DifferentiableOn ℝ W_hat₀₀ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    (C₀₁ : ℝ) (hD_ne : ∀ x ∈ U, baseDenominator W_hat₀₀ x₀ C₀₁ x ≠ 0) {x : ℝ} (hx : x ∈ U) :
    let g := Real.exp (-2 * antideriv x₀ W_hat₀₀ x) / baseDenominator W_hat₀₀ x₀ C₀₁ x
    minusPotential (baseReciprocalExplicit W_hat₀₀ x₀ C₀₁) x =
      minusPotential W_hat₀₀ x + 4 * W_hat₀₀ x * g + 2 * g ^ 2 := by
  have hΦ : ∀ y ∈ U, HasDerivAt (antideriv x₀ W_hat₀₀) (W_hat₀₀ y) y := fun y hy ↦
    hasDerivAt_antideriv hU hUc hW₀₀.continuousOn hx₀ hy
  have hI_cont : ContinuousOn (antideriv x₀ W_hat₀₀) U :=
    (differentiableOn_antideriv hU hUc hW₀₀.continuousOn hx₀).continuousOn
  have hD : ∀ y ∈ U, HasDerivAt (baseDenominator W_hat₀₀ x₀ C₀₁)
      (1 * Real.exp (-2 * antideriv x₀ W_hat₀₀ y)) y := fun y hy ↦ by
    have hd := hasDerivAt_const_add_const_mul_integral hU hUc hI_cont C₀₁ 1 hx₀ hy
    have hfun : (fun y ↦
        C₀₁ + 1 * antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) y) =
        baseDenominator W_hat₀₀ x₀ C₀₁ := by
      ext y; simp [baseDenominator_apply]
    rw [hfun] at hd
    exact hd
  have hfun : baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ =
      fun y ↦ W_hat₀₀ y + 1 * Real.exp (-2 * antideriv x₀ W_hat₀₀ y) /
        baseDenominator W_hat₀₀ x₀ C₀₁ y := by
    ext y; simp [baseReciprocalExplicit_apply]
  rw [hfun]
  simpa using (plusPotential_add_exp_div hU 1 hW₀₀ hΦ hD hD_ne hx).2

/-- When $F_{00} = 1$ ($\hat{W}_{00} = W$), `baseReciprocalExplicit` reduces to an additive
deformation of $W$. -/
theorem baseReciprocalExplicit_eq_additiveDeform (W : ℝ → ℝ) (x₀ C₀₁ : ℝ) :
    baseReciprocalExplicit W x₀ C₀₁ =
      additiveDeform (fun x ↦
        Real.exp (-2 * antideriv x₀ W x) / baseDenominator W x₀ C₀₁ x) W := by
  ext x
  simp [baseReciprocalExplicit_apply, additiveDeform_apply]

/-- As the integration constant $C_{01} \to +\infty$, `baseReciprocalExplicit` converges pointwise
to the base deformation $\hat{W}_{00}$. -/
theorem tendsto_baseReciprocalExplicit_atTop (W_hat₀₀ : ℝ → ℝ) (x₀ x : ℝ) :
    Tendsto (fun C₀₁ ↦ baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ x) atTop (𝓝 (W_hat₀₀ x)) := by
  let a := Real.exp (-2 * antideriv x₀ W_hat₀₀ x)
  let b := antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) x
  have hden : Tendsto (fun C₀₁ : ℝ ↦ C₀₁ + b) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun C₀₁ : ℝ ↦ a / (C₀₁ + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa [baseReciprocalExplicit_apply, baseDenominator_apply, a, b] using
    (tendsto_const_nhds (x := W_hat₀₀ x)).add hdiv

/-- As $C_{01} \to -\infty$, `baseReciprocalExplicit` also converges pointwise to $\hat{W}_{00}$. -/
theorem tendsto_baseReciprocalExplicit_atBot (W_hat₀₀ : ℝ → ℝ) (x₀ x : ℝ) :
    Tendsto (fun C₀₁ ↦ baseReciprocalExplicit W_hat₀₀ x₀ C₀₁ x) atBot (𝓝 (W_hat₀₀ x)) := by
  let a := Real.exp (-2 * antideriv x₀ W_hat₀₀ x)
  let b := antideriv x₀ (fun u ↦ Real.exp (-2 * antideriv x₀ W_hat₀₀ u)) x
  have hden : Tendsto (fun C₀₁ : ℝ ↦ C₀₁ + b) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  have hdiv : Tendsto (fun C₀₁ : ℝ ↦ a / (C₀₁ + b)) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := a)).mul (tendsto_inv_atBot_zero.comp hden)
  simpa [baseReciprocalExplicit_apply, baseDenominator_apply, a, b] using
    (tendsto_const_nhds (x := W_hat₀₀ x)).add hdiv

/-! ### Second-Order Linear Schrödinger Reduction -/

/-- Substitution $F_0(x) = W(x)^{-1} \logDeriv U_0(x)$ relating the generalized Riccati equation
to the zero-energy Schrödinger equation. -/
def schrodingerSubstitution (W U₀ : ℝ → ℝ) (x : ℝ) : ℝ := (W x)⁻¹ * logDeriv U₀ x

/-- Function-level defining formula for `schrodingerSubstitution`. -/
theorem schrodingerSubstitution_def (W U₀ : ℝ → ℝ) :
    schrodingerSubstitution W U₀ = fun x ↦ (W x)⁻¹ * logDeriv U₀ x := by rfl

/-- Pointwise evaluation of `schrodingerSubstitution`. -/
@[simp, grind =]
theorem schrodingerSubstitution_apply (W U₀ : ℝ → ℝ) (x : ℝ) :
    schrodingerSubstitution W U₀ x = (W x)⁻¹ * logDeriv U₀ x := by rfl

/-- Cancellation $F_0(x) W(x) = \logDeriv U_0(x)$ whenever $W(x) \neq 0$. -/
theorem multiplicativeDeform_schrodingerSubstitution_eq {W U₀ : ℝ → ℝ} {x : ℝ} (hW : W x ≠ 0) :
    multiplicativeDeform (schrodingerSubstitution W U₀) W x = logDeriv U₀ x := by
  simp only [multiplicativeDeform_apply, schrodingerSubstitution_apply]
  field_simp [hW]

/-- Equivalence between `IsIsospectralOn U W (logDeriv U₀)` and the zero-energy Schrödinger
equation $-U_0'' + V_+ U_0 = 0$ on an open set `U` where $U_0$ is twice differentiable and
nonvanishing. -/
theorem isIsospectralOn_logDeriv_iff {U : Set ℝ} (hU : IsOpen U) {W U₀ : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U)
    (hU₀ : DifferentiableOn ℝ U₀ U) (hU₀2 : DifferentiableOn ℝ (deriv U₀) U)
    (hU₀_ne : ∀ x ∈ U, U₀ x ≠ 0) :
    IsIsospectralOn U W (logDeriv U₀) ↔
      ∀ x ∈ U, ODE.schrodingerOp (plusPotential W) U₀ x = 0 := by
  rw [isIsospectralOn_iff]
  have hL : DifferentiableOn ℝ (logDeriv U₀) U := differentiableOn_logDeriv hU hU₀ hU₀2 hU₀_ne
  refine ⟨fun ⟨_, _, hEq⟩ x hx ↦ ?_, fun hODE ↦ ⟨hW, hL, fun x hx ↦ ?_⟩⟩
  · exact (plusPotential_logDeriv_eq_iff_schrodingerOp
      (hU₀.differentiableAt (hU.mem_nhds hx))
      (hU₀2.differentiableAt (hU.mem_nhds hx)) (hU₀_ne x hx)).mp (hEq hx)
  · exact (plusPotential_logDeriv_eq_iff_schrodingerOp
      (hU₀.differentiableAt (hU.mem_nhds hx))
      (hU₀2.differentiableAt (hU.mem_nhds hx)) (hU₀_ne x hx)).mpr (hODE x hx)

/-- Equivalence between `IsBaseRiccatiSolOn W (schrodingerSubstitution W U₀) U` and the linear
zero-energy Schrödinger equation $-U_0'' + V_+ U_0 = 0$ on `U`. -/
theorem isBaseRiccatiSolOn_schrodingerSubstitution_iff {U : Set ℝ} (hU : IsOpen U) {W U₀ : ℝ → ℝ}
    (hW : DifferentiableOn ℝ W U) (hW_ne : ∀ x ∈ U, W x ≠ 0)
    (hU₀ : DifferentiableOn ℝ U₀ U) (hU₀2 : DifferentiableOn ℝ (deriv U₀) U)
    (hU₀_ne : ∀ x ∈ U, U₀ x ≠ 0) :
    IsBaseRiccatiSolOn W (schrodingerSubstitution W U₀) U ↔
      ∀ x ∈ U, ODE.schrodingerOp (plusPotential W) U₀ x = 0 := by
  have hF : DifferentiableOn ℝ (schrodingerSubstitution W U₀) U := by
    rw [schrodingerSubstitution_def]
    have hL := differentiableOn_logDeriv hU hU₀ hU₀2 hU₀_ne
    intro x hx
    exact ((hW.differentiableAt (hU.mem_nhds hx)).inv (hW_ne x hx) |>.mul
      (hL.differentiableAt (hU.mem_nhds hx))).differentiableWithinAt
  rw [isBaseRiccatiSolOn_iff_isospectral hU hW hW_ne hF]
  have hEqOn : EqOn (multiplicativeDeform (schrodingerSubstitution W U₀) W) (logDeriv U₀) U :=
    fun x hx ↦ multiplicativeDeform_schrodingerSubstitution_eq (hW_ne x hx)
  have hIso : IsIsospectralOn U W (multiplicativeDeform (schrodingerSubstitution W U₀) W) ↔
      IsIsospectralOn U W (logDeriv U₀) := by
    have hL := differentiableOn_logDeriv hU hU₀ hU₀2 hU₀_ne
    have hM : DifferentiableOn ℝ (multiplicativeDeform (schrodingerSubstitution W U₀) W) U := by
      rw [multiplicativeDeform_def]; exact hF.mul hW
    simp only [isIsospectralOn_iff]
    constructor
    · rintro ⟨_, _, hEq⟩
      refine ⟨hW, hL, fun x hx ↦ ?_⟩
      rw [← plusPotential_congr_open hU hEqOn hx]
      exact hEq hx
    · rintro ⟨_, _, hEq⟩
      refine ⟨hW, hM, fun x hx ↦ ?_⟩
      rw [plusPotential_congr_open hU hEqOn hx]
      exact hEq hx
  exact hIso.trans (isIsospectralOn_logDeriv_iff hU hW hU₀ hU₀2 hU₀_ne)

/-- Exponential eigenfunction $U_0(x) = C \exp(\int_{x_0}^x W(t)\,dt)$ generating the identity
deformation $F_0 = 1$. -/
def identityEigenfunction (W : ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  C * Real.exp (antideriv x₀ W x)

/-- Function-level defining formula for `identityEigenfunction`. -/
theorem identityEigenfunction_def (W : ℝ → ℝ) (x₀ C : ℝ) :
    identityEigenfunction W x₀ C = fun x ↦ C * Real.exp (antideriv x₀ W x) := by rfl

/-- Pointwise evaluation of `identityEigenfunction`. -/
@[simp, grind =]
theorem identityEigenfunction_apply (W : ℝ → ℝ) (x₀ C x : ℝ) :
    identityEigenfunction W x₀ C x = C * Real.exp (antideriv x₀ W x) := by rfl

/-- Properties of `identityEigenfunction`: it is nonvanishing for $C \neq 0$, solves the
zero-energy Schrödinger equation $-U_0'' + V_+ U_0 = 0$, has $\logDeriv U_0 = W$, and induces
$F_0 = 1$. -/
theorem identityEigenfunction_properties {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {W : ℝ → ℝ} (hW : DifferentiableOn ℝ W U) {x₀ C : ℝ} (hx₀ : x₀ ∈ U) (hC : C ≠ 0) :
    (∀ x ∈ U, identityEigenfunction W x₀ C x ≠ 0) ∧
      (∀ x ∈ U, ODE.schrodingerOp (plusPotential W) (identityEigenfunction W x₀ C) x = 0) ∧
      (∀ x ∈ U, logDeriv (identityEigenfunction W x₀ C) x = W x) ∧
      (∀ x ∈ U, W x ≠ 0 → schrodingerSubstitution W (identityEigenfunction W x₀ C) x = 1) := by
  have hne : ∀ x ∈ U, identityEigenfunction W x₀ C x ≠ 0 := fun x _ ↦
    mul_ne_zero hC (Real.exp_ne_zero _)
  have hD1 : ∀ x ∈ U, HasDerivAt (identityEigenfunction W x₀ C)
      (W x * identityEigenfunction W x₀ C x) x := fun x hx ↦ by
    have hI := hasDerivAt_antideriv hU hUc hW.continuousOn hx₀ hx
    have he := hI.exp.const_mul C
    refine he.congr_deriv ?_
    simp only [identityEigenfunction_apply]
    ring
  have hD2 : ∀ x ∈ U, HasDerivAt (deriv (identityEigenfunction W x₀ C))
      ((deriv W x + W x ^ 2) * identityEigenfunction W x₀ C x) x := fun x hx ↦ by
    have hWx := (hW.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hUx := hD1 x hx
    have hmul := (hWx.mul hUx).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (hD1 y hy).deriv)
    refine hmul.congr_deriv ?_
    ring
  refine ⟨hne, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx hWx ↦ ?_⟩
  · simp only [ODE.schrodingerOp_apply, plusPotential_apply, (hD2 x hx).deriv]
    ring
  · rw [logDeriv_apply, (hD1 x hx).deriv]
    field_simp [hne x hx]
  · rw [schrodingerSubstitution_apply, logDeriv_apply, (hD1 x hx).deriv]
    field_simp [hne x hx, hWx]

end Papers.arxiv_1208_1243

end

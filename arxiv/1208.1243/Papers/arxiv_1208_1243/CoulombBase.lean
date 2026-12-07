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

public import Papers.arxiv_1208_1243.SumChain
public import PaperLib.Analysis.SpecialFunctions.Whittaker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coulomb Superpotential, Whittaker Solutions, and General First-Step Deformation

Formalization of the first part of Section 5 of `arXiv:1208.1243v1` (Eqs. (43)–(48)): the
Coulomb superpotential and partner potentials, the general Whittaker zero-energy Schrödinger
solutions and induced base Riccati solutions (including nonzero Wronskian, linear independence,
and spanning of all $C^2$ solutions on $(0, \infty)$), the exponential identity eigenfunction, and
the general $(q, l)$ first-step Coulomb deformation $\hat{W}_{10}$.

## Main declarations

* `Papers.arxiv_1208_1243.coulombW`, `Papers.arxiv_1208_1243.coulombVPlus`,
  `Papers.arxiv_1208_1243.coulombVMinus`, `Papers.arxiv_1208_1243.plusPotential_coulombW`,
  `Papers.arxiv_1208_1243.minusPotential_coulombW`: Coulomb superpotential and partner
  potentials.
* `Papers.arxiv_1208_1243.coulombWhittakerSol`,
  `Papers.arxiv_1208_1243.schrodingerOp_coulombWhittakerSol`,
  `Papers.arxiv_1208_1243.wronskian_coulombWhittakerSol_neg`,
  `Papers.arxiv_1208_1243.coulombWhittakerSol_eq_zero_on_iff`,
  `Papers.arxiv_1208_1243.existsUnique_coulombWhittakerSol_of_schrodingerOp`,
  `Papers.arxiv_1208_1243.isBaseRiccatiSolOn_coulombWhittakerSol`,
  `Papers.arxiv_1208_1243.coulombIdentityEigenfunction`: general Whittaker solution to the
  zero-energy Schrödinger equation, linear independence and completeness on `(0, ∞)`, induced
  Riccati solution, and special exponential solution.
* `Papers.arxiv_1208_1243.coulombA`, `Papers.arxiv_1208_1243.coulombB`,
  `Papers.arxiv_1208_1243.coulombP1`, `Papers.arxiv_1208_1243.coulombW10`,
  `Papers.arxiv_1208_1243.coulombW10_eq_sumChainW`,
  `Papers.arxiv_1208_1243.isIsospectralOn_coulombW10`: general $(q, l)$ first-step Coulomb
  deformation.

## Source correspondence

* `main.tex:295-298` (Eqs. (43)–(44)): `coulombW`, `coulombVPlus`, `coulombVMinus`,
  `plusPotential_coulombW`, `minusPotential_coulombW`.
* `main.tex:300-306` (Eqs. (45)–(46)): `coulombWhittakerSol`,
  `schrodingerOp_coulombWhittakerSol`, `wronskian_coulombWhittakerSol_neg`,
  `coulombWhittakerSol_eq_zero_on_iff`, `existsUnique_coulombWhittakerSol_of_schrodingerOp`,
  `isBaseRiccatiSolOn_coulombWhittakerSol`,
  `coulombIdentityEigenfunction`, `coulombIdentityEigenfunction_properties`.
* `main.tex:307-314` (Eqs. (47)–(48)): `coulombA`, `coulombB`, `coulombP1`, `coulombW10`,
  `coulombW10_eq_sumChainW`, `isIsospectralOn_coulombW10`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_1208_1243

/-! ### Coulomb Superpotential, Partner Potentials, and Whittaker Eigenfunctions -/

/-- Coulomb superpotential $W(x) = \frac{q^2}{2 (l + 1)} - \frac{l + 1}{x}$. -/
def coulombW (q l x : ℝ) : ℝ := q ^ 2 / (2 * (l + 1)) - (l + 1) / x

/-- Function-level defining formula for `coulombW`. -/
theorem coulombW_def (q l : ℝ) :
    coulombW q l = fun x ↦ q ^ 2 / (2 * (l + 1)) - (l + 1) / x := by rfl

/-- Pointwise evaluation of `coulombW`. -/
@[simp, grind =]
theorem coulombW_apply (q l x : ℝ) :
    coulombW q l x = q ^ 2 / (2 * (l + 1)) - (l + 1) / x := by rfl

/-- Coulomb plus partner potential
$V_+(x) = \frac{1}{4}\left(\frac{q^2}{l + 1}\right)^2 - \frac{q^2}{x} +
\frac{(l + 1)(l + 2)}{x^2}$. -/
def coulombVPlus (q l x : ℝ) : ℝ :=
  1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + (l + 1) * (l + 2) / x ^ 2

/-- Function-level defining formula for `coulombVPlus`. -/
theorem coulombVPlus_def (q l : ℝ) :
    coulombVPlus q l = fun x ↦
      1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + (l + 1) * (l + 2) / x ^ 2 := by rfl

/-- Pointwise evaluation of `coulombVPlus`. -/
@[simp, grind =]
theorem coulombVPlus_apply (q l x : ℝ) :
    coulombVPlus q l x =
      1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + (l + 1) * (l + 2) / x ^ 2 := by rfl

/-- Coulomb minus partner potential
$V_-(x) = \frac{1}{4}\left(\frac{q^2}{l + 1}\right)^2 - \frac{q^2}{x} +
\frac{l (l + 1)}{x^2}$. -/
def coulombVMinus (q l x : ℝ) : ℝ :=
  1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + l * (l + 1) / x ^ 2

/-- Function-level defining formula for `coulombVMinus`. -/
theorem coulombVMinus_def (q l : ℝ) :
    coulombVMinus q l = fun x ↦
      1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + l * (l + 1) / x ^ 2 := by rfl

/-- Pointwise evaluation of `coulombVMinus`. -/
@[simp, grind =]
theorem coulombVMinus_apply (q l x : ℝ) :
    coulombVMinus q l x =
      1 / 4 * (q ^ 2 / (l + 1)) ^ 2 - q ^ 2 / x + l * (l + 1) / x ^ 2 := by rfl

/-- Derivative of `coulombW q l` at any `x ≠ 0`. -/
theorem hasDerivAt_coulombW (q l : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (coulombW q l) ((l + 1) / x ^ 2) x := by
  have hd : HasDerivAt (fun y ↦ q ^ 2 / (2 * (l + 1)) - (l + 1) * y⁻¹)
      (0 - (l + 1) * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_const x _).fun_sub ((hasDerivAt_inv hx).const_mul (l + 1))
  have hfun : (fun y ↦ q ^ 2 / (2 * (l + 1)) - (l + 1) * y⁻¹) = coulombW q l := by
    ext y; simp [coulombW_apply, div_eq_mul_inv]
  rw [hfun] at hd
  exact hd.congr_deriv (by field_simp [hx]; ring)

/-- Differentiability of `coulombW q l` on any set `U` not containing `0`. -/
theorem differentiableOn_coulombW (q l : ℝ) {U : Set ℝ} (hU : ∀ x ∈ U, x ≠ 0) :
    DifferentiableOn ℝ (coulombW q l) U := fun x hx ↦
  (hasDerivAt_coulombW q l (hU x hx)).differentiableAt.differentiableWithinAt

/-- Evaluation of `plusPotential (coulombW q l) x` when `l + 1 ≠ 0` and `x ≠ 0`. -/
theorem plusPotential_coulombW {q l x : ℝ} (hl : l + 1 ≠ 0) (hx : x ≠ 0) :
    plusPotential (coulombW q l) x = coulombVPlus q l x := by
  rw [plusPotential_apply, (hasDerivAt_coulombW q l hx).deriv, coulombW_apply, coulombVPlus_apply]
  field_simp [hl, hx]
  ring

/-- Evaluation of `minusPotential (coulombW q l) x` when `l + 1 ≠ 0` and `x ≠ 0`. -/
theorem minusPotential_coulombW {q l x : ℝ} (hl : l + 1 ≠ 0) (hx : x ≠ 0) :
    minusPotential (coulombW q l) x = coulombVMinus q l x := by
  rw [minusPotential_apply, (hasDerivAt_coulombW q l hx).deriv, coulombW_apply,
    coulombVMinus_apply]
  field_simp [hl, hx]
  ring

/-- Specialization of `coulombVMinus` at `q = 1, l = 0`. -/
theorem coulombVMinus_sState (x : ℝ) : coulombVMinus 1 0 x = 1 / 4 - 1 / x := by
  norm_num [coulombVMinus_apply]

/-- General Whittaker solution to the Coulomb zero-energy Schrödinger equation:
$U_0(x) = C_1 M_{l + 1, l + 3/2}(q^2 x / (l + 1)) + C_2 W_{l + 1, l + 3/2}(q^2 x / (l + 1))$. -/
def coulombWhittakerSol (q l C₁ C₂ x : ℝ) : ℝ :=
  C₁ * Real.whittakerM (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1)) +
    C₂ * Real.whittakerW (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1))

/-- Function-level defining formula for `coulombWhittakerSol`. -/
theorem coulombWhittakerSol_def (q l C₁ C₂ : ℝ) :
    coulombWhittakerSol q l C₁ C₂ = fun x ↦
      C₁ * Real.whittakerM (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1)) +
        C₂ * Real.whittakerW (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1)) := by rfl

/-- Pointwise evaluation of `coulombWhittakerSol`. -/
@[simp, grind =]
theorem coulombWhittakerSol_apply (q l C₁ C₂ x : ℝ) :
    coulombWhittakerSol q l C₁ C₂ x =
      C₁ * Real.whittakerM (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1)) +
        C₂ * Real.whittakerW (l + 1) (l + 3 / 2) (q ^ 2 * x / (l + 1)) := by rfl

private lemma coulomb_pole_free {l : ℝ} (hl : -1 < l) (n : ℕ) :
    1 + 2 * (l + 3 / 2) + n ≠ 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma differentiableAt_deriv_whittakerM_real (κ : ℝ) {μ : ℝ}
    (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (deriv (Real.whittakerM κ μ)) z := by
  have hev : deriv (Real.whittakerM κ μ) =ᶠ[𝓝 z] fun y ↦
      (1 / 2 - κ / y) * Real.whittakerM κ μ y +
        ((1 / 2 + κ + μ) / y) * Real.whittakerM (κ + 1) μ y := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
    exact Real.deriv_whittakerM κ hμ hy
  have hz0 : z ≠ 0 := hz.ne'
  have hdiff : DifferentiableAt ℝ (fun y ↦
      (1 / 2 - κ / y) * Real.whittakerM κ μ y +
        ((1 / 2 + κ + μ) / y) * Real.whittakerM (κ + 1) μ y) z := by
    refine (((differentiableAt_const _).sub ((differentiableAt_const _).div
      differentiableAt_id hz0)).mul (Real.hasDerivAt_whittakerM κ hμ hz).differentiableAt).add
      ((((differentiableAt_const _).div differentiableAt_id hz0)).mul
        (Real.hasDerivAt_whittakerM (κ + 1) hμ hz).differentiableAt)
  exact hdiff.congr_of_eventuallyEq hev

private lemma differentiableAt_deriv_whittakerW_real (κ μ : ℝ) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ (deriv (Real.whittakerW κ μ)) z := by
  have hev : deriv (Real.whittakerW κ μ) =ᶠ[𝓝 z] fun y ↦
      (1 / 2 - κ / y) * Real.whittakerW κ μ y - (1 / y) * Real.whittakerW (κ + 1) μ y := by
    filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
    exact Real.deriv_whittakerW κ μ hy
  have hz0 : z ≠ 0 := hz.ne'
  have hdiff : DifferentiableAt ℝ (fun y ↦
      (1 / 2 - κ / y) * Real.whittakerW κ μ y -
        (1 / y) * Real.whittakerW (κ + 1) μ y) z := by
    refine (((differentiableAt_const _).sub ((differentiableAt_const _).div
      differentiableAt_id hz0)).mul (Real.hasDerivAt_whittakerW κ μ hz).differentiableAt).sub
      ((((differentiableAt_const _).div differentiableAt_id hz0)).mul
        (Real.hasDerivAt_whittakerW (κ + 1) μ hz).differentiableAt)
  exact hdiff.congr_of_eventuallyEq hev

private lemma deriv_deriv_comp_mul {f : ℝ → ℝ} {α x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hf1 : ∀ z > 0, DifferentiableAt ℝ f z) (hf2 : DifferentiableAt ℝ (deriv f) (α * x)) :
    HasDerivAt (fun y ↦ f (α * y)) (α * deriv f (α * x)) x ∧
      HasDerivAt (deriv (fun y ↦ f (α * y))) (α ^ 2 * deriv (deriv f) (α * x)) x := by
  have hD1 : ∀ y > 0, HasDerivAt (fun t ↦ f (α * t)) (α * deriv f (α * y)) y := fun y hy ↦ by
    have hc := (hf1 (α * y) (mul_pos hα hy)).hasDerivAt.comp y
      ((hasDerivAt_id' y).const_mul α)
    exact hc.congr_deriv (by ring)
  have hev : deriv (fun t ↦ f (α * t)) =ᶠ[𝓝 x] fun t ↦ α * deriv f (α * t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hD1 y hy).deriv
  have hd2 : HasDerivAt (fun t ↦ α * deriv f (α * t))
      (α * (deriv (deriv f) (α * x) * α)) x :=
    ((hf2.hasDerivAt.comp x ((hasDerivAt_id' x).const_mul α)).congr_deriv
      (by ring)).const_mul α
  exact ⟨hD1 x hx, (hd2.congr_of_eventuallyEq hev).congr_deriv (by ring)⟩

private lemma coulombVPlus_eq_whittaker_coeff {q l x : ℝ} (hq : q ≠ 0) (hl : l + 1 ≠ 0)
    (hx : x ≠ 0) :
    let α := q ^ 2 / (l + 1)
    coulombVPlus q l x =
      -(α ^ 2 * (-1 / 4 + (l + 1) / (α * x) + (1 / 4 - (l + 3 / 2) ^ 2) / (α * x) ^ 2)) := by
  dsimp only
  rw [coulombVPlus_apply]
  field_simp [hq, hl, hx]
  ring

/-- On `(0, ∞)`, `coulombWhittakerSol q l C₁ C₂` is $C^2$-differentiable and solves the
zero-energy Schrödinger equation `-U₀'' + V_+ U₀ = 0` for all `q ≠ 0`, `-1 < l`, and constants
`C₁, C₂ : ℝ`. -/
theorem schrodingerOp_coulombWhittakerSol {q l : ℝ} (hq : q ≠ 0) (hl : -1 < l) (C₁ C₂ : ℝ) :
    DifferentiableOn ℝ (coulombWhittakerSol q l C₁ C₂) (Ioi 0) ∧
      DifferentiableOn ℝ (deriv (coulombWhittakerSol q l C₁ C₂)) (Ioi 0) ∧
      ∀ x ∈ Ioi (0 : ℝ),
        ODE.schrodingerOp (plusPotential (coulombW q l)) (coulombWhittakerSol q l C₁ C₂) x = 0 := by
  let α : ℝ := q ^ 2 / (l + 1)
  have hl1 : l + 1 ≠ 0 := by linarith
  have hα : 0 < α := div_pos (sq_pos_of_ne_zero hq) (by linarith)
  have hμ := coulomb_pole_free hl
  let gM : ℝ → ℝ := fun y ↦ Real.whittakerM (l + 1) (l + 3 / 2) (α * y)
  let gW : ℝ → ℝ := fun y ↦ Real.whittakerW (l + 1) (l + 3 / 2) (α * y)
  have hgM : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt gM (α * deriv (Real.whittakerM (l + 1) (l + 3 / 2)) (α * x)) x ∧
      HasDerivAt (deriv gM)
        (α ^ 2 * deriv (deriv (Real.whittakerM (l + 1) (l + 3 / 2))) (α * x)) x :=
    fun x hx ↦ deriv_deriv_comp_mul hα hx
      (fun z hz ↦ (Real.hasDerivAt_whittakerM (l + 1) hμ hz).differentiableAt)
      (differentiableAt_deriv_whittakerM_real (l + 1) hμ (mul_pos hα hx))
  have hgW : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt gW (α * deriv (Real.whittakerW (l + 1) (l + 3 / 2)) (α * x)) x ∧
      HasDerivAt (deriv gW)
        (α ^ 2 * deriv (deriv (Real.whittakerW (l + 1) (l + 3 / 2))) (α * x)) x :=
    fun x hx ↦ deriv_deriv_comp_mul hα hx
      (fun z hz ↦ (Real.hasDerivAt_whittakerW (l + 1) (l + 3 / 2) hz).differentiableAt)
      (differentiableAt_deriv_whittakerW_real (l + 1) (l + 3 / 2) (mul_pos hα hx))
  have hsol_eq : coulombWhittakerSol q l C₁ C₂ = fun y ↦ C₁ * gM y + C₂ * gW y := by
    ext y; simp [coulombWhittakerSol_apply, gM, gW, α, div_eq_mul_inv]; ring_nf
  have hD1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (coulombWhittakerSol q l C₁ C₂)
      (C₁ * (α * deriv (Real.whittakerM (l + 1) (l + 3 / 2)) (α * x)) +
        C₂ * (α * deriv (Real.whittakerW (l + 1) (l + 3 / 2)) (α * x))) x := fun x hx ↦ by
    rw [hsol_eq]
    exact ((hgM x hx).1.const_mul C₁).fun_add ((hgW x hx).1.const_mul C₂)
  have hD2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (deriv (coulombWhittakerSol q l C₁ C₂))
      (C₁ * (α ^ 2 * deriv (deriv (Real.whittakerM (l + 1) (l + 3 / 2))) (α * x)) +
        C₂ * (α ^ 2 * deriv (deriv (Real.whittakerW (l + 1) (l + 3 / 2))) (α * x))) x :=
    fun x hx ↦ by
    have hev : deriv (coulombWhittakerSol q l C₁ C₂) =ᶠ[𝓝 x]
        fun y ↦ C₁ * deriv gM y + C₂ * deriv gW y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [(hD1 y hy).deriv, (hgM y hy).1.deriv, (hgW y hy).1.deriv]
    exact (((hgM x hx).2.const_mul C₁).fun_add ((hgW x hx).2.const_mul C₂)).congr_of_eventuallyEq
      hev
  refine ⟨fun x hx ↦ (hD1 x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ (hD2 x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hodeM := Real.whittakerM_ode (l + 1) hμ (mul_pos hα hx)
  have hodeW := Real.whittakerW_ode (l + 1) (l + 3 / 2) (mul_pos hα hx)
  have hVp := coulombVPlus_eq_whittaker_coeff hq hl1 hx0
  dsimp only at hVp
  rw [ODE.schrodingerOp_apply, (hD2 x hx).deriv, plusPotential_coulombW hl1 hx0, hVp,
    coulombWhittakerSol_apply]
  have hαx_eq : q ^ 2 * x / (l + 1) = α * x := by simp only [α]; ring
  rw [hαx_eq]
  linear_combination -(C₁ * α ^ 2 * hodeM) - C₂ * α ^ 2 * hodeW

private lemma real_whittaker_wronskian_coulomb {l z : ℝ} (hl : -1 < l) (hz : 0 < z) :
    Real.whittakerM (l + 1) (l + 3 / 2) z * deriv (Real.whittakerW (l + 1) (l + 3 / 2)) z -
        deriv (Real.whittakerM (l + 1) (l + 3 / 2)) z * Real.whittakerW (l + 1) (l + 3 / 2) z =
      -Real.Gamma (2 * l + 4) := by
  have hμ := coulomb_pole_free hl
  have hμc : ∀ n : ℕ, 1 + 2 * (((l + 3 / 2 : ℝ) : ℂ)) + n ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.natCast_re, Complex.zero_re] at hr
    exact hμ n (by simpa using hr)
  have ha : 0 < ((((l + 3 / 2 : ℝ) : ℂ)) - (((l + 1 : ℝ) : ℂ)) + 1 / 2).re := by
    simp; norm_num
  have hz_re : 0 < (z : ℂ).re := by simpa using hz
  have hslit : (z : ℂ) ∈ Complex.slitPlane := Or.inl hz_re
  have hcw := Complex.wronskian_whittakerM_whittakerW ha hμc hz_re
  rw [show 1 + 2 * (((l + 3 / 2 : ℝ) : ℂ)) = ((2 * l + 4 : ℝ) : ℂ) by push_cast; ring,
    show (((l + 3 / 2 : ℝ) : ℂ)) - (((l + 1 : ℝ) : ℂ)) + 1 / 2 = (1 : ℂ) by push_cast; ring,
    Complex.Gamma_one, div_one, Complex.Gamma_ofReal] at hcw
  rw [← Complex.ofReal_inj]
  push_cast
  rw [Real.deriv_whittakerM (l + 1) hμ hz, Real.deriv_whittakerW (l + 1) (l + 3 / 2) hz]
  push_cast
  rw [Real.ofReal_whittakerM (l + 1) (l + 3 / 2) hz,
    Real.ofReal_whittakerM (l + 1 + 1) (l + 3 / 2) hz,
    Real.ofReal_whittakerW (l + 1) (l + 3 / 2) hz,
    Real.ofReal_whittakerW (l + 1 + 1) (l + 3 / 2) hz]
  rw [Complex.deriv_whittakerM ((l + 1 : ℝ) : ℂ) hμc hslit,
    Complex.deriv_whittakerW ((l + 1 : ℝ) : ℂ) ((l + 3 / 2 : ℝ) : ℂ) hz_re] at hcw
  push_cast at hcw ⊢
  exact hcw

/-- For `q ≠ 0` and `-1 < l`, the Whittaker basis solutions `coulombWhittakerSol q l 1 0` and
`coulombWhittakerSol q l 0 1` have strictly negative (hence nonvanishing) Wronskian everywhere on
`(0, ∞)`. -/
theorem wronskian_coulombWhittakerSol_neg {q l : ℝ} (hq : q ≠ 0) (hl : -1 < l)
    {x : ℝ} (hx : 0 < x) :
    coulombWhittakerSol q l 1 0 x * deriv (coulombWhittakerSol q l 0 1) x -
        deriv (coulombWhittakerSol q l 1 0) x * coulombWhittakerSol q l 0 1 x < 0 := by
  let α : ℝ := q ^ 2 / (l + 1)
  have hα : 0 < α := div_pos (sq_pos_of_ne_zero hq) (by linarith)
  have hμ := coulomb_pole_free hl
  have hdM := deriv_deriv_comp_mul hα hx
    (fun z hz ↦ (Real.hasDerivAt_whittakerM (l + 1) hμ hz).differentiableAt)
    (differentiableAt_deriv_whittakerM_real (l + 1) hμ (mul_pos hα hx))
  have hdW := deriv_deriv_comp_mul hα hx
    (fun z hz ↦ (Real.hasDerivAt_whittakerW (l + 1) (l + 3 / 2) hz).differentiableAt)
    (differentiableAt_deriv_whittakerW_real (l + 1) (l + 3 / 2) (mul_pos hα hx))
  have h10 : coulombWhittakerSol q l 1 0 =
      fun y ↦ Real.whittakerM (l + 1) (l + 3 / 2) (α * y) := by
    ext y; simp [coulombWhittakerSol_apply, α, mul_div_assoc, mul_comm]
  have h01 : coulombWhittakerSol q l 0 1 =
      fun y ↦ Real.whittakerW (l + 1) (l + 3 / 2) (α * y) := by
    ext y; simp [coulombWhittakerSol_apply, α]; ring_nf
  rw [h10, h01, hdM.1.deriv, hdW.1.deriv]
  have hw := real_whittaker_wronskian_coulomb hl (mul_pos hα hx)
  have hwr_eq : Real.whittakerM (l + 1) (l + 3 / 2) (α * x) *
        (α * deriv (Real.whittakerW (l + 1) (l + 3 / 2)) (α * x)) -
        α * deriv (Real.whittakerM (l + 1) (l + 3 / 2)) (α * x) *
          Real.whittakerW (l + 1) (l + 3 / 2) (α * x) =
      -(α * Real.Gamma (2 * l + 4)) := by
    linear_combination α * hw
  rw [hwr_eq]
  exact neg_lt_zero.mpr (mul_pos hα (Real.Gamma_pos_of_pos (by linarith)))

/-- Linear independence of the Whittaker basis in Eq. (45): for `q ≠ 0` and `-1 < l`,
`coulombWhittakerSol q l C₁ C₂` vanishes identically on `(0, ∞)` iff `C₁ = 0 ∧ C₂ = 0`. -/
theorem coulombWhittakerSol_eq_zero_on_iff {q l C₁ C₂ : ℝ} (hq : q ≠ 0) (hl : -1 < l) :
    (∀ x ∈ Ioi (0 : ℝ), coulombWhittakerSol q l C₁ C₂ x = 0) ↔ C₁ = 0 ∧ C₂ = 0 := by
  constructor
  · intro hzero
    have hsplit : coulombWhittakerSol q l C₁ C₂ = fun y ↦
        C₁ * coulombWhittakerSol q l 1 0 y + C₂ * coulombWhittakerSol q l 0 1 y := by
      ext y; simp [coulombWhittakerSol_apply]
    have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
    have hdM : DifferentiableAt ℝ (coulombWhittakerSol q l 1 0) 1 :=
      ((schrodingerOp_coulombWhittakerSol hq hl 1 0).1 1 h1).differentiableAt
        (isOpen_Ioi.mem_nhds h1)
    have hdW : DifferentiableAt ℝ (coulombWhittakerSol q l 0 1) 1 :=
      ((schrodingerOp_coulombWhittakerSol hq hl 0 1).1 1 h1).differentiableAt
        (isOpen_Ioi.mem_nhds h1)
    have hd_comb : HasDerivAt (coulombWhittakerSol q l C₁ C₂)
        (C₁ * deriv (coulombWhittakerSol q l 1 0) 1 +
          C₂ * deriv (coulombWhittakerSol q l 0 1) 1) 1 := by
      rw [hsplit]
      exact (hdM.hasDerivAt.const_mul C₁).add (hdW.hasDerivAt.const_mul C₂)
    have hd_zero : deriv (coulombWhittakerSol q l C₁ C₂) 1 = 0 := by
      have hev : coulombWhittakerSol q l C₁ C₂ =ᶠ[𝓝 1] fun _ ↦ 0 :=
        eventuallyEq_of_mem (isOpen_Ioi.mem_nhds h1) hzero
      rw [hev.deriv_eq, deriv_const']
    have hval1 : C₁ * coulombWhittakerSol q l 1 0 1 + C₂ * coulombWhittakerSol q l 0 1 1 = 0 := by
      simpa [hsplit] using hzero 1 h1
    have hderiv1 : C₁ * deriv (coulombWhittakerSol q l 1 0) 1 +
        C₂ * deriv (coulombWhittakerSol q l 0 1) 1 = 0 := by
      rw [← hd_comb.deriv, hd_zero]
    have hw_ne : coulombWhittakerSol q l 1 0 1 * deriv (coulombWhittakerSol q l 0 1) 1 -
        deriv (coulombWhittakerSol q l 1 0) 1 * coulombWhittakerSol q l 0 1 1 ≠ 0 :=
      (wronskian_coulombWhittakerSol_neg hq hl zero_lt_one).ne
    have hC1 : C₁ * (coulombWhittakerSol q l 1 0 1 * deriv (coulombWhittakerSol q l 0 1) 1 -
        deriv (coulombWhittakerSol q l 1 0) 1 * coulombWhittakerSol q l 0 1 1) = 0 := by
      linear_combination deriv (coulombWhittakerSol q l 0 1) 1 * hval1 -
        coulombWhittakerSol q l 0 1 1 * hderiv1
    have hC2 : C₂ * (coulombWhittakerSol q l 1 0 1 * deriv (coulombWhittakerSol q l 0 1) 1 -
        deriv (coulombWhittakerSol q l 1 0) 1 * coulombWhittakerSol q l 0 1 1) = 0 := by
      linear_combination coulombWhittakerSol q l 1 0 1 * hderiv1 -
        deriv (coulombWhittakerSol q l 1 0) 1 * hval1
    exact ⟨(mul_eq_zero.mp hC1).resolve_right hw_ne, (mul_eq_zero.mp hC2).resolve_right hw_ne⟩
  · rintro ⟨rfl, rfl⟩ x _
    simp [coulombWhittakerSol_apply]

private lemma schrodingerOp_wronskian_const {V u v : ℝ → ℝ}
    (hu1 : DifferentiableOn ℝ u (Ioi 0)) (hu2 : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (hu_ode : ∀ x ∈ Ioi (0 : ℝ), ODE.schrodingerOp V u x = 0)
    (hv1 : DifferentiableOn ℝ v (Ioi 0)) (hv2 : DifferentiableOn ℝ (deriv v) (Ioi 0))
    (hv_ode : ∀ x ∈ Ioi (0 : ℝ), ODE.schrodingerOp V v x = 0)
    {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    u x * deriv v x - deriv u x * v x = u 1 * deriv v 1 - deriv u 1 * v 1 := by
  let Wr : ℝ → ℝ := fun y ↦ u y * deriv v y - deriv u y * v y
  have hWr : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt Wr 0 (Ioi 0) y := fun y hy ↦ by
    have hnh : Ioi (0 : ℝ) ∈ 𝓝 y := isOpen_Ioi.mem_nhds hy
    have hd := (((hu1.differentiableAt hnh).hasDerivAt.mul
      (hv2.differentiableAt hnh).hasDerivAt).sub
      ((hu2.differentiableAt hnh).hasDerivAt.mul
      (hv1.differentiableAt hnh).hasDerivAt)).hasDerivWithinAt (s := Ioi 0)
    refine hd.congr_deriv ?_
    have hu_eq := hu_ode y hy
    have hv_eq := hv_ode y hy
    rw [ODE.schrodingerOp_apply] at hu_eq hv_eq
    linear_combination v y * hu_eq - u y * hv_eq
  have hconst := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hWr
    (C := 0) (fun _ _ ↦ norm_zero.le) (zero_lt_one : (1 : ℝ) ∈ Ioi 0) hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact hconst

/-- Completeness / spanning of Eq. (45): for `q ≠ 0` and `-1 < l`, every `C^2` solution `U` to
the Coulomb zero-energy Schrödinger equation `-U'' + V_+ U = 0` on `(0, ∞)` is uniquely a linear
combination `coulombWhittakerSol q l C₁ C₂` on `(0, ∞)`. -/
theorem existsUnique_coulombWhittakerSol_of_schrodingerOp {q l : ℝ} (hq : q ≠ 0) (hl : -1 < l)
    {U : ℝ → ℝ} (hU1 : DifferentiableOn ℝ U (Ioi 0))
    (hU2 : DifferentiableOn ℝ (deriv U) (Ioi 0))
    (hODE : ∀ x ∈ Ioi (0 : ℝ), ODE.schrodingerOp (plusPotential (coulombW q l)) U x = 0) :
    ∃! p : ℝ × ℝ, ∀ x ∈ Ioi (0 : ℝ), U x = coulombWhittakerSol q l p.1 p.2 x := by
  let u₁ := coulombWhittakerSol q l 1 0
  let u₂ := coulombWhittakerSol q l 0 1
  obtain ⟨hu1_1, hu1_2, hu1_ode⟩ := schrodingerOp_coulombWhittakerSol hq hl 1 0
  obtain ⟨hu2_1, hu2_2, hu2_ode⟩ := schrodingerOp_coulombWhittakerSol hq hl 0 1
  let w₀ : ℝ := u₁ 1 * deriv u₂ 1 - deriv u₁ 1 * u₂ 1
  let w₁ : ℝ := U 1 * deriv u₂ 1 - deriv U 1 * u₂ 1
  let w₂ : ℝ := u₁ 1 * deriv U 1 - deriv u₁ 1 * U 1
  have hw₀ : w₀ ≠ 0 := (wronskian_coulombWhittakerSol_neg hq hl zero_lt_one).ne
  refine ⟨(w₁ / w₀, w₂ / w₀), fun x hx ↦ ?_, ?_⟩
  · have h0 := schrodingerOp_wronskian_const hu1_1 hu1_2 hu1_ode hu2_1 hu2_2 hu2_ode hx
    have h1 := schrodingerOp_wronskian_const hU1 hU2 hODE hu2_1 hu2_2 hu2_ode hx
    have h2 := schrodingerOp_wronskian_const hu1_1 hu1_2 hu1_ode hU1 hU2 hODE hx
    have halg : w₁ * u₁ x + w₂ * u₂ x = w₀ * U x := by
      dsimp only [w₀, w₁, w₂]
      rw [← h0, ← h1, ← h2]
      ring
    have hcomb : coulombWhittakerSol q l (w₁ / w₀) (w₂ / w₀) x =
        (w₁ / w₀) * u₁ x + (w₂ / w₀) * u₂ x := by
      simp [u₁, u₂, coulombWhittakerSol_apply]
    rw [hcomb]
    field_simp [hw₀]
    rw [mul_comm (U x) w₀]
    exact halg.symm
  · rintro ⟨C₁, C₂⟩ hC
    have hdiff : ∀ x ∈ Ioi (0 : ℝ),
        coulombWhittakerSol q l (C₁ - w₁ / w₀) (C₂ - w₂ / w₀) x = 0 := fun x hx ↦ by
      have hsplit : coulombWhittakerSol q l (C₁ - w₁ / w₀) (C₂ - w₂ / w₀) x =
          coulombWhittakerSol q l C₁ C₂ x - ((w₁ / w₀) * u₁ x + (w₂ / w₀) * u₂ x) := by
        simp [u₁, u₂, coulombWhittakerSol_apply]; ring
      have h0 := schrodingerOp_wronskian_const hu1_1 hu1_2 hu1_ode hu2_1 hu2_2 hu2_ode hx
      have h1 := schrodingerOp_wronskian_const hU1 hU2 hODE hu2_1 hu2_2 hu2_ode hx
      have h2 := schrodingerOp_wronskian_const hu1_1 hu1_2 hu1_ode hU1 hU2 hODE hx
      have halg : w₁ * u₁ x + w₂ * u₂ x = w₀ * U x := by
        dsimp only [w₀, w₁, w₂]; rw [← h0, ← h1, ← h2]; ring
      rw [hsplit]
      have hU_eq : U x = (w₁ / w₀) * u₁ x + (w₂ / w₀) * u₂ x := by
        field_simp [hw₀]; rw [mul_comm (U x) w₀]; exact halg.symm
      rw [← hU_eq, ← hC x hx, sub_self]
    obtain ⟨hc1, hc2⟩ := (coulombWhittakerSol_eq_zero_on_iff hq hl).mp hdiff
    ext <;> exact sub_eq_zero.mp (by assumption)

/-- On any open `U ⊆ (0, ∞)` where `coulombW q l` and `coulombWhittakerSol q l C₁ C₂` are
nonvanishing, `schrodingerSubstitution (coulombW q l) (coulombWhittakerSol q l C₁ C₂)` solves the
base generalized Riccati equation `IsBaseRiccatiSolOn`. -/
theorem isBaseRiccatiSolOn_coulombWhittakerSol {U : Set ℝ} (hU : IsOpen U) (hU_pos : U ⊆ Ioi 0)
    {q l : ℝ} (hq : q ≠ 0) (hl : -1 < l) (C₁ C₂ : ℝ)
    (hW_ne : ∀ x ∈ U, coulombW q l x ≠ 0)
    (hU0_ne : ∀ x ∈ U, coulombWhittakerSol q l C₁ C₂ x ≠ 0) :
    IsBaseRiccatiSolOn (coulombW q l)
      (schrodingerSubstitution (coulombW q l) (coulombWhittakerSol q l C₁ C₂)) U := by
  obtain ⟨hD1, hD2, hODE⟩ := schrodingerOp_coulombWhittakerSol hq hl C₁ C₂
  have hW_diff : DifferentiableOn ℝ (coulombW q l) U :=
    differentiableOn_coulombW q l fun x hx ↦ ne_of_gt (hU_pos hx)
  exact (isBaseRiccatiSolOn_schrodingerSubstitution_iff hU hW_diff hW_ne (hD1.mono hU_pos)
    (hD2.mono hU_pos) hU0_ne).mpr fun x hx ↦ hODE x (hU_pos hx)

/-- Exponential special solution $U_0(x) = \exp\left(\frac{q^2 x}{2(l+1)} - (l+1)\ln(2x)\right)$
generating the identity deformation $F_0 = 1$. -/
def coulombIdentityEigenfunction (q l x : ℝ) : ℝ :=
  Real.exp (q ^ 2 * x / (2 * (l + 1)) - (l + 1) * Real.log (2 * x))

/-- Function-level defining formula for `coulombIdentityEigenfunction`. -/
theorem coulombIdentityEigenfunction_def (q l : ℝ) :
    coulombIdentityEigenfunction q l = fun x ↦
      Real.exp (q ^ 2 * x / (2 * (l + 1)) - (l + 1) * Real.log (2 * x)) := by rfl

/-- Pointwise evaluation of `coulombIdentityEigenfunction`. -/
@[simp, grind =]
theorem coulombIdentityEigenfunction_apply (q l x : ℝ) :
    coulombIdentityEigenfunction q l x =
      Real.exp (q ^ 2 * x / (2 * (l + 1)) - (l + 1) * Real.log (2 * x)) := by rfl

/-- On `(0, ∞)`, `coulombIdentityEigenfunction` equals a nonzero constant multiple of
`identityEigenfunction (coulombW q l) x₀ 1`, solves the zero-energy Schrödinger equation, has
logarithmic derivative `coulombW q l`, and induces `F₀ = 1`. -/
theorem coulombIdentityEigenfunction_properties {q l x₀ : ℝ} (hl : l + 1 ≠ 0) (hx₀ : 0 < x₀) :
    (∀ x ∈ Ioi (0 : ℝ), coulombIdentityEigenfunction q l x =
        identityEigenfunction (coulombW q l) x₀ (coulombIdentityEigenfunction q l x₀) x) ∧
      (∀ x ∈ Ioi (0 : ℝ), coulombIdentityEigenfunction q l x ≠ 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), ODE.schrodingerOp (plusPotential (coulombW q l))
        (coulombIdentityEigenfunction q l) x = 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), logDeriv (coulombIdentityEigenfunction q l) x = coulombW q l x) ∧
      (∀ x ∈ Ioi (0 : ℝ), coulombW q l x ≠ 0 →
        schrodingerSubstitution (coulombW q l) (coulombIdentityEigenfunction q l) x = 1) := by
  have hW_diff : DifferentiableOn ℝ (coulombW q l) (Ioi 0) :=
    differentiableOn_coulombW q l fun _ (hx : 0 < _) ↦ hx.ne'
  have hC_ne : coulombIdentityEigenfunction q l x₀ ≠ 0 := by
    rw [coulombIdentityEigenfunction_apply]
    exact Real.exp_ne_zero _
  have hprop := identityEigenfunction_properties isOpen_Ioi (convex_Ioi 0) hW_diff hx₀ hC_ne
  have hEq : EqOn (coulombIdentityEigenfunction q l)
      (identityEigenfunction (coulombW q l) x₀ (coulombIdentityEigenfunction q l x₀)) (Ioi 0) := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := hx
    have hD_exp : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u ↦ q ^ 2 * u / (2 * (l + 1)) - (l + 1) * Real.log (2 * u))
          (coulombW q l t) t := fun t (ht : 0 < t) ↦ by
      have hlog : HasDerivAt (fun u ↦ Real.log (2 * u)) (t⁻¹) t := by
        have h1 := ((hasDerivAt_id' t).const_mul 2).log (by positivity)
        exact h1.congr_deriv (by field_simp [ht.ne'])
      refine (((hasDerivAt_id' t).const_mul (q ^ 2)).div_const (2 * (l + 1)) |>.fun_sub
        (hlog.const_mul (l + 1))).congr_deriv ?_
      simp only [coulombW_apply]; field_simp [hl, ht.ne']
    have hint : antideriv x₀ (coulombW q l) x =
        (q ^ 2 * x / (2 * (l + 1)) - (l + 1) * Real.log (2 * x)) -
        (q ^ 2 * x₀ / (2 * (l + 1)) - (l + 1) * Real.log (2 * x₀)) := by
      have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hx_pos
      rw [antideriv_apply]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hD_exp t (hsub ht))
        ((hW_diff.continuousOn).mono hsub).intervalIntegrable
    rw [identityEigenfunction_apply, coulombIdentityEigenfunction_apply,
      coulombIdentityEigenfunction_apply, ← Real.exp_add, hint]
    congr 1; ring
  refine ⟨hEq, fun x _ ↦ Real.exp_ne_zero _, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx hWx ↦ ?_⟩
  · rw [ODE.schrodingerOp_congr rfl (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hEq)]
    exact hprop.2.1 x hx
  · rw [logDeriv_apply, (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hEq).deriv_eq, hEq hx,
      ← logDeriv_apply]
    exact hprop.2.2.1 x hx
  · rw [schrodingerSubstitution_apply, logDeriv_apply,
      (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hEq).deriv_eq, hEq hx, ← logDeriv_apply,
      ← schrodingerSubstitution_apply]
    exact hprop.2.2.2 x hx hWx

/-! ### General First-Step Coulomb Deformation -/

/-- Coulomb asymptotic constant $A = \frac{q^2}{2 (l + 1)}$. -/
def coulombA (q l : ℝ) : ℝ := q ^ 2 / (2 * (l + 1))

/-- Defining formula for `coulombA`. -/
theorem coulombA_def (q l : ℝ) : coulombA q l = q ^ 2 / (2 * (l + 1)) := by rfl

/-- Pointwise evaluation of `coulombA`. -/
@[simp, grind =]
theorem coulombA_apply (q l : ℝ) : coulombA q l = q ^ 2 / (2 * (l + 1)) := by rfl

/-- Coulomb centrifugal shift $B = l + 1$. -/
def coulombB (l : ℝ) : ℝ := l + 1

/-- Defining formula for `coulombB`. -/
theorem coulombB_def (l : ℝ) : coulombB l = l + 1 := by rfl

/-- Pointwise evaluation of `coulombB`. -/
@[simp, grind =]
theorem coulombB_apply (l : ℝ) : coulombB l = l + 1 := by rfl

/-- First-step Coulomb polynomial-integral factor
$P_1(x) = C_{11} + C_{12} \int_{x_0}^x t^{2B} e^{-2 A t}\,dt$. -/
def coulombP1 (q l x₀ C₁₁ C₁₂ x : ℝ) : ℝ :=
  C₁₁ + C₁₂ * antideriv x₀ (fun t ↦ t ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * t)) x

/-- Function-level defining formula for `coulombP1`. -/
theorem coulombP1_def (q l x₀ C₁₁ C₁₂ : ℝ) :
    coulombP1 q l x₀ C₁₁ C₁₂ = fun x ↦
      C₁₁ + C₁₂ *
        antideriv x₀ (fun t ↦ t ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * t)) x := by
  rfl

/-- Pointwise evaluation of `coulombP1`. -/
@[simp, grind =]
theorem coulombP1_apply (q l x₀ C₁₁ C₁₂ x : ℝ) :
    coulombP1 q l x₀ C₁₁ C₁₂ x =
      C₁₁ + C₁₂ *
        antideriv x₀ (fun t ↦ t ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * t)) x := by
  rfl

/-- General first-step deformed Coulomb superpotential
$\hat{W}_{10}(x) = A - \frac{B}{x} + \frac{C_{12} x^{2B} e^{-2Ax}}{P_1(x)}$. -/
def coulombW10 (q l x₀ C₁₁ C₁₂ x : ℝ) : ℝ :=
  coulombA q l - coulombB l / x +
    (C₁₂ * x ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * x)) /
      coulombP1 q l x₀ C₁₁ C₁₂ x

/-- Function-level defining formula for `coulombW10`. -/
theorem coulombW10_def (q l x₀ C₁₁ C₁₂ : ℝ) :
    coulombW10 q l x₀ C₁₁ C₁₂ = fun x ↦
      coulombA q l - coulombB l / x +
        (C₁₂ * x ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * x)) /
          coulombP1 q l x₀ C₁₁ C₁₂ x := by rfl

/-- Pointwise evaluation of `coulombW10`. -/
@[simp, grind =]
theorem coulombW10_apply (q l x₀ C₁₁ C₁₂ x : ℝ) :
    coulombW10 q l x₀ C₁₁ C₁₂ x =
      coulombA q l - coulombB l / x +
        (C₁₂ * x ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * x)) /
          coulombP1 q l x₀ C₁₁ C₁₂ x := by rfl

private lemma antideriv_coulombW_Ioi {q l x₀ u : ℝ} (hx₀ : 0 < x₀) (hu : 0 < u) :
    antideriv x₀ (coulombW q l) u =
      coulombA q l * (u - x₀) - coulombB l * (Real.log u - Real.log x₀) := by
  have hsub := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hu
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ coulombA q l * y - coulombB l * Real.log y) (coulombW q l t) t :=
    fun t (ht : 0 < t) ↦ by
      refine (((hasDerivAt_id' t).const_mul (coulombA q l)).fun_sub
        ((hasDerivAt_id' t).log ht.ne' |>.const_mul (coulombB l))).congr_deriv ?_
      simp [coulombW_apply, coulombA_apply, coulombB_apply, div_eq_mul_inv]
  have hcont : ContinuousOn (coulombW q l) (Ioi 0) :=
    (differentiableOn_coulombW q l fun _ (hx : 0 < _) ↦ hx.ne').continuousOn
  rw [antideriv_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd t (hsub ht))
    (hcont.mono hsub).intervalIntegrable]
  ring

private lemma exp_neg_two_antideriv_coulombW {q l x₀ u : ℝ} (hx₀ : 0 < x₀) (hu : 0 < u) :
    Real.exp (-2 * antideriv x₀ (coulombW q l) u) =
      (Real.exp (2 * coulombA q l * x₀) * x₀ ^ (-2 * coulombB l)) *
        (u ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * u)) := by
  rw [antideriv_coulombW_Ioi hx₀ hu, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx₀,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- Equivalence between `coulombW10` and `sumChainW (coulombW q l) x₀ C 1` on `(0, ∞)` with
rescaled constant `C₂ = C₁₂ * exp(-2 A x₀) * x₀ ^ (2 B)`. -/
theorem coulombW10_eq_sumChainW (q l : ℝ) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (C₁₁ C₁₂ : ℝ) :
    let κ : ℝ := Real.exp (2 * coulombA q l * x₀) * x₀ ^ (-2 * coulombB l)
    let C : ℕ → ℝ × ℝ := fun _ ↦ (C₁₁, C₁₂ / κ)
    coulombP1 q l x₀ C₁₁ C₁₂ x = polyChain (coulombW q l) x₀ C 1 x ∧
      coulombW10 q l x₀ C₁₁ C₁₂ x = sumChainW (coulombW q l) x₀ C 1 x := by
  intro κ C
  have hκ_pos : 0 < κ := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx₀ _)
  have hP_eq : ∀ y ∈ Ioi (0 : ℝ), coulombP1 q l x₀ C₁₁ C₁₂ y = polyChain (coulombW q l) x₀ C 1 y :=
    fun y (hy : 0 < y) ↦ by
      have hsuby := (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hx₀ hy
      have hint :
          antideriv x₀ (fun t ↦ (polyChain (coulombW q l) x₀ C 0 t)⁻¹ ^ 2 *
              Real.exp (-2 * antideriv x₀ (coulombW q l) t)) y =
            κ * antideriv x₀
              (fun t ↦ t ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * t)) y := by
        rw [antideriv_apply, antideriv_apply, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [polyChain_zero, inv_one, one_pow, one_mul,
          exp_neg_two_antideriv_coulombW hx₀ (hsuby ht)]
      rw [coulombP1_apply, polyChain_succ, polyChain_zero, one_mul, polyChainFactor_apply,
        Nat.sub_self, hint]
      dsimp only [C]
      rw [← mul_assoc, div_mul_cancel₀ _ hκ_pos.ne']
  have hker : ContinuousOn
      (fun t ↦ t ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * t)) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ (ht : 0 < _) ↦ Or.inl ht.ne').mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hdP : HasDerivAt (coulombP1 q l x₀ C₁₁ C₁₂)
      (C₁₂ * (x ^ (2 * coulombB l) * Real.exp (-2 * coulombA q l * x))) x := by
    simpa only [coulombP1_def] using
      ((hasDerivAt_antideriv isOpen_Ioi (convex_Ioi 0) hker hx₀ hx).const_mul C₁₂).const_add C₁₁
  have hev : polyChain (coulombW q l) x₀ C 1 =ᶠ[𝓝 x] coulombP1 q l x₀ C₁₁ C₁₂ :=
    eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (hP_eq y hy).symm
  refine ⟨hP_eq x hx, ?_⟩
  rw [sumChainW_apply, logDeriv_apply, hev.deriv_eq, hdP.deriv, ← hP_eq x hx, coulombW10_apply,
    coulombW_apply, coulombA_apply, coulombB_apply]
  ring_nf

/-- Isospectrality of the general first-step Coulomb deformation `coulombW10` on any open convex
`U ⊆ Ioi 0` containing `x₀` where `coulombP1` is nonvanishing. -/
theorem isIsospectralOn_coulombW10 {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hU_pos : U ⊆ Ioi 0) {q l x₀ : ℝ} (hx₀ : x₀ ∈ U) (C₁₁ C₁₂ : ℝ)
    (hP_ne : ∀ x ∈ U, coulombP1 q l x₀ C₁₁ C₁₂ x ≠ 0) :
    IsIsospectralOn U (coulombW q l) (coulombW10 q l x₀ C₁₁ C₁₂) := by
  let κ : ℝ := Real.exp (2 * coulombA q l * x₀) * x₀ ^ (-2 * coulombB l)
  let C : ℕ → ℝ × ℝ := fun _ ↦ (C₁₁, C₁₂ / κ)
  have hx₀_pos : 0 < x₀ := hU_pos hx₀
  have hW_diff : DifferentiableOn ℝ (coulombW q l) U :=
    differentiableOn_coulombW q l fun x hx ↦ ne_of_gt (hU_pos hx)
  have hPF_ne : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ U, polyChainFactor (coulombW q l) x₀ C j x ≠ 0 :=
    fun j hj x hx ↦ by
      have hj1 : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
      subst hj1
      have hpeq := (coulombW10_eq_sumChainW q l hx₀_pos (hU_pos hx) C₁₁ C₁₂).1
      rw [polyChain_succ, polyChain_zero, one_mul] at hpeq
      exact hpeq ▸ hP_ne x hx
  have hIso := isIsospectralOn_sumChainW hU hUc hW_diff hx₀ hPF_ne
  have hEq : EqOn (coulombW10 q l x₀ C₁₁ C₁₂) (sumChainW (coulombW q l) x₀ C 1) U :=
    fun x hx ↦ (coulombW10_eq_sumChainW q l hx₀_pos (hU_pos hx) C₁₁ C₁₂).2
  rcases isIsospectralOn_iff.mp hIso with ⟨_, hSd, hSe⟩
  exact isIsospectralOn_iff.mpr ⟨hW_diff, hSd.congr hEq, fun x hx ↦ by
    rw [plusPotential_congr_open hU hEq hx, hSe hx]⟩

end Papers.arxiv_1208_1243

end

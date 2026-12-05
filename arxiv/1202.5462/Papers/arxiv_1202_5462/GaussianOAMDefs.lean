module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregg M. Gallatin, Ben McMorran,
   "Propagation of Vortex Electron Wave Functions in a Magnetic Field", arXiv:1202.5462 (v1),
   https://arxiv.org/abs/1202.5462v1, DOI: https://doi.org/10.1103/PhysRevA.86.012701. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1202_5462.MagneticPropagator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian Wavefunctions, Ladder Operators, and Propagator Coefficients

This module formalizes the definitions, ladder-operator relations, normalizations, and propagator
coefficients of Section 4 (Equations `(3.1)`–`(3.6)`, `(3.9)`, and `(3.13)`–`(3.15)`) of Gallatin
and McMorran, *Propagation of Vortex Electron Wave Functions in a Magnetic Field*, using standard
Lean axioms:

1. Spatial partial derivatives `partialX`, `partialY`, `partialZ`, the transverse orbital angular
   momentum operator `angMomY` (`(3.2)`), the raising ladder operator `ladderOp`, and the
   commutator identity `[L_y, ∂_x - i ∂_z] = ħ (∂_x - i ∂_z)` (`(3.3)`) for `C²` wavefunctions.
2. The initial perpendicular Gaussian wavefunction `psi0Init` (`(3.1)`), its smoothness, `L²`
   normalization, zero `L_y` eigenvalue (`(3.2)`), and the initial vortex state `psi1Init` (`(3.4)`)
   with algebraic, polar, eigenvalue, nodal-axis, and `L²`-norm properties.
3. Propagator algebra coefficients (`(3.6)` repaired with `⁻¹` on `betaZ`, and `(3.15)` repaired),
   the evolved perpendicular states `psi0Evolved`, `vortexFactorRaw`, `vortexFactor`, `psi1Evolved`,
   and the parallel counterparts `psi0ParallelInit`, `betaZParallel`, and `psi0ParallelEvolved`.
4. Explicit counterexamples for the missing `⁻¹` in `(3.6)`/`(3.15)` and the principal
   square-root branch flip in `√((2π)³ β_x β_y β_z)`.
-/

public section

namespace Papers.arxiv_1202_5462

open MeasureTheory

/-! ### 1. Spatial Partial Derivatives, `angMomY`, and `ladderOp` -/

/-- Partial derivative along the `x`-coordinate (`r 0`) on `Euclid3 → ℂ`. -/
noncomputable def partialX (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  fderiv ℝ f r (EuclideanSpace.single 0 1)

/-- Unapplied definition of `partialX`. -/
theorem partialX_def :
    partialX = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      fderiv ℝ f r (EuclideanSpace.single 0 1) :=
  (rfl)

/-- Evaluation formula for `partialX`. -/
@[simp]
theorem partialX_apply (f : Euclid3 → ℂ) (r : Euclid3) :
    partialX f r = fderiv ℝ f r (EuclideanSpace.single 0 1) :=
  (rfl)

/-- Partial derivative along the `y`-coordinate (`r 1`) on `Euclid3 → ℂ`. -/
noncomputable def partialY (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  fderiv ℝ f r (EuclideanSpace.single 1 1)

/-- Unapplied definition of `partialY`. -/
theorem partialY_def :
    partialY = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      fderiv ℝ f r (EuclideanSpace.single 1 1) :=
  (rfl)

/-- Evaluation formula for `partialY`. -/
@[simp]
theorem partialY_apply (f : Euclid3 → ℂ) (r : Euclid3) :
    partialY f r = fderiv ℝ f r (EuclideanSpace.single 1 1) :=
  (rfl)

/-- Partial derivative along the `z`-coordinate (`r 2`) on `Euclid3 → ℂ`. -/
noncomputable def partialZ (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  fderiv ℝ f r (EuclideanSpace.single 2 1)

/-- Unapplied definition of `partialZ`. -/
theorem partialZ_def :
    partialZ = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      fderiv ℝ f r (EuclideanSpace.single 2 1) :=
  (rfl)

/-- Evaluation formula for `partialZ`. -/
@[simp]
theorem partialZ_apply (f : Euclid3 → ℂ) (r : Euclid3) :
    partialZ f r = fderiv ℝ f r (EuclideanSpace.single 2 1) :=
  (rfl)

/-- Transverse orbital angular momentum operator `L_y = i ħ (x ∂_z - z ∂_x)` (`(3.2)`). -/
noncomputable def angMomY (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  Complex.I * hbar * ((r 0 : ℂ) * partialZ f r - (r 2 : ℂ) * partialX f r)

/-- Unapplied definition of `angMomY`. -/
theorem angMomY_def (hbar : ℝ) :
    angMomY hbar = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      Complex.I * hbar *
        ((r 0 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 2 1) -
          (r 2 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 0 1)) :=
  (rfl)

/-- Evaluation formula for `angMomY`. -/
@[simp]
theorem angMomY_apply (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) :
    angMomY hbar f r =
      Complex.I * hbar *
        ((r 0 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 2 1) -
          (r 2 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 0 1)) :=
  (rfl)

/-- OAM raising ladder operator `∂_x - i ∂_z` about the `y`-axis (`(3.3)`–`(3.4)`). -/
noncomputable def ladderOp (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  partialX f r - Complex.I * partialZ f r

/-- Unapplied definition of `ladderOp`. -/
theorem ladderOp_def :
    ladderOp = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      fderiv ℝ f r (EuclideanSpace.single 0 1) -
        Complex.I * fderiv ℝ f r (EuclideanSpace.single 2 1) :=
  (rfl)

/-- Evaluation formula for `ladderOp`. -/
@[simp]
theorem ladderOp_apply (f : Euclid3 → ℂ) (r : Euclid3) :
    ladderOp f r =
      fderiv ℝ f r (EuclideanSpace.single 0 1) -
        Complex.I * fderiv ℝ f r (EuclideanSpace.single 2 1) :=
  (rfl)

private noncomputable def coordC (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)

private theorem coordC_apply (i : Fin 3) (r : Euclid3) : coordC i r = (r i : ℂ) := rfl

private theorem hasFDerivAt_coordC (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ (y i : ℂ)) (coordC i) r :=
  (coordC i).hasFDerivAt

private theorem hasFDerivAt_fderiv_apply {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 2 f r) (v : Euclid3) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) r).flip v) r :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp r
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Ladder commutator `[L_y, ∂_x - i ∂_z] = ħ (∂_x - i ∂_z)` for `C²` functions (`(3.3)`). -/
theorem commutator_angMomY_ladderOp (hbar : ℝ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 2 f r) :
    angMomY hbar (ladderOp f) r - ladderOp (angMomY hbar f) r = (hbar : ℂ) * ladderOp f r := by
  let e0 : Euclid3 := EuclideanSpace.single 0 1
  let e2 : Euclid3 := EuclideanSpace.single 2 1
  have hD0 := hasFDerivAt_fderiv_apply hf e0
  have hD2 := hasFDerivAt_fderiv_apply hf e2
  have hLad : HasFDerivAt (ladderOp f)
      ((fderiv ℝ (fderiv ℝ f) r).flip e0 - Complex.I • (fderiv ℝ (fderiv ℝ f) r).flip e2) r :=
    (hD0.sub (hD2.const_mul Complex.I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hAng : HasFDerivAt (angMomY hbar f)
      ((Complex.I * hbar) •
        (((r 0 : ℂ) • (fderiv ℝ (fderiv ℝ f) r).flip e2 + fderiv ℝ f r e2 • coordC 0) -
          ((r 2 : ℂ) • (fderiv ℝ (fderiv ℝ f) r).flip e0 +
            fderiv ℝ f r e0 • coordC 2))) r :=
    (((hasFDerivAt_coordC 0 r).fun_mul hD2).sub
      ((hasFDerivAt_coordC 2 r).fun_mul hD0)).const_mul (Complex.I * hbar) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [angMomY_apply, e0, e2])
  have hc00 : coordC 0 e0 = 1 := by simp [coordC_apply, e0]
  have hc02 : coordC 0 e2 = 0 := by simp [coordC_apply, e2]
  have hc20 : coordC 2 e0 = 0 := by simp [coordC_apply, e0]
  have hc22 : coordC 2 e2 = 1 := by simp [coordC_apply, e2]
  have hsymm : fderiv ℝ (fderiv ℝ f) r e0 e2 = fderiv ℝ (fderiv ℝ f) r e2 e0 :=
    (hf.isSymmSndFDerivAt (by simp)).eq e0 e2
  simp only [angMomY_apply, ladderOp_apply]
  change Complex.I * (hbar : ℂ) * ((r 0 : ℂ) * fderiv ℝ (ladderOp f) r e2 -
        (r 2 : ℂ) * fderiv ℝ (ladderOp f) r e0) -
      (fderiv ℝ (angMomY hbar f) r e0 - Complex.I * fderiv ℝ (angMomY hbar f) r e2) =
    (hbar : ℂ) * (fderiv ℝ f r e0 - Complex.I * fderiv ℝ f r e2)
  rw [hLad.fderiv, hAng.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    hc00, hc02, hc20, hc22, mul_one, mul_zero, add_zero]
  rw [hsymm]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Divided ladder commutator `[L_y / ħ, ∂_x - i ∂_z] = ∂_x - i ∂_z` (`(3.3)`). -/
theorem commutator_angMomY_div_hbar_ladderOp {hbar : ℝ} (hhbar : hbar ≠ 0)
    {f : Euclid3 → ℂ} {r : Euclid3} (hf : ContDiffAt ℝ 2 f r) :
    angMomY hbar (ladderOp f) r / hbar -
      ladderOp (fun y ↦ angMomY hbar f y / hbar) r = ladderOp f r := by
  have hdiff : DifferentiableAt ℝ (angMomY hbar f) r := by
    have hD0 := (hasFDerivAt_fderiv_apply hf (EuclideanSpace.single 0 1)).differentiableAt
    have hD2 := (hasFDerivAt_fderiv_apply hf (EuclideanSpace.single 2 1)).differentiableAt
    have hEq : angMomY hbar f = fun y ↦
        (Complex.I * hbar) * ((y 0 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 2 1) -
          (y 2 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 0 1)) := by
      ext y; exact angMomY_apply hbar f y
    rw [hEq]
    exact (((hasFDerivAt_coordC 0 r).differentiableAt.mul hD2).sub
      ((hasFDerivAt_coordC 2 r).differentiableAt.mul hD0)).const_mul _
  have hdiv : ladderOp (fun y ↦ angMomY hbar f y / hbar) r =
      ladderOp (angMomY hbar f) r / hbar := by
    have hEq : (fun y ↦ angMomY hbar f y / (hbar : ℂ)) =
        fun y ↦ ((hbar : ℂ)⁻¹) * angMomY hbar f y := by
      ext y; rw [div_eq_mul_inv, mul_comm]
    simp only [ladderOp_apply, hEq, fderiv_const_mul hdiff, smul_apply, smul_eq_mul]
    ring
  rw [hdiv, ← sub_div, commutator_angMomY_ladderOp hbar hf]
  field_simp [Complex.ofReal_ne_zero.mpr hhbar]

/-! ### 2. Initial Perpendicular Gaussian (`(3.1)`) and Vortex State (`(3.4)`) -/

/-- Initial normalized Gaussian wavefunction propagating along `y` (`(3.1)`). -/
noncomputable def psi0Init (σ L p hbar : ℝ) (r : Euclid3) : ℂ :=
  (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
    Complex.exp
      (-(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
        (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * (p : ℂ) * (r 1 : ℂ))

/-- Unapplied definition of `psi0Init`. -/
theorem psi0Init_def (σ L p hbar : ℝ) :
    psi0Init σ L p hbar = fun r : Euclid3 ↦
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
        Complex.exp
          (-(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
            (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * (p : ℂ) * (r 1 : ℂ)) :=
  (rfl)

/-- Evaluation formula for `psi0Init`. -/
@[simp]
theorem psi0Init_apply (σ L p hbar : ℝ) (r : Euclid3) :
    psi0Init σ L p hbar r =
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
        Complex.exp
          (-(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
            (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * (p : ℂ) * (r 1 : ℂ)) :=
  (rfl)

private noncomputable def psi0Exponent (σ L p hbar : ℝ) (r : Euclid3) : ℂ :=
  -(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
    (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
    Complex.I / (hbar : ℂ) * (p : ℂ) * (r 1 : ℂ)

private theorem contDiff_coordC (i : Fin 3) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun r : Euclid3 ↦ (r i : ℂ)) :=
  (coordC i).contDiff

/-- `psi0Init σ L p hbar` is smooth (and analytic) of arbitrary order `k : WithTop ℕ∞`. -/
theorem contDiff_psi0Init (σ L p hbar : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (psi0Init σ L p hbar) := by
  have hc0 := contDiff_coordC 0 k
  have hc1 := contDiff_coordC 1 k
  have hc2 := contDiff_coordC 2 k
  have hexp : ContDiff ℝ k (psi0Exponent σ L p hbar) :=
    ((((((hc0.pow 2).add (hc2.pow 2)).div_const _).neg).sub
      ((hc1.pow 2).div_const _)).add (contDiff_const.mul hc1))
  have hEq : psi0Init σ L p hbar = fun r ↦
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
        Complex.exp (psi0Exponent σ L p hbar r) := by
    ext r; simp [psi0Init_apply, psi0Exponent]
  rw [hEq]
  exact contDiff_const.mul hexp.cexp

private theorem hasFDerivAt_psi0Exponent (σ L p hbar : ℝ) (r : Euclid3) :
    HasFDerivAt (psi0Exponent σ L p hbar)
      ((-(r 0 : ℂ) / (σ : ℂ) ^ 2) • coordC 0 +
        (-(r 1 : ℂ) / (L : ℂ) ^ 2 + Complex.I / (hbar : ℂ) * (p : ℂ)) • coordC 1 +
        (-(r 2 : ℂ) / (σ : ℂ) ^ 2) • coordC 2) r := by
  have hc0 := hasFDerivAt_coordC 0 r
  have hc1 := hasFDerivAt_coordC 1 r
  have hc2 := hasFDerivAt_coordC 2 r
  have h0 : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ) ^ 2) ((2 * (r 0 : ℂ)) • coordC 0) r := by
    simpa [coordC_apply] using hc0.pow 2
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ (y 1 : ℂ) ^ 2) ((2 * (r 1 : ℂ)) • coordC 1) r := by
    simpa [coordC_apply] using hc1.pow 2
  have h2 : HasFDerivAt (fun y : Euclid3 ↦ (y 2 : ℂ) ^ 2) ((2 * (r 2 : ℂ)) • coordC 2) r := by
    simpa [coordC_apply] using hc2.pow 2
  have hxz := (((h0.add h2).mul_const (2 * (σ : ℂ) ^ 2)⁻¹).neg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp only)
  have hy := (h1.mul_const (2 * (L : ℂ) ^ 2)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by dsimp only)
  have hp := hc1.const_mul (Complex.I / (hbar : ℂ) * (p : ℂ))
  refine ((hxz.sub hy).add hp).congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, neg_apply, smul_apply, coordC_apply, smul_eq_mul]
  by_cases hσ : (σ : ℂ) = 0 <;> by_cases hL : (L : ℂ) = 0
  · simp [hσ, hL]
  · simp [hσ]; field_simp [hL]
  · simp [hL]; field_simp [hσ]; ring
  · field_simp [hσ, hL]; ring

private theorem fderiv_psi0Init_single (σ L p hbar : ℝ) (r : Euclid3) (i : Fin 3)
    (hi : i = 0 ∨ i = 2) :
    fderiv ℝ (psi0Init σ L p hbar) r (EuclideanSpace.single i 1) =
      (-(r i : ℂ) / (σ : ℂ) ^ 2) * psi0Init σ L p hbar r := by
  have hexp0 := (Complex.hasDerivAt_exp (psi0Exponent σ L p hbar r)).comp_hasFDerivAt r
    (hasFDerivAt_psi0Exponent σ L p hbar r)
  have hexp : HasFDerivAt (psi0Init σ L p hbar)
      ((Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ •
        (Complex.exp (psi0Exponent σ L p hbar r) •
          ((-(r 0 : ℂ) / (σ : ℂ) ^ 2) • coordC 0 +
            (-(r 1 : ℂ) / (L : ℂ) ^ 2 + Complex.I / (hbar : ℂ) * (p : ℂ)) • coordC 1 +
            (-(r 2 : ℂ) / (σ : ℂ) ^ 2) • coordC 2))) r :=
    (hexp0.const_mul
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [psi0Init_apply]; rfl)
  rw [hexp.fderiv]
  rcases hi with rfl | rfl <;>
  · simp [coordC_apply, smul_eq_mul, psi0Init_apply, psi0Exponent]
    ring

/-- The initial perpendicular Gaussian has zero transverse OAM: `L_y ψ₀(r, 0) = 0` (`(3.2)`). -/
theorem angMomY_psi0Init (σ L p hbar : ℝ) (r : Euclid3) :
    angMomY hbar (psi0Init σ L p hbar) r = 0 := by
  rw [angMomY_apply, fderiv_psi0Init_single σ L p hbar r 2 (Or.inr rfl),
    fderiv_psi0Init_single σ L p hbar r 0 (Or.inl rfl)]
  ring

private theorem normSq_psi0Init (σ L p hbar : ℝ) (r : Euclid3) :
    ‖psi0Init σ L p hbar r‖ ^ 2 =
      (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
        Real.exp (-(r 0 ^ 2 + r 2 ^ 2) / σ ^ 2 - r 1 ^ 2 / L ^ 2) := by
  have hc_nn : 0 ≤ Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  rw [psi0Init_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn, Complex.norm_exp,
    ← Real.exp_nat_mul]
  have hEq :
      -(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
          (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) + Complex.I / (hbar : ℂ) * (p : ℂ) * (r 1 : ℂ) =
        (((-(r 0 ^ 2 + r 2 ^ 2) / (2 * σ ^ 2) - r 1 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ)) +
          Complex.I * ((p * r 1 / hbar : ℝ) : ℂ) := by
    push_cast; ring
  rw [hEq]
  have hre :
      ((((-(r 0 ^ 2 + r 2 ^ 2) / (2 * σ ^ 2) - r 1 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ)) +
          Complex.I * ((p * r 1 / hbar : ℝ) : ℂ)).re =
        -(r 0 ^ 2 + r 2 ^ 2) / (2 * σ ^ 2) - r 1 ^ 2 / (2 * L ^ 2) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  rw [hre]
  congr 2
  ring

private noncomputable def psi0Factor (σ L : ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2)
  | 1 => Real.exp (-(1 / L ^ 2) * x ^ 2)
  | 2 => Real.exp (-(1 / σ ^ 2) * x ^ 2)

private theorem normSq_psi0Init_prod (σ L p hbar : ℝ) (v : Fin 3 → ℝ) :
    ‖psi0Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 = ∏ i : Fin 3, psi0Factor σ L i (v i) := by
  rw [normSq_psi0Init σ L p hbar (WithLp.toLp 2 v), Fin.prod_univ_three]
  simp only [psi0Factor, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem integrable_psi0Factor {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (i : Fin 3) :
    Integrable (psi0Factor σ L i) := by
  fin_cases i
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).const_mul _
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / L ^ 2)
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)

/-- `‖psi0Init σ L p hbar ·‖ ^ 2` is integrable on `Euclid3` for `0 < σ` and `0 < L`. -/
theorem integrable_normSq_psi0Init {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (p hbar : ℝ) :
    Integrable (fun r : Euclid3 ↦ ‖psi0Init σ L p hbar r‖ ^ 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦ ‖psi0Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2)
  simp_rw [normSq_psi0Init_prod σ L p hbar]
  exact Integrable.fintype_prod (integrable_psi0Factor hσ hL)

private theorem sqrt_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    Real.sqrt (Real.pi * a ^ 2) = a * Real.sqrt Real.pi := by
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le, mul_comm]

private theorem integral_gaussian_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-(1 / a ^ 2) * x ^ 2) = a * Real.sqrt Real.pi := by
  rw [integral_gaussian (1 / a ^ 2), div_div_eq_mul_div, div_one, sqrt_pi_mul_sq ha]

private theorem normSq_gaussian_prod_val {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * (σ * Real.sqrt Real.pi) ^ 2 *
      (L * Real.sqrt Real.pi) = 1 := by
  rw [sqrt_pi_mul_sq hL]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hσ.ne', hL.ne', hpi]
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- `L²`-normalization of `psi0Init`: `∫ r, ‖ψ₀(r, 0)‖² = 1` for `0 < σ` and `0 < L` (`(3.1)`). -/
theorem integral_normSq_psi0Init {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (p hbar : ℝ) :
    ∫ r : Euclid3, ‖psi0Init σ L p hbar r‖ ^ 2 = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ, ‖psi0Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 = 1
  simp_rw [normSq_psi0Init_prod σ L p hbar]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  dsimp only [psi0Factor]
  rw [integral_const_mul, integral_gaussian_inv_sq hσ, integral_gaussian_inv_sq hL]
  rw [show (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * (σ * Real.sqrt Real.pi) *
      (L * Real.sqrt Real.pi) * (σ * Real.sqrt Real.pi) =
      (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * (σ * Real.sqrt Real.pi) ^ 2 *
        (L * Real.sqrt Real.pi) by ring]
  exact normSq_gaussian_prod_val hσ hL

/-- Initial vortex state with unit axial OAM: `ψ₁(r, 0) = (∂_x - i ∂_z) ψ₀(r, 0)` (`(3.4)`). -/
noncomputable def psi1Init (σ L p hbar : ℝ) (r : Euclid3) : ℂ :=
  ladderOp (psi0Init σ L p hbar) r

/-- Unapplied definition of `psi1Init`. -/
theorem psi1Init_def (σ L p hbar : ℝ) :
    psi1Init σ L p hbar = fun r : Euclid3 ↦
      fderiv ℝ (psi0Init σ L p hbar) r (EuclideanSpace.single 0 1) -
        Complex.I * fderiv ℝ (psi0Init σ L p hbar) r (EuclideanSpace.single 2 1) :=
  (rfl)

/-- Evaluation formula for `psi1Init`. -/
@[simp]
theorem psi1Init_apply (σ L p hbar : ℝ) (r : Euclid3) :
    psi1Init σ L p hbar r =
      fderiv ℝ (psi0Init σ L p hbar) r (EuclideanSpace.single 0 1) -
        Complex.I * fderiv ℝ (psi0Init σ L p hbar) r (EuclideanSpace.single 2 1) :=
  (rfl)

/-- Characterization of `psi1Init` as `ladderOp (psi0Init σ L p hbar)`. -/
theorem psi1Init_eq_ladderOp (σ L p hbar : ℝ) (r : Euclid3) :
    psi1Init σ L p hbar r = ladderOp (psi0Init σ L p hbar) r :=
  (rfl)

/-- Explicit algebraic formula `ψ₁(r, 0) = (1 / σ²) (-x + i z) ψ₀(r, 0)` (`(3.4)`). -/
theorem psi1Init_eq (σ L p hbar : ℝ) (r : Euclid3) :
    psi1Init σ L p hbar r =
      (1 / (σ : ℂ) ^ 2) * (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ)) * psi0Init σ L p hbar r := by
  rw [psi1Init_apply, fderiv_psi0Init_single σ L p hbar r 0 (Or.inl rfl),
    fderiv_psi0Init_single σ L p hbar r 2 (Or.inr rfl)]
  ring

/-- `psi1Init σ L p hbar` is smooth (and analytic) of arbitrary order `k : WithTop ℕ∞`. -/
theorem contDiff_psi1Init (σ L p hbar : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (psi1Init σ L p hbar) := by
  have hEq : psi1Init σ L p hbar = fun r : Euclid3 ↦
      (1 / (σ : ℂ) ^ 2) * (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ)) * psi0Init σ L p hbar r := by
    ext r; exact psi1Init_eq σ L p hbar r
  rw [hEq]
  exact (contDiff_const.mul ((contDiff_coordC 0 k).neg.add
    (contDiff_const.mul (contDiff_coordC 2 k)))).mul (contDiff_psi0Init σ L p hbar k)

/-- Polar-coordinate expression `ψ₁(r, 0) = (1 / σ²) ρ e^{iθ} ψ₀(r, 0)` for
`(-x, z) = (ρ cos θ, ρ sin θ)` (`(3.4)`). -/
theorem psi1Init_polar (σ L p hbar : ℝ) {r : Euclid3} {ρ θ : ℝ}
    (hx : -r 0 = ρ * Real.cos θ) (hz : r 2 = ρ * Real.sin θ) :
    psi1Init σ L p hbar r =
      (1 / (σ : ℂ) ^ 2) * (ρ : ℂ) * Complex.exp (Complex.I * θ) * psi0Init σ L p hbar r := by
  rw [psi1Init_eq]
  have hpol : -(r 0 : ℂ) + Complex.I * (r 2 : ℂ) = (ρ : ℂ) * Complex.exp (Complex.I * θ) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hxC : -(r 0 : ℂ) = (ρ : ℂ) * (Real.cos θ : ℂ) := by exact_mod_cast hx
    have hzC : (r 2 : ℂ) = (ρ : ℂ) * (Real.sin θ : ℂ) := by exact_mod_cast hz
    rw [hxC, hzC]
    ring
  rw [hpol]
  ring

/-- Canonical polar-coordinate form of `psi1Init` with `ρ = √(x² + z²)` and
`θ = arg (-x + i z)` (`(3.4)`). -/
theorem psi1Init_polar_arg (σ L p hbar : ℝ) (r : Euclid3) :
    let ρ := Real.sqrt (r 0 ^ 2 + r 2 ^ 2)
    let θ := Complex.arg (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ))
    psi1Init σ L p hbar r =
      (1 / (σ : ℂ) ^ 2) * (ρ : ℂ) * Complex.exp (Complex.I * θ) * psi0Init σ L p hbar r := by
  intro ρ θ
  rw [psi1Init_eq]
  set w : ℂ := -(r 0 : ℂ) + Complex.I * (r 2 : ℂ)
  have hnorm : ‖w‖ = ρ := by
    have hns : Complex.normSq w = r 0 ^ 2 + r 2 ^ 2 := by
      simp [w, Complex.normSq_apply]; ring
    rw [Complex.norm_def, hns]
  have hw : (ρ : ℂ) * Complex.exp (Complex.I * θ) = w := by
    rw [← hnorm, mul_comm Complex.I (θ : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I w
  rw [← hw]
  ring

/-- The initial vortex wavefunction is an eigenstate of `L_y` with eigenvalue `ħ` (`(3.4)`). -/
theorem angMomY_psi1Init (σ L p hbar : ℝ) (r : Euclid3) :
    angMomY hbar (psi1Init σ L p hbar) r = (hbar : ℂ) * psi1Init σ L p hbar r := by
  have hcomm := commutator_angMomY_ladderOp hbar
    ((contDiff_psi0Init σ L p hbar 2).contDiffAt (x := r))
  have hzero : ladderOp (angMomY hbar (psi0Init σ L p hbar)) r = 0 := by
    have hEq : angMomY hbar (psi0Init σ L p hbar) = fun _ ↦ 0 := by
      ext y; exact angMomY_psi0Init σ L p hbar y
    rw [hEq]
    simp [ladderOp_apply]
  have hlad : psi1Init σ L p hbar = ladderOp (psi0Init σ L p hbar) := rfl
  rw [hlad, ← sub_zero (angMomY hbar (ladderOp (psi0Init σ L p hbar)) r), ← hzero, hcomm]

/-- `psi1Init` vanishes along the `y`-axis (`x = 0, z = 0`) (`(3.4)`). -/
theorem psi1Init_nodalAxis (σ L p hbar : ℝ) {r : Euclid3} (hx : r 0 = 0) (hz : r 2 = 0) :
    psi1Init σ L p hbar r = 0 := by
  rw [psi1Init_eq, hx, hz]; simp

/-- For `σ ≠ 0` and `L ≠ 0`, `psi1Init` vanishes if and only if `x = 0` and `z = 0`. -/
theorem psi1Init_eq_zero_iff {σ L : ℝ} (hσ : σ ≠ 0) (hL : L ≠ 0) (p hbar : ℝ) (r : Euclid3) :
    psi1Init σ L p hbar r = 0 ↔ r 0 = 0 ∧ r 2 = 0 := by
  constructor
  · intro h
    rw [psi1Init_eq] at h
    have hc_pos : 0 < Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
    have hpsi0_ne : psi0Init σ L p hbar r ≠ 0 := by
      rw [psi0Init_apply]
      exact mul_ne_zero
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'))
        (Complex.exp_ne_zero _)
    have hsig_ne : (1 / (σ : ℂ) ^ 2) ≠ 0 :=
      div_ne_zero one_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ))
    have hfac : -(r 0 : ℂ) + Complex.I * (r 2 : ℂ) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hsig_ne
      · exact absurd h2 hpsi0_ne
    have hre := congrArg Complex.re hfac
    have him := congrArg Complex.im hfac
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.zero_re,
      neg_eq_zero, Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im, one_mul, zero_add,
      Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨hx, hz⟩
    exact psi1Init_nodalAxis σ L p hbar hx hz

private theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

private theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = 1 / (2 * b) * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2))
      (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-b))
    refine ((hasDerivAt_id x).mul h1.exp).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hf := integrable_mul_exp_neg_mul_sq hb
  have hf' : Integrable (fun x : ℝ ↦
      Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul (2 * b))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  rw [integral_sub (integrable_exp_neg_mul_sq hb)
      ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul (2 * b)),
    integral_const_mul, integral_gaussian b, sub_eq_zero] at hzero
  have hb2 : 2 * b ≠ 0 := by positivity
  have h1 : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := hzero.symm
  rw [one_div, inv_mul_eq_div, eq_div_iff hb2, mul_comm, h1]

private noncomputable def psi1TermX (σ L : ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => (σ ^ 4 * Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
      (x ^ 2 * Real.exp (-(1 / σ ^ 2) * x ^ 2))
  | 1 => Real.exp (-(1 / L ^ 2) * x ^ 2)
  | 2 => Real.exp (-(1 / σ ^ 2) * x ^ 2)

private noncomputable def psi1TermZ (σ L : ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => (σ ^ 4 * Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
      Real.exp (-(1 / σ ^ 2) * x ^ 2)
  | 1 => Real.exp (-(1 / L ^ 2) * x ^ 2)
  | 2 => x ^ 2 * Real.exp (-(1 / σ ^ 2) * x ^ 2)

private theorem integrable_psi1TermX {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (i : Fin 3) :
    Integrable (psi1TermX σ L i) := by
  fin_cases i
  · exact (integrable_sq_mul_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).const_mul _
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / L ^ 2)
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)

private theorem integrable_psi1TermZ {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (i : Fin 3) :
    Integrable (psi1TermZ σ L i) := by
  fin_cases i
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).const_mul _
  · exact integrable_exp_neg_mul_sq (by positivity : 0 < 1 / L ^ 2)
  · exact integrable_sq_mul_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)

private theorem normSq_psi1Init_split (σ L p hbar : ℝ) (v : Fin 3 → ℝ) :
    ‖psi1Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 =
      (∏ i : Fin 3, psi1TermX σ L i (v i)) + (∏ i : Fin 3, psi1TermZ σ L i (v i)) := by
  have h1 : ‖psi1Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 =
      (1 / σ ^ 4) * (v 0 ^ 2 + v 2 ^ 2) * ‖psi0Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 := by
    rw [psi1Init_eq, norm_mul, norm_mul, mul_pow, mul_pow]
    have ha : ‖(1 / (σ : ℂ) ^ 2)‖ ^ 2 = 1 / σ ^ 4 := by
      have hEq : (1 / (σ : ℂ) ^ 2) = ((1 / σ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hEq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hb : ‖-((v 0 : ℂ)) + Complex.I * (v 2 : ℂ)‖ ^ 2 = v 0 ^ 2 + v 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; ring
    rw [ha, hb]
  rw [h1, normSq_psi0Init_prod σ L p hbar v]
  simp only [Fin.prod_univ_three, psi0Factor, psi1TermX, psi1TermZ]
  ring

/-- `‖psi1Init σ L p hbar ·‖ ^ 2` is integrable on `Euclid3` for `0 < σ` and `0 < L`. -/
theorem integrable_normSq_psi1Init {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (p hbar : ℝ) :
    Integrable (fun r : Euclid3 ↦ ‖psi1Init σ L p hbar r‖ ^ 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦ ‖psi1Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2)
  simp_rw [normSq_psi1Init_split σ L p hbar]
  exact (Integrable.fintype_prod (integrable_psi1TermX hσ hL)).add
    (Integrable.fintype_prod (integrable_psi1TermZ hσ hL))

private theorem integral_sq_mul_gaussian_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / a ^ 2) * x ^ 2) =
      (a ^ 3 / 2) * Real.sqrt Real.pi := by
  rw [integral_sq_mul_exp_neg_mul_sq (by positivity : 0 < 1 / a ^ 2), div_div_eq_mul_div,
    div_one, sqrt_pi_mul_sq ha]
  field_simp [ha.ne']

/-- `L²`-norm of `psi1Init`: `∫ r, ‖ψ₁(r, 0)‖² = 1 / σ²` for `0 < σ` and `0 < L` (`(3.4)`). -/
theorem integral_normSq_psi1Init {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (p hbar : ℝ) :
    ∫ r : Euclid3, ‖psi1Init σ L p hbar r‖ ^ 2 = 1 / σ ^ 2 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ, ‖psi1Init σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 = 1 / σ ^ 2
  simp_rw [normSq_psi1Init_split σ L p hbar]
  have hf1 : Integrable (fun v : Fin 3 → ℝ ↦ ∏ i : Fin 3, psi1TermX σ L i (v i)) volume :=
    Integrable.fintype_prod (integrable_psi1TermX hσ hL)
  have hf2 : Integrable (fun v : Fin 3 → ℝ ↦ ∏ i : Fin 3, psi1TermZ σ L i (v i)) volume :=
    Integrable.fintype_prod (integrable_psi1TermZ hσ hL)
  have hprod1 := integral_fintype_prod_volume_eq_prod (f := psi1TermX σ L)
  have hprod2 := integral_fintype_prod_volume_eq_prod (f := psi1TermZ σ L)
  rw [integral_add hf1 hf2, hprod1, hprod2, Fin.prod_univ_three, Fin.prod_univ_three]
  dsimp only [psi1TermX, psi1TermZ]
  rw [integral_const_mul, integral_const_mul, integral_sq_mul_gaussian_inv_sq hσ,
    integral_gaussian_inv_sq hσ, integral_gaussian_inv_sq hL, sqrt_pi_mul_sq hL]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hσ.ne', hL.ne', hpi]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ### 3. Propagator Coefficients (`(3.6)`, `(3.9)`) and Evolved States (`(3.5)`, `(3.8)`) -/

/-- Combined propagator and normalization prefactor `N` (`(3.6)`). -/
noncomputable def propNormN (m ω σ L hbar t : ℝ) : ℂ :=
  ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
    ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
    (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹

/-- Unapplied definition of `propNormN`. -/
theorem propNormN_def : propNormN = fun (m ω σ L hbar t : ℝ) ↦
    ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
      ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ := (rfl)

/-- Evaluation formula for `propNormN`. -/
@[simp]
theorem propNormN_apply (m ω σ L hbar t : ℝ) : propNormN m ω σ L hbar t =
    ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
      ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ := (rfl)

/-- Linear Gaussian exponent coefficient `α_x` (`(3.6)`). -/
noncomputable def alphaX (m ω hbar t : ℝ) (r : Euclid3) : ℂ :=
  -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 0 : ℂ)) -
    Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 1 : ℂ)

/-- Unapplied definition of `alphaX`. -/
theorem alphaX_def (m ω hbar t : ℝ) : alphaX m ω hbar t = fun r : Euclid3 ↦
    -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 0 : ℂ)) -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 1 : ℂ) := (rfl)

/-- Evaluation formula for `alphaX`. -/
@[simp]
theorem alphaX_apply (m ω hbar t : ℝ) (r : Euclid3) : alphaX m ω hbar t r =
    -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 0 : ℂ)) -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 1 : ℂ) := (rfl)

/-- Linear Gaussian exponent coefficient `α_y` (`(3.6)`). -/
noncomputable def alphaY (m ω R hbar t : ℝ) (r : Euclid3) : ℂ :=
  -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 1 : ℂ)) +
    Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 0 : ℂ) +
    Complex.I * (m : ℂ) * (ω : ℂ) * (R : ℂ) / (hbar : ℂ)

/-- Unapplied definition of `alphaY`. -/
theorem alphaY_def (m ω R hbar t : ℝ) : alphaY m ω R hbar t = fun r : Euclid3 ↦
    -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 1 : ℂ)) +
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 0 : ℂ) +
      Complex.I * (m : ℂ) * (ω : ℂ) * (R : ℂ) / (hbar : ℂ) := (rfl)

/-- Evaluation formula for `alphaY`. -/
@[simp]
theorem alphaY_apply (m ω R hbar t : ℝ) (r : Euclid3) : alphaY m ω R hbar t r =
    -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * (r 1 : ℂ)) +
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 0 : ℂ) +
      Complex.I * (m : ℂ) * (ω : ℂ) * (R : ℂ) / (hbar : ℂ) := (rfl)

/-- Linear Gaussian exponent coefficient `α_z` (`(3.6)`). -/
noncomputable def alphaZ (m hbar t : ℝ) (r : Euclid3) : ℂ :=
  -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ))

/-- Unapplied definition of `alphaZ`. -/
theorem alphaZ_def (m hbar t : ℝ) : alphaZ m hbar t = fun r : Euclid3 ↦
    -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ)) := (rfl)

/-- Evaluation formula for `alphaZ`. -/
@[simp]
theorem alphaZ_apply (m hbar t : ℝ) (r : Euclid3) : alphaZ m hbar t r =
    -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ)) := (rfl)

/-- Inverse quadratic Gaussian coefficient `β_x` (`(3.6)`). -/
noncomputable def betaX (m ω σ hbar t : ℝ) : ℂ :=
  (((σ : ℂ) ^ 2)⁻¹ -
    Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹

/-- Unapplied definition of `betaX`. -/
theorem betaX_def : betaX = fun (m ω σ hbar t : ℝ) ↦
    (((σ : ℂ) ^ 2)⁻¹ -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹ := (rfl)

/-- Evaluation formula for `betaX`. -/
@[simp]
theorem betaX_apply (m ω σ hbar t : ℝ) : betaX m ω σ hbar t =
    (((σ : ℂ) ^ 2)⁻¹ -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹ := (rfl)

/-- Inverse quadratic Gaussian coefficient `β_y` (`(3.6)`). -/
noncomputable def betaY (m ω L hbar t : ℝ) : ℂ :=
  (((L : ℂ) ^ 2)⁻¹ -
    Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹

/-- Unapplied definition of `betaY`. -/
theorem betaY_def : betaY = fun (m ω L hbar t : ℝ) ↦
    (((L : ℂ) ^ 2)⁻¹ -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹ := (rfl)

/-- Evaluation formula for `betaY`. -/
@[simp]
theorem betaY_apply (m ω L hbar t : ℝ) : betaY m ω L hbar t =
    (((L : ℂ) ^ 2)⁻¹ -
      Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)))⁻¹ := (rfl)

/-- Repaired inverse quadratic Gaussian coefficient `β_z = (1/σ² - i m / (ħ t))⁻¹` (`(3.6)`). -/
noncomputable def betaZ (m σ hbar t : ℝ) : ℂ :=
  (((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹

/-- Unapplied definition of `betaZ`. -/
theorem betaZ_def : betaZ = fun (m σ hbar t : ℝ) ↦
    (((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹ := (rfl)

/-- Evaluation formula for `betaZ`. -/
@[simp]
theorem betaZ_apply (m σ hbar t : ℝ) : betaZ m σ hbar t =
    (((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹ := (rfl)

private theorem re_of_real_sub_I_mul (a b : ℝ) :
    ((a : ℂ) - Complex.I * (b : ℂ)).re = a := by
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]

private theorem im_of_real_sub_I_mul (a b : ℝ) :
    ((a : ℂ) - Complex.I * (b : ℂ)).im = -b := by
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_sub]
  ring

private theorem re_inv_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hz)

/-- Real part of `(betaX m ω σ hbar t)⁻¹` is `(σ ^ 2)⁻¹`. -/
theorem re_inv_betaX (m ω σ hbar t : ℝ) :
    (betaX m ω σ hbar t)⁻¹.re = (σ ^ 2)⁻¹ := by
  rw [betaX_apply, inv_inv, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) * (ω : ℂ) /
        (2 * (hbar : ℂ)) * ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) =
      (((σ ^ 2)⁻¹ : ℝ) : ℂ) -
        Complex.I * ((m * ω / (2 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) : ℝ) : ℂ)
      by push_cast; ring]
  exact re_of_real_sub_I_mul _ _

/-- Real part of `(betaY m ω L hbar t)⁻¹` is `(L ^ 2)⁻¹`. -/
theorem re_inv_betaY (m ω L hbar t : ℝ) :
    (betaY m ω L hbar t)⁻¹.re = (L ^ 2)⁻¹ :=
  re_inv_betaX m ω L hbar t

/-- Real part of `(betaZ m σ hbar t)⁻¹` is `(σ ^ 2)⁻¹`. -/
theorem re_inv_betaZ (m σ hbar t : ℝ) :
    (betaZ m σ hbar t)⁻¹.re = (σ ^ 2)⁻¹ := by
  rw [betaZ_apply, inv_inv, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) =
      (((σ ^ 2)⁻¹ : ℝ) : ℂ) - Complex.I * ((m / (hbar * t) : ℝ) : ℂ) by push_cast; ring]
  exact re_of_real_sub_I_mul _ _

/-- Positivity `0 < (betaX m ω σ hbar t).re` for `0 < σ`. -/
theorem re_betaX_pos (m ω : ℝ) {σ : ℝ} (hσ : 0 < σ) (hbar t : ℝ) :
    0 < (betaX m ω σ hbar t).re := by
  have h1 : 0 < (betaX m ω σ hbar t)⁻¹.re := by rw [re_inv_betaX]; positivity
  simpa only [inv_inv] using re_inv_pos_of_re_pos h1

/-- Positivity `0 < (betaY m ω L hbar t).re` for `0 < L`. -/
theorem re_betaY_pos (m ω : ℝ) {L : ℝ} (hL : 0 < L) (hbar t : ℝ) :
    0 < (betaY m ω L hbar t).re :=
  re_betaX_pos m ω hL hbar t

/-- Positivity `0 < (betaZ m σ hbar t).re` for `0 < σ`. -/
theorem re_betaZ_pos (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (hbar t : ℝ) :
    0 < (betaZ m σ hbar t).re := by
  have h1 : 0 < (betaZ m σ hbar t)⁻¹.re := by rw [re_inv_betaZ]; positivity
  simpa only [inv_inv] using re_inv_pos_of_re_pos h1

/-- `betaX m ω σ hbar t` is nonzero for `0 < σ`. -/
theorem betaX_ne_zero (m ω : ℝ) {σ : ℝ} (hσ : 0 < σ) (hbar t : ℝ) :
    betaX m ω σ hbar t ≠ 0 :=
  fun h0 ↦ by have hp := re_betaX_pos m ω hσ hbar t; rw [h0] at hp; simp at hp

/-- `betaY m ω L hbar t` is nonzero for `0 < L`. -/
theorem betaY_ne_zero (m ω : ℝ) {L : ℝ} (hL : 0 < L) (hbar t : ℝ) :
    betaY m ω L hbar t ≠ 0 :=
  betaX_ne_zero m ω hL hbar t

/-- `betaZ m σ hbar t` is nonzero for `0 < σ`. -/
theorem betaZ_ne_zero (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (hbar t : ℝ) :
    betaZ m σ hbar t ≠ 0 :=
  fun h0 ↦ by have hp := re_betaZ_pos m hσ hbar t; rw [h0] at hp; simp at hp

/-- Evolved perpendicular Gaussian state `ψ₀(r, t)` (`(3.5)`), using the product of principal
square roots `(2π β_x)^(1/2) (2π β_y)^(1/2) (2π β_z)^(1/2)`. -/
noncomputable def psi0Evolved (m ω R σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  propNormN m ω σ L hbar t *
    Complex.exp
      (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
        Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)) *
    Complex.exp
      ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2)

/-- Unapplied definition of `psi0Evolved`. -/
theorem psi0Evolved_def (m ω R σ L hbar t : ℝ) : psi0Evolved m ω R σ L hbar t = fun r : Euclid3 ↦
    propNormN m ω σ L hbar t *
      Complex.exp (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
        Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) *
      ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)) *
      Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2) := (rfl)

/-- Evaluation formula for `psi0Evolved`. -/
theorem psi0Evolved_apply (m ω R σ L hbar t : ℝ) (r : Euclid3) :
    psi0Evolved m ω R σ L hbar t r = propNormN m ω σ L hbar t *
      Complex.exp (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
        Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) *
      ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)) *
      Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2) := (rfl)

/-- Unsimplified vortex prefactor `-β_x α_x + i β_z α_z` (`(3.8)`). -/
noncomputable def vortexFactorRaw (m ω σ hbar t : ℝ) (r : Euclid3) : ℂ :=
  -(betaX m ω σ hbar t * alphaX m ω hbar t r) + Complex.I * betaZ m σ hbar t * alphaZ m hbar t r

/-- Unapplied definition of `vortexFactorRaw`. -/
theorem vortexFactorRaw_def (m ω σ hbar t : ℝ) : vortexFactorRaw m ω σ hbar t = fun r : Euclid3 ↦
    -(betaX m ω σ hbar t * alphaX m ω hbar t r) +
      Complex.I * betaZ m σ hbar t * alphaZ m hbar t r := (rfl)

/-- Evaluation formula for `vortexFactorRaw`. -/
theorem vortexFactorRaw_apply (m ω σ hbar t : ℝ) (r : Euclid3) :
    vortexFactorRaw m ω σ hbar t r =
      -(betaX m ω σ hbar t * alphaX m ω hbar t r) +
        Complex.I * betaZ m σ hbar t * alphaZ m hbar t r := (rfl)

/-- Smooth vortex factor `f(r, t)` on the right-hand side of `(3.9)`. -/
noncomputable def vortexFactor (m ω σ hbar t : ℝ) (r : Euclid3) : ℂ :=
  ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) /
      ((Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
        (Real.cos (ω / 2 * t) : ℂ)) +
    Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)))

/-- Unapplied definition of `vortexFactor`. -/
theorem vortexFactor_def (m ω σ hbar t : ℝ) : vortexFactor m ω σ hbar t = fun r : Euclid3 ↦
    ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) /
        ((Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
          (Real.cos (ω / 2 * t) : ℂ)) +
      Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2))) := (rfl)

/-- Evaluation formula for `vortexFactor`. -/
@[simp]
theorem vortexFactor_apply (m ω σ hbar t : ℝ) (r : Euclid3) : vortexFactor m ω σ hbar t r =
    ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) /
        ((Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
          (Real.cos (ω / 2 * t) : ℂ)) +
      Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2))) := (rfl)

/-- Evolved vortex state `ψ₁(r, t) = (-β_x α_x + i β_z α_z) (1 / σ²) ψ₀(r, t)` (`(3.8)`). -/
noncomputable def psi1Evolved (m ω R σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  vortexFactorRaw m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ * psi0Evolved m ω R σ L hbar t r

/-- Unapplied definition of `psi1Evolved`. -/
theorem psi1Evolved_def (m ω R σ L hbar t : ℝ) : psi1Evolved m ω R σ L hbar t = fun r : Euclid3 ↦
    vortexFactorRaw m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ * psi0Evolved m ω R σ L hbar t r := (rfl)

/-- Evaluation formula for `psi1Evolved`. -/
theorem psi1Evolved_apply (m ω R σ L hbar t : ℝ) (r : Euclid3) :
    psi1Evolved m ω R σ L hbar t r =
      vortexFactorRaw m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ *
        psi0Evolved m ω R σ L hbar t r := (rfl)

/-! ### 4. Parallel Propagation States (`(3.13)`–`(3.15)`) -/

/-- Initial normalized Gaussian wavefunction propagating parallel to the magnetic field
(`(3.13)`). -/
noncomputable def psi0ParallelInit (σ L p hbar : ℝ) (r : Euclid3) : ℂ :=
  (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
    Complex.exp
      (-(((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
        (r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ))

/-- Unapplied definition of `psi0ParallelInit`. -/
theorem psi0ParallelInit_def (σ L p hbar : ℝ) : psi0ParallelInit σ L p hbar = fun r : Euclid3 ↦
    (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
      Complex.exp
        (-(((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
          (r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
          Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ)) := (rfl)

/-- Evaluation formula for `psi0ParallelInit`. -/
@[simp]
theorem psi0ParallelInit_apply (σ L p hbar : ℝ) (r : Euclid3) :
    psi0ParallelInit σ L p hbar r =
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
        Complex.exp
          (-(((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
            (r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ)) := (rfl)

/-- `psi0ParallelInit σ L p hbar` is smooth (and analytic) of arbitrary order `k : WithTop ℕ∞`. -/
theorem contDiff_psi0ParallelInit (σ L p hbar : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (psi0ParallelInit σ L p hbar) := by
  let swapYZ : Euclid3 ≃ₗᵢ[ℝ] Euclid3 :=
    { toLinearEquiv :=
        { toFun := fun r ↦ !₂[r 0, r 2, r 1]
          invFun := fun r ↦ !₂[r 0, r 2, r 1]
          left_inv := fun r ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun r ↦ by ext i; fin_cases i <;> rfl
          map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
      norm_map' := fun r ↦ by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        ring_nf }
  have hEq : psi0ParallelInit σ L p hbar = fun r ↦ psi0Init σ L p hbar (swapYZ r) := by
    ext r; simp [psi0ParallelInit_apply, psi0Init_apply, swapYZ]
  rw [hEq]
  exact (contDiff_psi0Init σ L p hbar k).comp swapYZ.contDiff

private noncomputable def psi0ParallelFactor (σ L : ℝ) (i : Fin 3) (x : ℝ) : ℝ :=
  match i with
  | 0 => (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * Real.exp (-(1 / σ ^ 2) * x ^ 2)
  | 1 => Real.exp (-(1 / σ ^ 2) * x ^ 2)
  | 2 => Real.exp (-(1 / L ^ 2) * x ^ 2)

private theorem normSq_psi0ParallelInit_prod (σ L p hbar : ℝ) (v : Fin 3 → ℝ) :
    ‖psi0ParallelInit σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 =
      ∏ i : Fin 3, psi0ParallelFactor σ L i (v i) := by
  have hc_nn : 0 ≤ Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  rw [psi0ParallelInit_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn, Complex.norm_exp,
    ← Real.exp_nat_mul]
  have hEq :
      -(((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
          (v 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) + Complex.I / (hbar : ℂ) * (p : ℂ) * (v 2 : ℂ) =
        (((-(v 0 ^ 2 + v 1 ^ 2) / (2 * σ ^ 2) - v 2 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ)) +
          Complex.I * ((p * v 2 / hbar : ℝ) : ℂ) := by
    push_cast; ring
  rw [hEq]
  have hre :
      ((((-(v 0 ^ 2 + v 1 ^ 2) / (2 * σ ^ 2) - v 2 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ)) +
          Complex.I * ((p * v 2 / hbar : ℝ) : ℂ)).re =
        -(v 0 ^ 2 + v 1 ^ 2) / (2 * σ ^ 2) - v 2 ^ 2 / (2 * L ^ 2) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  rw [hre, Fin.prod_univ_three]
  simp only [psi0ParallelFactor, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `L²`-normalization of `psi0ParallelInit`: `∫ r, ‖ψ₀∥(r, 0)‖² = 1` (`(3.13)`). -/
theorem integral_normSq_psi0ParallelInit {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) (p hbar : ℝ) :
    ∫ r : Euclid3, ‖psi0ParallelInit σ L p hbar r‖ ^ 2 = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ, ‖psi0ParallelInit σ L p hbar (WithLp.toLp 2 v)‖ ^ 2 = 1
  simp_rw [normSq_psi0ParallelInit_prod σ L p hbar]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  dsimp only [psi0ParallelFactor]
  rw [integral_const_mul, integral_gaussian_inv_sq hσ, integral_gaussian_inv_sq hL]
  rw [show (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * (σ * Real.sqrt Real.pi) *
      (σ * Real.sqrt Real.pi) * (L * Real.sqrt Real.pi) =
      (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ * (σ * Real.sqrt Real.pi) ^ 2 *
        (L * Real.sqrt Real.pi) by ring]
  exact normSq_gaussian_prod_val hσ hL

/-- Repaired longitudinal inverse quadratic Gaussian coefficient `β_z = (1/L² - i m / (ħ t))⁻¹`
for parallel propagation (`(3.15)`). -/
noncomputable def betaZParallel (m L hbar t : ℝ) : ℂ :=
  (((L : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹

/-- Unapplied definition of `betaZParallel`. -/
theorem betaZParallel_def : betaZParallel = fun (m L hbar t : ℝ) ↦
    (((L : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹ := (rfl)

/-- Evaluation formula for `betaZParallel`. -/
@[simp]
theorem betaZParallel_apply (m L hbar t : ℝ) : betaZParallel m L hbar t =
    (((L : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))⁻¹ := (rfl)

/-- `betaZParallel m L hbar t` agrees with `betaZ m L hbar t`. -/
theorem betaZParallel_eq_betaZ (m L hbar t : ℝ) :
    betaZParallel m L hbar t = betaZ m L hbar t := (rfl)

/-- Positivity `0 < (betaZParallel m L hbar t).re` for `0 < L`. -/
theorem re_betaZParallel_pos (m : ℝ) {L : ℝ} (hL : 0 < L) (hbar t : ℝ) :
    0 < (betaZParallel m L hbar t).re :=
  re_betaZ_pos m hL hbar t

/-- Repaired evolved parallel Gaussian state `ψ₀(r, t)` (`(3.14)`), including the `1/2` factor on
`β_z (m / (ħ t))² (z - p t / m)²` and repaired `betaZParallel`. -/
noncomputable def psi0ParallelEvolved (m ω σ L p hbar t : ℝ) (r : Euclid3) : ℂ :=
  propNormN m ω σ L hbar t *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ)) *
    Complex.exp
      ((Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
        (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
          ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2) *
        ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) -
      (2 : ℂ)⁻¹ * betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
        ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 +
      Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2)

/-- Unapplied definition of `psi0ParallelEvolved`. -/
theorem psi0ParallelEvolved_def (m ω σ L p hbar t : ℝ) :
    psi0ParallelEvolved m ω σ L p hbar t = fun r : Euclid3 ↦
      propNormN m ω σ L hbar t *
        ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ)) *
        Complex.exp ((Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
            ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
          (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
            ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) -
        (2 : ℂ)⁻¹ * betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
          ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 +
        Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2) := (rfl)

/-- Evaluation formula for `psi0ParallelEvolved`. -/
theorem psi0ParallelEvolved_apply (m ω σ L p hbar t : ℝ) (r : Euclid3) :
    psi0ParallelEvolved m ω σ L p hbar t r = propNormN m ω σ L hbar t *
      ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ)) *
      Complex.exp ((Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
        (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
          ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2) *
        ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) -
      (2 : ℂ)⁻¹ * betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
        ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 +
      Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2) := (rfl)

/-! ### 5. Errata Counterexamples (`(3.6)`, `(3.15)`, and Square-Root Branch Cut) -/

/-- Erratum for `(3.6)` and `(3.15)`: omitting `⁻¹` on `(1 / σ² - i m / (ħ t))` fails
to match the repaired `betaZ`, fails to match the quadratic `z'` exponent coefficient in `(3.5)`
and `(3.14)`, and fails to match the `z` term of `(3.9)` whenever `m, σ, hbar, t ≠ 0`. -/
theorem betaZ_3_6_missing_inv_counterexample {m σ hbar t : ℝ} (hm : m ≠ 0) (hσ : σ ≠ 0)
    (hhbar : hbar ≠ 0) (ht : t ≠ 0) :
    let betaZLit : ℂ := ((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ))
    betaZLit ≠ betaZ m σ hbar t ∧
      -(2 * betaZLit)⁻¹ ≠
        -((2 * (σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ))) ∧
      Complex.I * betaZLit * alphaZ m hbar t !₂[0, 0, 1] ≠
        vortexFactor m 1 σ hbar t !₂[0, 0, 1] := by
  intro betaZLit
  have him : betaZLit.im = -(m / (hbar * t)) := by
    rw [show betaZLit = (((σ ^ 2)⁻¹ : ℝ) : ℂ) - Complex.I * ((m / (hbar * t) : ℝ) : ℂ)
      by dsimp [betaZLit]; push_cast; ring]
    exact im_of_real_sub_I_mul _ _
  have him_ne : betaZLit.im ≠ 0 := by
    rw [him, neg_ne_zero]; exact div_ne_zero hm (mul_ne_zero hhbar ht)
  have h0 : betaZLit ≠ 0 := fun hz ↦ him_ne (by simp [hz])
  have hne : betaZLit ≠ betaZ m σ hbar t := by
    intro h
    have hsq : betaZLit ^ 2 = 1 := calc
      betaZLit ^ 2 = betaZLit * betaZLit := sq _
      _ = betaZLit * betaZ m σ hbar t := by rw [h]
      _ = betaZLit * betaZLit⁻¹ := by simp [betaZ_apply, betaZLit]
      _ = 1 := mul_inv_cancel₀ h0
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> exact him_ne (by simp [h1])
  refine ⟨hne, ?_, ?_⟩
  · intro h
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have h2 : (2 : ℂ) * (2 * betaZLit)⁻¹ = (2 : ℂ) *
        ((2 * (σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ))) := by
      linear_combination -2 * h
    have hL : (2 : ℂ) * (2 * betaZLit)⁻¹ = betaZLit⁻¹ := by field_simp [h0]
    have hR : (2 : ℂ) * ((2 * (σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ))) =
        betaZLit := by
      dsimp [betaZLit]; field_simp [hσC, hhbarC, htC]
    rw [hL, hR] at h2
    exact hne (by simpa [betaZ_apply, betaZLit] using h2.symm)
  · intro h
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have halp : alphaZ m hbar t !₂[0, 0, 1] = -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ))) := by
      simp [alphaZ_apply]
    have hvort : vortexFactor m 1 σ hbar t !₂[0, 0, 1] =
        Complex.I * betaZ m σ hbar t * alphaZ m hbar t !₂[0, 0, 1] := by
      rw [vortexFactor_apply, betaZ_apply, halp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero,
        mul_zero, add_zero, zero_div, Complex.ofReal_one]
      have hden1 : (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * (m : ℂ) * (σ : ℂ) ^ 2) ≠ 0 := by
        intro hz
        have hEq : (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * (m : ℂ) * (σ : ℂ) ^ 2) =
            ((1 : ℝ) : ℂ) - Complex.I * ((-(hbar * t / (m * σ ^ 2)) : ℝ) : ℂ) := by
          push_cast; field_simp [hmC, hσC]; ring_nf; simp [Complex.I_sq]; ring
        rw [hEq] at hz
        have hre := congrArg Complex.re hz
        rw [re_of_real_sub_I_mul] at hre
        norm_num at hre
      have hden2 : ((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) ≠ 0 := h0
      have hden3 : Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 - (hbar : ℂ) * (t : ℂ) ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz
        have hEq : (Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 - (hbar : ℂ) * (t : ℂ)).re =
            -(hbar * t) := by
          simp [Complex.mul_re, sq]
        rw [hEq, Complex.zero_re, neg_eq_zero] at hre
        exact mul_ne_zero hhbar ht hre
      have hden4 : (hbar : ℂ) * (t : ℂ) - Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 ≠ 0 := fun hz ↦
        hden3 (by linear_combination -hz)
      field_simp [hden1, hden2, hden3, hden4, hmC, hσC, hhbarC, htC]
      ring
    rw [hvort] at h
    have halp_ne : alphaZ m hbar t !₂[0, 0, 1] ≠ 0 := by
      rw [halp, neg_ne_zero]
      exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hmC) (mul_ne_zero hhbarC htC)
    exact hne (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ halp_ne h))

private theorem pi_div_three_lt_arg_of_re_pos_sqrt_three {z : ℂ} (hre : 0 < z.re)
    (him : Real.sqrt 3 * z.re < z.im) : Real.pi / 3 < z.arg := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have him_pos : 0 < z.im := lt_trans (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hre) him
  have hns : (2 * z.re) ^ 2 < ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h3 : (Real.sqrt 3 * z.re) ^ 2 = 3 * z.re ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hsq : 3 * z.re ^ 2 < z.im ^ 2 := by
      rw [← h3]
      exact sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg 3) hre.le]) him
    linarith
  have hnorm_gt : 2 * z.re < ‖z‖ := (sq_lt_sq₀ (by positivity) (norm_nonneg z)).mp hns
  have hcos_lt : Real.cos z.arg < Real.cos (Real.pi / 3) := by
    rw [Complex.cos_arg hz0, Real.cos_pi_div_three, div_lt_div_iff₀ (norm_pos_iff.mpr hz0) two_pos]
    linarith
  exact (Real.strictAntiOn_cos.lt_iff_gt
    ⟨Complex.arg_nonneg_iff.mpr him_pos.le, Complex.arg_le_pi z⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩).mp hcos_lt

private theorem re_cpow_half_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  by_cases hw : w = 0
  · subst hw; simp
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im]
    simp [Complex.log_im]; ring
  rw [him]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩)

private theorem sector_cpow_half {w : ℂ} (hre : 0 < w.re) (him : Real.sqrt 3 * w.re < w.im) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧ 0 < (w ^ (1 / 2 : ℂ)).im ∧
      (w ^ (1 / 2 : ℂ)).re ^ 2 < 3 * (w ^ (1 / 2 : ℂ)).im ^ 2 := by
  have him_pos : 0 < w.im := lt_trans (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hre) him
  have hsq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow w two_ne_zero
  set u : ℝ := (w ^ (1 / 2 : ℂ)).re
  set v : ℝ := (w ^ (1 / 2 : ℂ)).im
  have hre_sq : u ^ 2 - v ^ 2 = w.re := by
    simpa [u, v, sq, Complex.mul_re] using congrArg Complex.re hsq
  have him_sq : 2 * u * v = w.im := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im] at h; linarith
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le (re_cpow_half_nonneg w) with hu0 | hu_pos
    · exfalso; change 0 = u at hu0; rw [← hu0] at him_sq; simp at him_sq; linarith
    · exact hu_pos
  have hv_pos : 0 < v := by nlinarith
  have h3 : (Real.sqrt 3 * w.re) ^ 2 = 3 * w.re ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hcmp : 3 * (u ^ 2 - v ^ 2) ^ 2 < (2 * u * v) ^ 2 := by
    rw [hre_sq, him_sq, ← h3]
    exact sq_lt_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg 3) hre.le]) him
  have hfac : (3 * u ^ 2 - v ^ 2) * (u ^ 2 - 3 * v ^ 2) < 0 := by linarith
  have hpos1 : 0 < 3 * u ^ 2 - v ^ 2 := by nlinarith
  have hneg2 : u ^ 2 - 3 * v ^ 2 < 0 := by nlinarith
  exact ⟨hu_pos, hv_pos, by linarith⟩

private theorem prod_re_lt_zero_of_sector {z1 z2 z3 : ℂ}
    (h1 : 0 < z1.re ∧ 0 < z1.im ∧ z1.re ^ 2 < 3 * z1.im ^ 2)
    (h2 : 0 < z2.re ∧ 0 < z2.im ∧ z2.re ^ 2 < 3 * z2.im ^ 2)
    (h3 : 0 < z3.re ∧ 0 < z3.im ∧ z3.re ^ 2 < 3 * z3.im ^ 2) :
    (z1 * z2 * z3).re < 0 := by
  rcases h1 with ⟨h1r, h1i, h1s⟩
  rcases h2 with ⟨h2r, h2i, h2s⟩
  rcases h3 with ⟨h3r, h3i, h3s⟩
  have hreP : (z1 * z2 * z3).re =
      z1.re * z2.re * z3.re - z1.re * z2.im * z3.im - z1.im * z2.re * z3.im -
        z1.im * z2.im * z3.re := by
    simp only [Complex.mul_re, Complex.mul_im]; ring
  have h23 : z2.re * z3.re < 3 * (z2.im * z3.im) := by
    have hs : (z2.re * z3.re) ^ 2 < (3 * (z2.im * z3.im)) ^ 2 := calc
      (z2.re * z3.re) ^ 2 = z2.re ^ 2 * z3.re ^ 2 := by ring
      _ < (3 * z2.im ^ 2) * (3 * z3.im ^ 2) :=
        mul_lt_mul' h2s.le h3s (by positivity) (by positivity)
      _ = (3 * (z2.im * z3.im)) ^ 2 := by ring
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hs
  have h13 : z1.re * z3.re < 3 * (z1.im * z3.im) := by
    have hs : (z1.re * z3.re) ^ 2 < (3 * (z1.im * z3.im)) ^ 2 := calc
      (z1.re * z3.re) ^ 2 = z1.re ^ 2 * z3.re ^ 2 := by ring
      _ < (3 * z1.im ^ 2) * (3 * z3.im ^ 2) :=
        mul_lt_mul' h1s.le h3s (by positivity) (by positivity)
      _ = (3 * (z1.im * z3.im)) ^ 2 := by ring
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hs
  have h12 : z1.re * z2.re < 3 * (z1.im * z2.im) := by
    have hs : (z1.re * z2.re) ^ 2 < (3 * (z1.im * z2.im)) ^ 2 := calc
      (z1.re * z2.re) ^ 2 = z1.re ^ 2 * z2.re ^ 2 := by ring
      _ < (3 * z1.im ^ 2) * (3 * z2.im ^ 2) :=
        mul_lt_mul' h1s.le h2s (by positivity) (by positivity)
      _ = (3 * (z1.im * z2.im)) ^ 2 := by ring
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp hs
  nlinarith

/-- Erratum on the square-root branch cut in `(3.5)`, `(3.8)`, and `(3.14)`: at
`m = 2, ω = 2, σ = 1, L = 1, hbar = 1, t = π / 4`, we have `π < arg β_x + arg β_y + arg β_z`,
so the principal square root `((2π)³ β_x β_y β_z)^(1/2)` equals `-1` times the Gaussian integral
product `(2π β_x)^(1/2) (2π β_y)^(1/2) (2π β_z)^(1/2)`. -/
theorem sqrt_prod_branch_cut_example :
    let m : ℝ := 2
    let ω : ℝ := 2
    let σ : ℝ := 1
    let L : ℝ := 1
    let hbar : ℝ := 1
    let t : ℝ := Real.pi / 4
    let bx := betaX m ω σ hbar t
    let by_ := betaY m ω L hbar t
    let bz := betaZ m σ hbar t
    0 < m ∧ 0 < σ ∧ 0 < L ∧ 0 < hbar ∧ t ≠ 0 ∧ Real.sin (ω / 2 * t) ≠ 0 ∧
      Real.pi < bx.arg + by_.arg + bz.arg ∧
      ((2 * Real.pi) ^ 3 * bx * by_ * bz) ^ (1 / 2 : ℂ) =
        -((2 * Real.pi * bx) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * by_) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * bz) ^ (1 / 2 : ℂ)) := by
  intro m ω σ L hbar t bx by_ bz
  have ht_ne : t ≠ 0 := by dsimp [t]; positivity
  have hsin_eq : Real.sin (ω / 2 * t) = Real.sqrt 2 / 2 := by
    rw [show ω / 2 * t = Real.pi / 4 by dsimp [ω, t]; ring, Real.sin_pi_div_four]
  have hcos_eq : Real.cos (ω / 2 * t) = Real.sqrt 2 / 2 := by
    rw [show ω / 2 * t = Real.pi / 4 by dsimp [ω, t]; ring, Real.cos_pi_div_four]
  have hsin_ne : Real.sin (ω / 2 * t) ≠ 0 := by rw [hsin_eq]; positivity
  have hcot : (Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ) = 1 := by
    rw [hcos_eq, hsin_eq]; exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  have hbx_eq : bx = (1 / 5 : ℝ) + (2 / 5 : ℝ) * Complex.I := by
    dsimp [bx]; rw [betaX_apply, hcot]; dsimp [m, ω, σ, hbar]
    rw [show ((1 : ℂ) ^ 2)⁻¹ - Complex.I * 2 * 2 / (2 * 1) * 1 = (1 : ℂ) - 2 * Complex.I by ring]
    apply inv_eq_of_mul_eq_one_right
    ring_nf; simp [Complex.I_sq]; ring
  have hby_eq : by_ = bx := rfl
  set d : ℝ := 1 + (8 / Real.pi) ^ 2
  have hd_pos : 0 < d := by positivity
  have hbz_eq : bz = ((1 / d : ℝ) : ℂ) + (((8 / Real.pi) / d : ℝ) : ℂ) * Complex.I := by
    dsimp [bz]; rw [betaZ_apply]; dsimp [m, σ, hbar, t]
    have hsub : ((1 : ℂ) ^ 2)⁻¹ - Complex.I * (2 : ℂ) / ((1 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) =
        (1 : ℂ) - ((8 / Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]; ring
    rw [hsub]
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((1 : ℂ) - ((8 / Real.pi : ℝ) : ℂ) * Complex.I) *
        (((1 / d : ℝ) : ℂ) + (((8 / Real.pi) / d : ℝ) : ℂ) * Complex.I) =
        (((1 + (8 / Real.pi) ^ 2) / d : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hmul, show (1 + (8 / Real.pi) ^ 2) / d = 1 from div_self hd_pos.ne']
    exact Complex.ofReal_one
  have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hbx_re : 0 < bx.re := by rw [hbx_eq]; simp
  have hbx_im : Real.sqrt 3 * bx.re < bx.im := by rw [hbx_eq]; simp; nlinarith
  have hbz_re : 0 < bz.re := by rw [hbz_eq]; simp [hd_pos]
  have hbz_im : Real.sqrt 3 * bz.re < bz.im := by
    rw [hbz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add]
    have h8pi : (2 : ℝ) < 8 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    rw [mul_one_div, div_lt_div_iff_of_pos_right hd_pos]
    nlinarith
  have harg_x := pi_div_three_lt_arg_of_re_pos_sqrt_three hbx_re hbx_im
  have harg_y : Real.pi / 3 < by_.arg := by rw [hby_eq]; exact harg_x
  have harg_z := pi_div_three_lt_arg_of_re_pos_sqrt_three hbz_re hbz_im
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ht_ne, hsin_ne, by linarith, ?_⟩
  set wx : ℂ := 2 * Real.pi * bx
  set wy : ℂ := 2 * Real.pi * by_
  set wz : ℂ := 2 * Real.pi * bz
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hwx_re : 0 < wx.re := by simpa [wx, Complex.re_ofReal_mul] using mul_pos h2pi_pos hbx_re
  have hwx_im : Real.sqrt 3 * wx.re < wx.im := by
    have : wx.re = 2 * Real.pi * bx.re := by simp [wx]
    have : wx.im = 2 * Real.pi * bx.im := by simp [wx]
    nlinarith
  have hwz_re : 0 < wz.re := by simpa [wz, Complex.re_ofReal_mul] using mul_pos h2pi_pos hbz_re
  have hwz_im : Real.sqrt 3 * wz.re < wz.im := by
    have : wz.re = 2 * Real.pi * bz.re := by simp [wz]
    have : wz.im = 2 * Real.pi * bz.im := by simp [wz]
    nlinarith
  have hx_sec := sector_cpow_half hwx_re hwx_im
  have hy_sec : 0 < (wy ^ (1 / 2 : ℂ)).re ∧ 0 < (wy ^ (1 / 2 : ℂ)).im ∧
      (wy ^ (1 / 2 : ℂ)).re ^ 2 < 3 * (wy ^ (1 / 2 : ℂ)).im ^ 2 := by
    simpa [wy, hby_eq, wx] using hx_sec
  have hz_sec := sector_cpow_half hwz_re hwz_im
  set P : ℂ := wx ^ (1 / 2 : ℂ) * wy ^ (1 / 2 : ℂ) * wz ^ (1 / 2 : ℂ)
  set Q : ℂ := ((2 * Real.pi) ^ 3 * bx * by_ * bz) ^ (1 / 2 : ℂ)
  have hP_re : P.re < 0 := prod_re_lt_zero_of_sector hx_sec hy_sec hz_sec
  have hQ_re : 0 ≤ Q.re := re_cpow_half_nonneg _
  have hPQ_sq : Q ^ 2 = P ^ 2 := by
    have hw : (2 * (Real.pi : ℂ)) ^ 3 * bx * by_ * bz = wx * wy * wz := by
      simp [wx, wy, wz]; ring
    have hQ2 : Q ^ 2 = wx * wy * wz := by
      dsimp [Q]; rw [← hw, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero
    have hP2 : P ^ 2 = wx * wy * wz := by
      dsimp [P]
      rw [mul_pow, mul_pow, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
        Complex.cpow_nat_inv_pow wx two_ne_zero, Complex.cpow_nat_inv_pow wy two_ne_zero,
        Complex.cpow_nat_inv_pow wz two_ne_zero]
    rw [hQ2, hP2]
  have hmul0 : (Q - P) * (Q + P) = 0 := by linear_combination hPQ_sq
  rcases mul_eq_zero.mp hmul0 with hsub | hadd
  · exfalso; linarith [congrArg Complex.re (sub_eq_zero.mp hsub)]
  · exact eq_neg_of_add_eq_zero_left hadd

end Papers.arxiv_1202_5462

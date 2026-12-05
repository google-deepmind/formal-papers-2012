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

public import Papers.arxiv_1202_5462.GaussianOAMDefs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Vortex Factor Simplification and Heisenberg Picture

This module formalizes the algebraic vortex-factor reduction `(3.9)` and the Heisenberg-picture
ladder-operator analysis `(3.10)`–`(3.11)` of Section 4 of Gallatin and McMorran, *Propagation of
Vortex Electron Wave Functions in a Magnetic Field*, using standard Lean axioms:

1. Non-vanishing denominators and algebraic equivalence `(3.9)` between `vortexFactorRaw` and
   `vortexFactor`, evaluation at `t = 0`, and continuity at `t = 0`.
2. Symmetric-gauge Hamiltonian `hamiltonianPlus`, Heisenberg operators `heisenbergX`, `heisenbergZ`,
   and `heisenbergLadderOp` satisfying `dA/dt = -(i/ħ)[H_+, A]` (`(3.10)`–`(3.11)`), the Gaussian
   eigenfactor identity `(3.11)` cancelling `L` and `R`, and a general-state counterexample.
-/

public section

namespace Papers.arxiv_1202_5462

open scoped Topology
open Filter Laplacian

private theorem ofReal_add_I_mul_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
private theorem ofReal_add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp

private theorem continuousAt_vortexDenom (m ω σ hbar : ℝ) :
    ContinuousAt (fun t : ℝ ↦ (Real.sin (ω / 2 * t) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * t) : ℂ)) 0 := by
  fun_prop

/-! ### 1. Eq `(3.9)` Algebraic Simplification and Smooth Extension -/

/-- The transverse denominator `sin(ω t / 2) * (2ħ / (i m ω σ²)) - cos(ω t / 2)` in `(3.9)` is
nonzero whenever `0 < m`, `0 < σ`, and `0 < hbar`. -/
theorem vortexFactor_transverseDenom_ne_zero {m σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ω t : ℝ) :
    (Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
      (Real.cos (ω / 2 * t) : ℂ) ≠ 0 := by
  intro h0; by_cases hω : ω = 0
  · subst hω; simp at h0
  · have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    rw [show (Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
        (Real.cos (ω / 2 * t) : ℂ) = ((-Real.cos (ω / 2 * t) : ℝ) : ℂ) + Complex.I *
          ((-(Real.sin (ω / 2 * t) * (2 * hbar / (m * ω * σ ^ 2))) : ℝ) : ℂ) by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, hmC, hωC, hσC]; ring_nf; simp [Complex.I_sq]] at h0
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    rw [ofReal_add_I_mul_re, Complex.zero_re, neg_eq_zero] at hre
    rw [ofReal_add_I_mul_im, Complex.zero_im, neg_eq_zero] at him
    have hcs := Real.cos_sq_add_sin_sq (ω / 2 * t)
    rw [hre, (mul_eq_zero.mp him).resolve_right (by positivity)] at hcs; norm_num at hcs

/-- The axial dispersion denominator `1 - ħ t / (i m σ²)` in `(3.9)` is nonzero whenever `0 < m`
and `0 < σ`. -/
theorem vortexFactor_axialDenom_ne_zero {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hbar t : ℝ) :
    (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * m * σ ^ 2) ≠ 0 := by
  intro h0; have hmul := congrArg (fun z ↦ (z * (Complex.I * m * σ ^ 2)).im) h0
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (by simp [hm.ne', hσ.ne']), zero_mul, Complex.zero_im,
    show (Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 - (hbar : ℂ) * t).im = m * σ ^ 2 by simp [sq]] at hmul
  exact absurd hmul (by positivity)

/-- Algebraic equivalence between `vortexFactorRaw` (`(3.8)`) and `vortexFactor` (`(3.9)`)
whenever `0 < m`, `0 < σ`, `0 < hbar`, `t ≠ 0`, and `Real.sin (ω / 2 * t) ≠ 0`. -/
theorem vortexFactorRaw_eq_vortexFactor {m ω σ hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    vortexFactorRaw m ω σ hbar t r = vortexFactor m ω σ hbar t r := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  set S : ℂ := ((Real.sin (ω / 2 * t) : ℝ) : ℂ)
  set C : ℂ := ((Real.cos (ω / 2 * t) : ℝ) : ℂ)
  have hS_ne : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hbx_inv : ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m * ω / (2 * hbar) * (C / S) ≠ 0 := by
    have hre := re_inv_betaX m ω σ hbar t; rw [betaX_apply, inv_inv] at hre
    intro h0; rw [h0, Complex.zero_re] at hre; exact absurd hre (by positivity)
  have hbz_inv : ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m / (hbar * t) ≠ 0 := by
    have hre := re_inv_betaZ m σ hbar t; rw [betaZ_apply, inv_inv] at hre
    intro h0; rw [h0, Complex.zero_re] at hre; exact absurd hre (by positivity)
  rw [vortexFactorRaw_apply, vortexFactor_apply, betaX_apply, alphaX_apply, betaZ_apply,
    alphaZ_apply]
  change -((((σ : ℂ) ^ 2)⁻¹ - Complex.I * m * ω / (2 * hbar) * (C / S))⁻¹ *
      (-(Complex.I * m * ω / (2 * hbar) * (C / S) * (r 0 : ℂ)) -
      Complex.I * m * ω / (2 * hbar) * (r 1 : ℂ))) +
      Complex.I * (((σ : ℂ) ^ 2)⁻¹ - Complex.I * m / (hbar * t))⁻¹ *
        -(Complex.I * m / (hbar * t) * (r 2 : ℂ)) =
      (C * (r 0 : ℂ) + S * (r 1 : ℂ)) /
        (S * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - C) +
      Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)))
  congr 1
  · field_simp [hbx_inv, vortexFactor_transverseDenom_ne_zero hm hσ hhbar ω t,
      Complex.I_ne_zero, hmC, hωC, hσC, hhbarC, hS_ne]; ring
  · field_simp [hbz_inv, vortexFactor_axialDenom_ne_zero hm hσ hbar t, Complex.I_ne_zero, hmC,
      hσC, hhbarC, htC]; rw [← div_neg]; congr 2; ring

/-- Smooth evaluation of `vortexFactor` at `t = 0`: `f(r, 0) = -x + i z` (`(3.9)`). -/
theorem vortexFactor_zero (m ω σ hbar : ℝ) (r : Euclid3) :
    vortexFactor m ω σ hbar 0 r = -(r 0 : ℂ) + Complex.I * (r 2 : ℂ) := by
  rw [vortexFactor_apply]; simp [div_neg]

/-- Continuity of `t ↦ vortexFactor m ω σ hbar t r` at `t = 0`. -/
theorem continuousAt_vortexFactor_zero (m ω σ hbar : ℝ) (r : Euclid3) :
    ContinuousAt (fun t ↦ vortexFactor m ω σ hbar t r) 0 := by
  have hd1 : ((Real.sin (ω / 2 * 0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * 0) : ℂ)) ≠ 0 := by simp
  have h1 := ContinuousAt.div (f := fun t : ℝ ↦ (Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) +
      (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ))
      (by fun_prop) (continuousAt_vortexDenom m ω σ hbar) hd1
  have h2 : ContinuousAt (fun t : ℝ ↦
      Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)))) 0 :=
    continuousAt_const.mul (ContinuousAt.div continuousAt_const (by fun_prop) (by simp))
  exact (h1.add h2).congr
    (Filter.Eventually.of_forall fun t ↦ (vortexFactor_apply m ω σ hbar t r).symm)

/-- Evolved vortex state `psi1Evolved` expressed via `vortexFactor` (`(3.8)`–`(3.9)`). -/
theorem psi1Evolved_eq_vortexFactor {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    psi1Evolved m ω R σ L hbar t r =
      vortexFactor m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ * psi0Evolved m ω R σ L hbar t r := by
  rw [psi1Evolved_apply, vortexFactorRaw_eq_vortexFactor hm hσ hhbar ht hsin r]

/-! ### 2. Heisenberg Picture (`(3.10)`–`(3.11)`) -/

/-- Symmetric-gauge Hamiltonian
`H_+ φ r = -(ħ² / (2m)) Δ φ r + (ω / 2) L_z φ r + (1/8) m ω² (x² + y²) φ r`. -/
noncomputable def hamiltonianPlus (m ω hbar : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  -(hbar ^ 2 / (2 * m) : ℂ) * Δ φ r + (ω / 2 : ℂ) * angMomZ hbar φ r +
    (1 / 8 * m * ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * φ r

/-- Unapplied definition of `hamiltonianPlus`. -/
theorem hamiltonianPlus_def (m ω hbar : ℝ) : hamiltonianPlus m ω hbar =
    fun (φ : Euclid3 → ℂ) (r : Euclid3) ↦ -(hbar ^ 2 / (2 * m) : ℂ) * Δ φ r +
      (ω / 2 : ℂ) * angMomZ hbar φ r + (1 / 8 * m * ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * φ r :=
  (rfl)

/-- Evaluation formula for `hamiltonianPlus`. -/
@[simp]
theorem hamiltonianPlus_apply (m ω hbar : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    hamiltonianPlus m ω hbar φ r = -(hbar ^ 2 / (2 * m) : ℂ) * Δ φ r +
      (ω / 2 : ℂ) * angMomZ hbar φ r + (1 / 8 * m * ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * φ r :=
  (rfl)

/-- Heisenberg position operator `X(t) = e^{-i H_+ t / ħ} X e^{i H_+ t / ħ}` acting on `φ`. -/
noncomputable def heisenbergX (m ω hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  (Real.cos (ω / 2 * t) : ℂ) *
      ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) * φ r +
    (2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * (Real.sin (ω / 2 * t) : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) * partialX φ r + (Real.sin (ω / 2 * t) : ℂ) * partialY φ r)

/-- Unapplied definition of `heisenbergX`. -/
theorem heisenbergX_def (m ω hbar t : ℝ) : heisenbergX m ω hbar t =
    fun (φ : Euclid3 → ℂ) (r : Euclid3) ↦ (Real.cos (ω / 2 * t) : ℂ) *
        ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) * φ r +
      (2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * (Real.sin (ω / 2 * t) : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) * partialX φ r +
          (Real.sin (ω / 2 * t) : ℂ) * partialY φ r) := (rfl)

/-- Evaluation formula for `heisenbergX`. -/
@[simp]
theorem heisenbergX_apply (m ω hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergX m ω hbar t φ r = (Real.cos (ω / 2 * t) : ℂ) *
        ((Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ)) * φ r +
      (2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * (Real.sin (ω / 2 * t) : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) * partialX φ r +
          (Real.sin (ω / 2 * t) : ℂ) * partialY φ r) := (rfl)

/-- Initial value `X(0) = X` for `heisenbergX`. -/
theorem heisenbergX_zero (m ω hbar : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergX m ω hbar 0 φ r = (r 0 : ℂ) * φ r := by simp [heisenbergX_apply]

/-- Heisenberg position operator `Z(t) = e^{-i H_+ t / ħ} Z e^{i H_+ t / ħ}` acting on `φ`. -/
noncomputable def heisenbergZ (m hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  (r 2 : ℂ) * φ r + (Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)) * partialZ φ r

/-- Unapplied definition of `heisenbergZ`. -/
theorem heisenbergZ_def (m hbar t : ℝ) : heisenbergZ m hbar t =
    fun (φ : Euclid3 → ℂ) (r : Euclid3) ↦
      (r 2 : ℂ) * φ r + (Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)) * partialZ φ r := (rfl)

/-- Evaluation formula for `heisenbergZ`. -/
@[simp]
theorem heisenbergZ_apply (m hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergZ m hbar t φ r =
      (r 2 : ℂ) * φ r + (Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)) * partialZ φ r := (rfl)

/-- Initial value `Z(0) = Z` for `heisenbergZ`. -/
theorem heisenbergZ_zero (m hbar : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergZ m hbar 0 φ r = (r 2 : ℂ) * φ r := by simp [heisenbergZ_apply]

/-- Heisenberg-evolved ladder operator `-X(t) + i Z(t)` (`(3.10)`–`(3.11)`). -/
noncomputable def heisenbergLadderOp (m ω hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  -heisenbergX m ω hbar t φ r + Complex.I * heisenbergZ m hbar t φ r

/-- Unapplied definition of `heisenbergLadderOp`. -/
theorem heisenbergLadderOp_def (m ω hbar t : ℝ) : heisenbergLadderOp m ω hbar t =
    fun (φ : Euclid3 → ℂ) (r : Euclid3) ↦
      -heisenbergX m ω hbar t φ r + Complex.I * heisenbergZ m hbar t φ r := (rfl)

/-- Evaluation formula for `heisenbergLadderOp`. -/
@[simp]
theorem heisenbergLadderOp_apply (m ω hbar t : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergLadderOp m ω hbar t φ r =
      -heisenbergX m ω hbar t φ r + Complex.I * heisenbergZ m hbar t φ r := (rfl)

/-- Initial value of `heisenbergLadderOp` at `t = 0`: `(-X + i Z) φ` (`(3.10)`). -/
theorem heisenbergLadderOp_zero (m ω hbar : ℝ) (φ : Euclid3 → ℂ) (r : Euclid3) :
    heisenbergLadderOp m ω hbar 0 φ r = (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ)) * φ r := by
  simp [heisenbergX_apply, heisenbergZ_apply]; ring

/-- Operator form `(3.10)` for the initial vortex state `psi1Init`. -/
theorem psi1Init_eq_heisenbergLadderOp_zero (m ω σ L p hbar : ℝ) (r : Euclid3) :
    psi1Init σ L p hbar r =
      ((σ : ℂ) ^ 2)⁻¹ * heisenbergLadderOp m ω hbar 0 (psi0Init σ L p hbar) r := by
  rw [psi1Init_eq, heisenbergLadderOp_zero]; ring

private noncomputable def coordC' (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)

private theorem coordC'_apply (i : Fin 3) (r : Euclid3) : coordC' i r = (r i : ℂ) := rfl

private theorem coordC'_single (i j : Fin 3) :
    coordC' i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordC'_apply]

private theorem hasFDerivAt_coordC' (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ (y i : ℂ)) (coordC' i) r := (coordC' i).hasFDerivAt

private theorem partial_dir_contDiffAt {φ : Euclid3 → ℂ} {r : Euclid3} {n : ℕ}
    (hφ : ContDiffAt ℝ (n + 1) φ r) (v : Euclid3) :
    ContDiffAt ℝ n (fun y ↦ fderiv ℝ φ y v) r :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp r
    (hφ.fderiv_right (m := n) (by norm_cast))

private theorem hasFDerivAt_partial_dir {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : ContDiffAt ℝ 2 φ r) (v : Euclid3) :
    HasFDerivAt (fun y ↦ fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) r).flip v) r :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp r
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private theorem partial_dir_comm {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 2 φ r)
    (u v : Euclid3) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y u) r v = fderiv ℝ (fun y ↦ fderiv ℝ φ y v) r u := by
  rw [(hasFDerivAt_partial_dir hφ u).fderiv, (hasFDerivAt_partial_dir hφ v).fderiv]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq v u

private theorem hasFDerivAt_laplacian {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    HasFDerivAt (Δ φ)
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (b i)) y (b i)) r) r := by
  intro b
  refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_partial_dir
    (partial_dir_contDiffAt (n := 2) hφ (b i)) (b i)).differentiableAt.hasFDerivAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually (by simp)] with y hy
  exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hy.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num))

private theorem partial_laplacian_eq {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : ContDiffAt ℝ 3 φ r) (v : Euclid3) :
    fderiv ℝ (Δ φ) r v = Δ (fun y ↦ fderiv ℝ φ y v) r := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hgv := partial_dir_contDiffAt (n := 2) hφ v
  rw [(hasFDerivAt_laplacian hφ).fderiv, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hgv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  simp only [sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z (b i)) y v) =ᶠ[𝓝 r]
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z v) y (b i) := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact partial_dir_comm (hy.of_le (by norm_num)) (b i) v
  rw [partial_dir_comm (partial_dir_contDiffAt (n := 2) hφ (b i)) (b i) v, hev.fderiv_eq]

private theorem hasFDerivAt_coord_mul {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : DifferentiableAt ℝ φ r) (j : Fin 3) :
    HasFDerivAt (fun y ↦ (y j : ℂ) * φ y) ((r j : ℂ) • fderiv ℝ φ r + φ r • coordC' j) r := by
  simpa [coordC'_apply] using (hasFDerivAt_coordC' j r).fun_mul hφ.hasFDerivAt

private theorem laplacian_coord_mul {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : ContDiffAt ℝ 2 φ r) (j : Fin 3) :
    Δ (fun y ↦ (y j : ℂ) * φ y) r =
      (r j : ℂ) * Δ φ r + 2 * fderiv ℝ φ r (EuclideanSpace.single j 1) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hf_ev : ∀ᶠ y in 𝓝 r,
      fderiv ℝ (fun z ↦ (z j : ℂ) * φ z) y = (y j : ℂ) • fderiv ℝ φ y + φ y • coordC' j := by
    filter_upwards [hφ.eventually (by simp)] with y hy
    exact (hasFDerivAt_coord_mul (hy.differentiableAt (by norm_num)) j).fderiv
  have hφ_diff := hφ.differentiableAt (by norm_num)
  have hfφ_diff := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hprod_diff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ (z j : ℂ) * φ z)) r :=
    (((hasFDerivAt_coordC' j r).differentiableAt.smul hfφ_diff).add
      (hφ_diff.smul (differentiableAt_const (coordC' j)))).congr_of_eventuallyEq hf_ev
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hprod_diff,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfφ_diff]
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (z j : ℂ) * φ z) y (b i)) r (b i) =
        (r j : ℂ) * fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) r (b i) +
          2 * (b i j : ℂ) * fderiv ℝ φ r (b i) := fun i ↦ by
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ (z j : ℂ) * φ z) y (b i)) =ᶠ[𝓝 r]
        fun y ↦ (y j : ℂ) * fderiv ℝ φ y (b i) + (b i j : ℂ) * φ y := by
      filter_upwards [hf_ev] with y hy
      rw [hy]; simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply]; ring
    have hd12 : HasFDerivAt (fun y ↦ (y j : ℂ) * fderiv ℝ φ y (b i) + (b i j : ℂ) * φ y)
        (((r j : ℂ) • (fderiv ℝ (fderiv ℝ φ) r).flip (b i) + fderiv ℝ φ r (b i) • coordC' j) +
          (b i j : ℂ) • fderiv ℝ φ r) r :=
      ((hasFDerivAt_coordC' j r).fun_mul (hasFDerivAt_partial_dir hφ (b i))).fun_add
        (hφ_diff.hasFDerivAt.const_mul (b i j : ℂ))
    rw [heq.fderiv_eq, hd12.fderiv, (hasFDerivAt_partial_dir hφ (b i)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  simp only [b, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]; fin_cases j <;> simp

private theorem angMomZ_coord_mul (hbar : ℝ) {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : DifferentiableAt ℝ φ r) (j : Fin 3) :
    angMomZ hbar (fun y ↦ (y j : ℂ) * φ y) r = (r j : ℂ) * angMomZ hbar φ r +
      Complex.I * (hbar : ℂ) *
        (if j = 0 then (r 1 : ℂ) else if j = 1 then -(r 0 : ℂ) else 0) * φ r := by
  rw [angMomZ_apply, angMomZ_apply, (hasFDerivAt_coord_mul hφ j).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply]; fin_cases j <;> simp <;> ring

private theorem hamiltonianPlus_smul_add (m ω hbar : ℝ) (c1 c2 : ℂ) {f1 f2 : Euclid3 → ℂ}
    {r : Euclid3} (h1 : ContDiffAt ℝ 2 f1 r) (h2 : ContDiffAt ℝ 2 f2 r) :
    hamiltonianPlus m ω hbar (fun y ↦ c1 * f1 y + c2 * f2 y) r =
      c1 * hamiltonianPlus m ω hbar f1 r + c2 * hamiltonianPlus m ω hbar f2 r := by
  have hev : ∀ᶠ y in 𝓝 r, fderiv ℝ (fun z ↦ c1 * f1 z + c2 * f2 z) y =
      c1 • fderiv ℝ f1 y + c2 • fderiv ℝ f2 y := by
    filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with y hy1 hy2
    exact (((hy1.differentiableAt (by norm_num)).hasFDerivAt.const_mul c1).fun_add
      ((hy2.differentiableAt (by norm_num)).hasFDerivAt.const_mul c2)).fderiv
  have hf1 := (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf2 := (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap : Δ (fun y ↦ c1 * f1 y + c2 * f2 y) r = c1 * Δ f1 r + c2 * Δ f2 r := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
      (((hf1.hasFDerivAt.const_smul c1).add (hf2.hasFDerivAt.const_smul c2)).congr_of_eventuallyEq
        hev).fderiv, map_add]
    change TauCeti.traceL (c1 • fderiv ℝ (fderiv ℝ f1) r) +
        TauCeti.traceL (c2 • fderiv ℝ (fderiv ℝ f2) r) = _
    simp only [TauCeti.traceL_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  have hang : angMomZ hbar (fun y ↦ c1 * f1 y + c2 * f2 y) r =
      c1 * angMomZ hbar f1 r + c2 * angMomZ hbar f2 r := by
    rw [angMomZ_apply, angMomZ_apply, angMomZ_apply, hev.self_of_nhds]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  simp only [hamiltonianPlus_apply, hlap, hang]; ring

private theorem hamiltonianPlus_coord_comm {m hbar : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (ω : ℝ)
    {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) (j : Fin 3) :
    -(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (fun y ↦ (y j : ℂ) * φ y) r -
          (r j : ℂ) * hamiltonianPlus m ω hbar φ r) =
      (Complex.I * (hbar : ℂ) / (m : ℂ)) * fderiv ℝ φ r (EuclideanSpace.single j 1) +
        (ω / 2 : ℂ) *
          (if j = 0 then (r 1 : ℂ) else if j = 1 then -(r 0 : ℂ) else 0) * φ r := by
  have hφ2 : ContDiffAt ℝ 2 φ r := hφ.of_le (by norm_num)
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  rw [hamiltonianPlus_apply, hamiltonianPlus_apply, laplacian_coord_mul hφ2 j,
    angMomZ_coord_mul hbar (hφ2.differentiableAt (by norm_num)) j]
  fin_cases j
  · simp; field_simp [hmC, hhbarC]; ring_nf; simp [Complex.I_sq]
  · simp; field_simp [hmC, hhbarC]; ring_nf; simp [Complex.I_sq]; ring
  · simp; field_simp [hmC, hhbarC]; ring

private theorem partial_angMomZ (hbar : ℝ) {φ : Euclid3 → ℂ} {r : Euclid3}
    (hφ : ContDiffAt ℝ 2 φ r) (j : Fin 3) :
    fderiv ℝ (angMomZ hbar φ) r (EuclideanSpace.single j 1) =
      angMomZ hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) r +
        Complex.I * (hbar : ℂ) *
          (if j = 0 then -partialY φ r else if j = 1 then partialX φ r else 0) := by
  let e0 : Euclid3 := EuclideanSpace.single 0 1
  let e1 : Euclid3 := EuclideanSpace.single 1 1
  let ej : Euclid3 := EuclideanSpace.single j 1
  have hD0 := hasFDerivAt_partial_dir hφ e0; have hD1 := hasFDerivAt_partial_dir hφ e1
  have hAng : HasFDerivAt (angMomZ hbar φ) ((-Complex.I * hbar) •
      (((r 0 : ℂ) • (fderiv ℝ (fderiv ℝ φ) r).flip e1 + fderiv ℝ φ r e1 • coordC' 0) -
        ((r 1 : ℂ) • (fderiv ℝ (fderiv ℝ φ) r).flip e0 + fderiv ℝ φ r e0 • coordC' 1))) r :=
    ((((hasFDerivAt_coordC' 0 r).fun_mul hD1).fun_sub
      ((hasFDerivAt_coordC' 1 r).fun_mul hD0)).const_mul (-Complex.I * hbar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [angMomZ_apply, e0, e1])
  rw [hAng.fderiv, angMomZ_apply]
  change (-Complex.I * (hbar : ℂ)) *
      (((r 0 : ℂ) * ((fderiv ℝ (fderiv ℝ φ) r).flip e1 ej) + fderiv ℝ φ r e1 * coordC' 0 ej) -
        ((r 1 : ℂ) * ((fderiv ℝ (fderiv ℝ φ) r).flip e0 ej) + fderiv ℝ φ r e0 * coordC' 1 ej)) = _
  rw [show (fderiv ℝ (fderiv ℝ φ) r).flip e0 ej = fderiv ℝ (fun y ↦ fderiv ℝ φ y e0) r ej by
        rw [hD0.fderiv],
      show (fderiv ℝ (fderiv ℝ φ) r).flip e1 ej = fderiv ℝ (fun y ↦ fderiv ℝ φ y e1) r ej by
        rw [hD1.fderiv], partial_dir_comm hφ e0 ej, partial_dir_comm hφ e1 ej]
  fin_cases j <;> simp [ej, e0, e1, coordC'_apply, partialX_apply, partialY_apply] <;> ring

private theorem hamiltonianPlus_partial_comm (m ω : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0)
    {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) (j : Fin 3) :
    -(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) r -
          fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single j 1)) =
      (ω / 2 : ℂ) *
          (if j = 0 then partialY φ r else if j = 1 then -partialX φ r else 0) +
        (Complex.I * (m : ℂ) * (ω : ℂ) ^ 2 / (4 * (hbar : ℂ))) *
          (if j = 0 then (r 0 : ℂ) else if j = 1 then (r 1 : ℂ) else 0) * φ r := by
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hφ2 : ContDiffAt ℝ 2 φ r := hφ.of_le (by norm_num)
  have hAng_diff : DifferentiableAt ℝ (angMomZ hbar φ) r := by
    have hEq : angMomZ hbar φ = fun y ↦ (-Complex.I * hbar) *
        ((y 0 : ℂ) * fderiv ℝ φ y (EuclideanSpace.single 1 1) -
          (y 1 : ℂ) * fderiv ℝ φ y (EuclideanSpace.single 0 1)) := by ext y; exact angMomZ_apply ..
    rw [hEq]; exact (((hasFDerivAt_coordC' 0 r).differentiableAt.mul
      (hasFDerivAt_partial_dir hφ2 _).differentiableAt).sub ((hasFDerivAt_coordC' 1
      r).differentiableAt.mul (hasFDerivAt_partial_dir hφ2 _).differentiableAt)).const_mul _
  have hpot : HasFDerivAt (fun y : Euclid3 ↦ (1 / 8 * m * ω ^ 2 * (y 0 ^ 2 + y 1 ^ 2) : ℂ))
      ((1 / 8 * m * ω ^ 2 : ℂ) • ((2 * (r 0 : ℂ)) • coordC' 0 + (2 * (r 1 : ℂ)) • coordC' 1)) r :=
    ((((((hasFDerivAt_coordC' 0 r).pow 2).congr_fderiv (by ext w; simp [coordC'_apply])).fun_add
      (((hasFDerivAt_coordC' 1 r).pow 2).congr_fderiv (by ext w; simp [coordC'_apply]))).const_mul
      (1 / 8 * (m : ℂ) * (ω : ℂ) ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by push_cast; rfl)
  have hH_fd : HasFDerivAt (hamiltonianPlus m ω hbar φ) _ r :=
    ((((hasFDerivAt_laplacian hφ).differentiableAt.hasFDerivAt.const_mul
      (-(hbar ^ 2 / (2 * m) : ℂ))).fun_add (hAng_diff.hasFDerivAt.const_mul (ω / 2 : ℂ))).fun_add
      (hpot.fun_mul (hφ2.differentiableAt (by norm_num)).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [hamiltonianPlus_apply])
  have hH_fderiv : fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single j 1) =
      -(hbar ^ 2 / (2 * m) : ℂ) * fderiv ℝ (Δ φ) r (EuclideanSpace.single j 1) +
        (ω / 2 : ℂ) * fderiv ℝ (angMomZ hbar φ) r (EuclideanSpace.single j 1) +
        ((1 / 8 * m * ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) : ℂ) *
          fderiv ℝ φ r (EuclideanSpace.single j 1) + (1 / 4 * m * ω ^ 2 : ℂ) *
            (if j = 0 then (r 0 : ℂ) else if j = 1 then (r 1 : ℂ) else 0) * φ r) := by
    rw [hH_fd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply]
    fin_cases j <;> simp <;> ring
  rw [hamiltonianPlus_apply, hH_fderiv, ← partial_laplacian_eq hφ, partial_angMomZ hbar hφ2 j]
  fin_cases j
  · simp; field_simp [hhbarC]; ring_nf; simp [Complex.I_sq]
  · simp; field_simp [hhbarC]; ring_nf; simp [Complex.I_sq]; ring
  · simp

private theorem heisenbergX_eq_sum (m ω hbar t : ℝ) (φ : Euclid3 → ℂ) :
    let c0 : ℂ := Real.cos (ω / 2 * t) ^ 2
    let c1 : ℂ := Real.cos (ω / 2 * t) * Real.sin (ω / 2 * t)
    let d0 : ℂ := 2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) *
      Real.sin (ω / 2 * t) * Real.cos (ω / 2 * t)
    let d1 : ℂ := 2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * Real.sin (ω / 2 * t) ^ 2
    heisenbergX m ω hbar t φ = fun y ↦ 1 * (c0 * ((y 0 : ℂ) * φ y) + c1 * ((y 1 : ℂ) * φ y)) +
      1 * (d0 * fderiv ℝ φ y (EuclideanSpace.single 0 1) +
        d1 * fderiv ℝ φ y (EuclideanSpace.single 1 1)) := by
  ext y; simp only [heisenbergX_apply, partialX_apply, partialY_apply, one_mul]; ring

private theorem heisenbergZ_eq_sum (m hbar t : ℝ) (φ : Euclid3 → ℂ) :
    heisenbergZ m hbar t φ = fun y ↦ (1 : ℂ) * ((y 2 : ℂ) * φ y) +
      (Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)) * fderiv ℝ φ y (EuclideanSpace.single 2 1) := by
  ext y; simp [heisenbergZ_apply, partialZ_apply]

/-- Heisenberg equation of motion `d/dt (X(t) φ) = -(i/ħ) [H_+, X(t)] φ` (`(3.11)`). -/
theorem deriv_heisenbergX {m ω hbar : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (hhbar : hbar ≠ 0)
    {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) (t : ℝ) :
    HasDerivAt (fun s ↦ heisenbergX m ω hbar s φ r)
      (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (heisenbergX m ω hbar t φ) r -
          heisenbergX m ω hbar t (hamiltonianPlus m ω hbar φ) r)) t := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hφ2 : ContDiffAt ℝ 2 φ r := hφ.of_le (by norm_num)
  let c0 : ℂ := Real.cos (ω / 2 * t) ^ 2
  let c1 : ℂ := Real.cos (ω / 2 * t) * Real.sin (ω / 2 * t)
  let d0 : ℂ := 2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) *
    Real.sin (ω / 2 * t) * Real.cos (ω / 2 * t)
  let d1 : ℂ := 2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * Real.sin (ω / 2 * t) ^ 2
  have hC0 : ContDiffAt ℝ 2 (fun y : Euclid3 ↦ (y 0 : ℂ) * φ y) r :=
    (coordC' 0).contDiff.contDiffAt.mul hφ2
  have hC1 : ContDiffAt ℝ 2 (fun y : Euclid3 ↦ (y 1 : ℂ) * φ y) r :=
    (coordC' 1).contDiff.contDiffAt.mul hφ2
  have hP0 := partial_dir_contDiffAt (n := 2) hφ (EuclideanSpace.single 0 1)
  have hP1 := partial_dir_contDiffAt (n := 2) hφ (EuclideanSpace.single 1 1)
  have hH_lin : hamiltonianPlus m ω hbar (heisenbergX m ω hbar t φ) r =
      c0 * hamiltonianPlus m ω hbar (fun y ↦ (y 0 : ℂ) * φ y) r +
      c1 * hamiltonianPlus m ω hbar (fun y ↦ (y 1 : ℂ) * φ y) r +
      (d0 * hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) r +
        d1 * hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) r) := by
    rw [heisenbergX_eq_sum m ω hbar t φ,
      hamiltonianPlus_smul_add m ω hbar 1 1 ((contDiffAt_const.mul hC0).add
        (contDiffAt_const.mul hC1)) ((contDiffAt_const.mul hP0).add (contDiffAt_const.mul hP1)),
      one_mul, one_mul, hamiltonianPlus_smul_add m ω hbar c0 c1 hC0 hC1,
      hamiltonianPlus_smul_add m ω hbar d0 d1 hP0 hP1]
  have hXH_eq : heisenbergX m ω hbar t (hamiltonianPlus m ω hbar φ) r =
      c0 * ((r 0 : ℂ) * hamiltonianPlus m ω hbar φ r) +
      c1 * ((r 1 : ℂ) * hamiltonianPlus m ω hbar φ r) +
      (d0 * fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 0 1) +
        d1 * fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 1 1)) := by
    simp only [heisenbergX_apply, partialX_apply, partialY_apply, c0, c1, d0, d1]; ring
  rw [show -(Complex.I / (hbar : ℂ)) * (hamiltonianPlus m ω hbar (heisenbergX m ω hbar t φ) r -
        heisenbergX m ω hbar t (hamiltonianPlus m ω hbar φ) r) =
      c0 * (-(Complex.I / (hbar : ℂ)) * (hamiltonianPlus m ω hbar (fun y ↦ (y 0 : ℂ) * φ y) r -
        (r 0 : ℂ) * hamiltonianPlus m ω hbar φ r)) +
      c1 * (-(Complex.I / (hbar : ℂ)) * (hamiltonianPlus m ω hbar (fun y ↦ (y 1 : ℂ) * φ y) r -
        (r 1 : ℂ) * hamiltonianPlus m ω hbar φ r)) +
      d0 * (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) r -
          fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 0 1))) +
      d1 * (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) r -
          fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 1 1))) by
      rw [hH_lin, hXH_eq]; ring,
    hamiltonianPlus_coord_comm hm hhbar ω hφ 0, hamiltonianPlus_coord_comm hm hhbar ω hφ 1,
    hamiltonianPlus_partial_comm m ω hhbar hφ 0, hamiltonianPlus_partial_comm m ω hhbar hφ 1]
  have hθ : HasDerivAt (fun s : ℝ ↦ ω / 2 * s) (ω / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ω / 2)
  have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (ω / 2 * s) : ℂ))
      ((-Real.sin (ω / 2 * t) * (ω / 2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos (ω / 2 * t)).comp t hθ)
  have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (ω / 2 * s) : ℂ))
      ((Real.cos (ω / 2 * t) * (ω / 2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_sin (ω / 2 * t)).comp t hθ)
  refine ((((hcos.mul ((hcos.mul_const (r 0 : ℂ)).add (hsin.mul_const (r 1 : ℂ)))).mul_const
    (φ r)).add ((hsin.const_mul (2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)))).mul
    ((hcos.mul_const (partialX φ r)).add (hsin.mul_const (partialY φ r))))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, heisenbergX_apply])).congr_deriv ?_
  simp only [Pi.add_apply, c0, c1, d0, d1, partialX_apply, partialY_apply, Fin.isValue, ite_true,
    Fin.reduceEq, ite_false]
  push_cast; field_simp [hmC, hωC, hhbarC]; ring_nf; simp [Complex.I_sq]; ring

/-- Heisenberg equation of motion `d/dt (Z(t) φ) = -(i/ħ) [H_+, Z(t)] φ` (`(3.11)`). -/
theorem deriv_heisenbergZ {m hbar : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (ω : ℝ)
    {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) (t : ℝ) :
    HasDerivAt (fun s ↦ heisenbergZ m hbar s φ r)
      (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (heisenbergZ m hbar t φ) r -
          heisenbergZ m hbar t (hamiltonianPlus m ω hbar φ) r)) t := by
  let c2 : ℂ := Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)
  have hC2 : ContDiffAt ℝ 2 (fun y : Euclid3 ↦ (y 2 : ℂ) * φ y) r :=
    (coordC' 2).contDiff.contDiffAt.mul (hφ.of_le (by norm_num))
  have hH_lin : hamiltonianPlus m ω hbar (heisenbergZ m hbar t φ) r =
      hamiltonianPlus m ω hbar (fun y ↦ (y 2 : ℂ) * φ y) r +
      c2 * hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 2 1)) r := by
    rw [heisenbergZ_eq_sum m hbar t φ, hamiltonianPlus_smul_add m ω hbar 1 c2 hC2
      (partial_dir_contDiffAt (n := 2) hφ (EuclideanSpace.single 2 1)), one_mul]
  have hZH_eq : heisenbergZ m hbar t (hamiltonianPlus m ω hbar φ) r =
      (r 2 : ℂ) * hamiltonianPlus m ω hbar φ r +
      c2 * fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 2 1) := by
    simp [heisenbergZ_apply, partialZ_apply, c2]
  rw [show -(Complex.I / (hbar : ℂ)) * (hamiltonianPlus m ω hbar (heisenbergZ m hbar t φ) r -
        heisenbergZ m hbar t (hamiltonianPlus m ω hbar φ) r) =
      -(Complex.I / (hbar : ℂ)) * (hamiltonianPlus m ω hbar (fun y ↦ (y 2 : ℂ) * φ y) r -
        (r 2 : ℂ) * hamiltonianPlus m ω hbar φ r) + c2 * (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 2 1)) r -
          fderiv ℝ (hamiltonianPlus m ω hbar φ) r (EuclideanSpace.single 2 1))) by
      rw [hH_lin, hZH_eq]; ring,
    hamiltonianPlus_coord_comm hm hhbar ω hφ 2, hamiltonianPlus_partial_comm m ω hhbar hφ 2]
  simp only [Fin.isValue, Fin.reduceEq, ite_false, mul_zero, zero_mul, add_zero]
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  refine (((hs.const_mul (Complex.I * (hbar : ℂ) / (m : ℂ) * partialZ φ r)).const_add
    ((r 2 : ℂ) * φ r)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [heisenbergZ_apply]; ring)).congr_deriv (by simp [partialZ_apply])

/-- Heisenberg equation of motion for `-X(t) + i Z(t)` (`(3.11)`). -/
theorem deriv_heisenbergLadderOp {m ω hbar : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (hhbar : hbar ≠ 0)
    {φ : Euclid3 → ℂ} {r : Euclid3} (hφ : ContDiffAt ℝ 3 φ r) (t : ℝ) :
    HasDerivAt (fun s ↦ heisenbergLadderOp m ω hbar s φ r)
      (-(Complex.I / (hbar : ℂ)) *
        (hamiltonianPlus m ω hbar (heisenbergLadderOp m ω hbar t φ) r -
          heisenbergLadderOp m ω hbar t (hamiltonianPlus m ω hbar φ) r)) t := by
  have hφ2 : ContDiffAt ℝ 2 φ r := hφ.of_le (by norm_num)
  have hXt : ContDiffAt ℝ 2 (heisenbergX m ω hbar t φ) r := by
    rw [heisenbergX_eq_sum m ω hbar t φ]
    exact (contDiffAt_const.mul ((contDiffAt_const.mul ((coordC' 0).contDiff.contDiffAt.mul
      hφ2)).add (contDiffAt_const.mul ((coordC' 1).contDiff.contDiffAt.mul hφ2)))).add
      (contDiffAt_const.mul ((contDiffAt_const.mul (partial_dir_contDiffAt (n := 2) hφ
        (EuclideanSpace.single 0 1))).add (contDiffAt_const.mul (partial_dir_contDiffAt (n := 2)
        hφ (EuclideanSpace.single 1 1)))))
  have hZt : ContDiffAt ℝ 2 (heisenbergZ m hbar t φ) r := by
    rw [heisenbergZ_eq_sum m hbar t φ]
    exact (contDiffAt_const.mul ((coordC' 2).contDiff.contDiffAt.mul hφ2)).add
      (contDiffAt_const.mul (partial_dir_contDiffAt (n := 2) hφ (EuclideanSpace.single 2 1)))
  have hH_lin : hamiltonianPlus m ω hbar (heisenbergLadderOp m ω hbar t φ) r =
      -(hamiltonianPlus m ω hbar (heisenbergX m ω hbar t φ) r) +
        Complex.I * hamiltonianPlus m ω hbar (heisenbergZ m hbar t φ) r := by
    have hEq : heisenbergLadderOp m ω hbar t φ = fun y ↦
        (-1 : ℂ) * heisenbergX m ω hbar t φ y + Complex.I * heisenbergZ m hbar t φ y := by
      ext y; simp [heisenbergLadderOp_apply]
    rw [hEq, hamiltonianPlus_smul_add m ω hbar (-1) Complex.I hXt hZt]; ring
  refine (((deriv_heisenbergX hm hω hhbar hφ t).neg.add
    ((deriv_heisenbergZ hm hhbar ω hφ t).const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [heisenbergLadderOp_apply])).congr_deriv ?_
  rw [hH_lin, heisenbergLadderOp_apply]; ring

private noncomputable def psi0QuadExp (m ω R σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
    Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
      ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) +
    ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
      (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
      (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2)

private theorem psi0Evolved_eq_pref_mul_exp (m ω R σ L hbar t : ℝ) (r : Euclid3) :
    psi0Evolved m ω R σ L hbar t r =
      (propNormN m ω σ L hbar t *
        ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ))) *
        Complex.exp (psi0QuadExp m ω R σ L hbar t r) := by
  rw [psi0Evolved_apply]; dsimp only [psi0QuadExp]; conv_rhs => rw [Complex.exp_add]
  ring

private theorem hasFDerivAt_psi0QuadExp (m ω R σ L hbar t : ℝ) (r : Euclid3) :
    let C : ℝ := Real.cos (ω / 2 * t)
    let S : ℝ := Real.sin (ω / 2 * t)
    let bx : ℂ := betaX m ω σ hbar t
    let by_ : ℂ := betaY m ω L hbar t
    let bz : ℂ := betaZ m σ hbar t
    let κ : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ))
    HasFDerivAt (psi0QuadExp m ω R σ L hbar t)
      ((κ * ((C : ℂ) / (S : ℂ)) * (r 0 : ℂ) -
          bx * alphaX m ω hbar t r * (κ * ((C : ℂ) / (S : ℂ))) +
          by_ * alphaY m ω R hbar t r * κ) • coordC' 0 +
        (κ * ((C : ℂ) / (S : ℂ)) * (r 1 : ℂ) -
          bx * alphaX m ω hbar t r * κ -
          by_ * alphaY m ω R hbar t r * (κ * ((C : ℂ) / (S : ℂ)))) • coordC' 1 +
        (Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) -
          bz * alphaZ m hbar t r * (Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))) •
          coordC' 2) r := by
  intro C S bx by_ bz κ
  have hc0 := hasFDerivAt_coordC' 0 r; have hc1 := hasFDerivAt_coordC' 1 r
  have hc2 := hasFDerivAt_coordC' 2 r
  have hax : HasFDerivAt (alphaX m ω hbar t)
      ((-κ * ((C : ℂ) / (S : ℂ))) • coordC' 0 + (-κ) • coordC' 1) r :=
    (((hc0.const_mul (-(κ * ((C : ℂ) / (S : ℂ))))).add (hc1.const_mul (-κ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [alphaX_apply, κ, C, S]; ring)).congr_fderiv
      (by ext w; simp [coordC'_apply])
  have hay : HasFDerivAt (alphaY m ω R hbar t)
      (κ • coordC' 0 + (-κ * ((C : ℂ) / (S : ℂ))) • coordC' 1) r :=
    ((((hc0.const_mul κ).add (hc1.const_mul (-(κ * ((C : ℂ) / (S : ℂ)))))).add_const
      (Complex.I * (m : ℂ) * (ω : ℂ) * (R : ℂ) / (hbar : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [alphaY_apply, κ, C, S]; ring)).congr_fderiv
      (by ext w; simp [coordC'_apply])
  have haz : HasFDerivAt (alphaZ m hbar t)
      ((-(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)))) • coordC' 2) r :=
    ((hc2.const_mul (-(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [alphaZ_apply])).congr_fderiv
      (by ext w; simp [coordC'_apply])
  have hq := (((hc2.pow 2).const_mul (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)))).add
    (((hc0.pow 2).add (hc1.pow 2)).const_mul
      (Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) * ((C : ℂ) / (S : ℂ))))).add
    ((((hax.pow 2).const_mul ((2 : ℂ)⁻¹ * bx)).add
      ((hay.pow 2).const_mul ((2 : ℂ)⁻¹ * by_))).add
      ((haz.pow 2).const_mul ((2 : ℂ)⁻¹ * bz)))
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp [psi0QuadExp, C, S, bx, by_, bz])).congr_fderiv (by
    ext w; simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply]
    dsimp [bx, by_, bz, κ]; ring)

/-- Gaussian eigenfactor identity (`(3.11)`): acting with `heisenbergLadderOp` on `psi0Evolved`
yields `vortexFactor * psi0Evolved`, cancelling `L` and `R` identically. -/
theorem heisenbergLadderOp_psi0Evolved {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hω : ω ≠ 0) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    heisenbergLadderOp m ω hbar t (psi0Evolved m ω R σ L hbar t) r =
      vortexFactor m ω σ hbar t r * psi0Evolved m ω R σ L hbar t r := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  set S : ℂ := ((Real.sin (ω / 2 * t) : ℝ) : ℂ)
  set C : ℂ := ((Real.cos (ω / 2 * t) : ℝ) : ℂ)
  have hS_ne : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  set C0 : ℂ := propNormN m ω σ L hbar t *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ))
  have hfd_psi : HasFDerivAt (psi0Evolved m ω R σ L hbar t) _ r :=
    (((Complex.hasDerivAt_exp (psi0QuadExp m ω R σ L hbar t r)).comp_hasFDerivAt r
      (hasFDerivAt_psi0QuadExp m ω R σ L hbar t r)).const_mul C0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ psi0Evolved_eq_pref_mul_exp m ω R σ L hbar t y)
  have hpart0 : fderiv ℝ (psi0Evolved m ω R σ L hbar t) r (EuclideanSpace.single 0 1) =
      (Complex.I * m * ω / (2 * hbar) * (C / S) * (r 0 : ℂ) -
          betaX m ω σ hbar t * alphaX m ω hbar t r * (Complex.I * m * ω / (2 * hbar) * (C / S)) +
          betaY m ω L hbar t * alphaY m ω R hbar t r * (Complex.I * m * ω / (2 * hbar))) *
        psi0Evolved m ω R σ L hbar t r := by
    rw [hfd_psi.fderiv, psi0Evolved_eq_pref_mul_exp]
    simp only [smul_apply, add_apply, smul_eq_mul, coordC'_single, Fin.reduceEq, ↓reduceIte]
    dsimp only [C0, C, S]; ring
  have hpart1 : fderiv ℝ (psi0Evolved m ω R σ L hbar t) r (EuclideanSpace.single 1 1) =
      (Complex.I * m * ω / (2 * hbar) * (C / S) * (r 1 : ℂ) -
          betaX m ω σ hbar t * alphaX m ω hbar t r * (Complex.I * m * ω / (2 * hbar)) -
          betaY m ω L hbar t * alphaY m ω R hbar t r * (Complex.I * m * ω / (2 * hbar) * (C / S))) *
        psi0Evolved m ω R σ L hbar t r := by
    rw [hfd_psi.fderiv, psi0Evolved_eq_pref_mul_exp]
    simp only [smul_apply, add_apply, smul_eq_mul, coordC'_single, Fin.reduceEq, ↓reduceIte]
    dsimp only [C0, C, S]; ring
  have hpart2 : fderiv ℝ (psi0Evolved m ω R σ L hbar t) r (EuclideanSpace.single 2 1) =
      (Complex.I * m / (hbar * t) * (r 2 : ℂ) -
          betaZ m σ hbar t * alphaZ m hbar t r * (Complex.I * m / (hbar * t))) *
        psi0Evolved m ω R σ L hbar t r := by
    rw [hfd_psi.fderiv, psi0Evolved_eq_pref_mul_exp]
    simp only [smul_apply, add_apply, smul_eq_mul, coordC'_single, Fin.reduceEq, ↓reduceIte]
    dsimp only [C0]; ring
  rw [← vortexFactorRaw_eq_vortexFactor hm hσ hhbar ht hsin r, vortexFactorRaw_apply,
    heisenbergLadderOp_apply, heisenbergX_apply, heisenbergZ_apply, partialX_apply, partialY_apply,
    partialZ_apply, hpart0, hpart1, hpart2]
  change -(C * (C * (r 0 : ℂ) + S * (r 1 : ℂ)) * psi0Evolved m ω R σ L hbar t r +
      (2 * Complex.I * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * S) * (C * _ + S * _)) +
      Complex.I * ((r 2 : ℂ) * psi0Evolved m ω R σ L hbar t r +
        (Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ)) * _) =
      (-(betaX m ω σ hbar t * alphaX m ω hbar t r) +
        Complex.I * betaZ m σ hbar t * alphaZ m hbar t r) * psi0Evolved m ω R σ L hbar t r
  have hcs : C ^ 2 + S ^ 2 = 1 := by dsimp [C, S]; exact_mod_cast Real.cos_sq_add_sin_sq (ω / 2 * t)
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  field_simp [hmC, hωC, hhbarC, htC, hS_ne]; ring_nf; simp only [Complex.I_sq, hI3]
  linear_combination
    (-(betaX m ω σ hbar t * alphaX m ω hbar t r * psi0Evolved m ω R σ L hbar t r)) * hcs

/-- Counterexample showing `(3.11)` is state-specific: on a smooth nonvanishing plane wave
`φ(x) = exp(i x₂)`, `heisenbergLadderOp` differs from multiplication by `vortexFactor` whenever
`0 < m`, `0 < hbar`, and `t ≠ 0`. -/
theorem heisenbergLadderOp_depends_on_momentum_counterexample {m hbar t : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (ω σ : ℝ) :
    ∃ (φ : Euclid3 → ℂ) (r : Euclid3), ContDiff ℝ ⊤ φ ∧ (∀ x, φ x ≠ 0) ∧
      heisenbergLadderOp m ω hbar t φ r ≠ vortexFactor m ω σ hbar t r * φ r := by
  let φ : Euclid3 → ℂ := fun x ↦ Complex.exp (Complex.I * (x 2 : ℂ))
  refine ⟨φ, 0, (contDiff_const.mul (coordC' 2).contDiff).cexp, fun x ↦ Complex.exp_ne_zero _, ?_⟩
  have hfd : HasFDerivAt φ (Complex.I • coordC' 2) 0 :=
    ((Complex.hasDerivAt_exp _).comp_hasFDerivAt 0
      ((hasFDerivAt_coordC' 2 0).const_mul Complex.I)).congr_fderiv
      (by ext w; simp [coordC'_apply, smul_eq_mul])
  rw [heisenbergLadderOp_apply, heisenbergX_apply, heisenbergZ_apply, partialX_apply,
    partialY_apply, partialZ_apply, hfd.fderiv,
    show vortexFactor m ω σ hbar t 0 = 0 by simp [vortexFactor_apply], zero_mul]
  simp only [PiLp.zero_apply, Complex.ofReal_zero, smul_apply, coordC'_single, Fin.reduceEq,
    ite_false, mul_zero, zero_mul, add_zero, ite_true, smul_eq_mul, mul_one]
  rw [show -(0 : ℂ) + Complex.I * (0 + Complex.I * (hbar : ℂ) * (t : ℂ) / (m : ℂ) * Complex.I) =
    -Complex.I * ((hbar : ℂ) * (t : ℂ) / (m : ℂ)) by ring_nf; simp]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hhbar.ne')
      (Complex.ofReal_ne_zero.mpr ht)) (Complex.ofReal_ne_zero.mpr hm.ne'))

end Papers.arxiv_1202_5462

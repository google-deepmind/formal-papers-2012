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

public import Papers.arxiv_1202_5462.NonrelativisticLimit
public import Papers.arxiv_1202_5462.GaussianEvolution
public import Papers.arxiv_1202_5462.NodalLineAndOAM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spin Helicity Conservation, OAM Half-Frequency Precession, and Solenoid Aharonov-Bohm States

This module formalizes the remaining Section 2 spin-helicity vs. OAM-precession results
(`ElectronOAM-arXiv.tex:193-206`) and Section 5 Aharonov-Bohm solenoid and `m`-vortex parallel-beam
results (`ElectronOAM-arXiv.tex:762-787`) of Gallatin and McMorran, *Propagation of Vortex Electron
Wave Functions in a Magnetic Field*, using standard Lean axioms:

1. **Spin precession (`g_S = 2`) and helicity conservation vs. OAM (`g_L = 1`)**:
   `spinPrecess` solving `i ħ ∂_t u = -s (g_S e B / (2m)) S_z u`, exact rotation of the 3D spin
   expectation vector `spinExp`, invariance of spin helicity `⟨S(t)⟩ · v(t)` along the cyclotron
   orbit `cyclotronVelocity`, and failure of helicity invariance at the half-frequency OAM rate
   `ω / 2` (`g_L = 1`).
2. **Long thin solenoid gauge potential and Aharonov-Bohm core suppression (`Section 5`)**:
   exterior potential `solenoidExtGauge` (`|A| = |Φ| / (2π ρ)`), zero exterior field
   `curl3 (solenoidExtGauge Φ) = 0`, divergence-free gauge, nonvanishing exterior potential `A ≠ 0`
   for `Φ ≠ 0`, boundary continuity with interior `symmGauge3 B`, quantized flux line integral
   `∮ A · dr = Φ`, and parallel `m`-vortex states `psiMParallelInit` with `L_z ψ_m = m ħ ψ_m`,
   `z`-axis node, radial peak at `ρ = √m σ`, and exponential core suppression inside the solenoid.
-/

public section

namespace Papers.arxiv_1202_5462

open Complex
open scoped RealInnerProductSpace

/-! ### 1. Spin Helicity Conservation (`g_S = 2`) and OAM Precession (`g_L = 1`) -/

/-- Exact two-component spinor precession under `i ħ ∂_t u = -s (g_S e B / (2m)) S_z u` with
`g_S = 2` and `ω = e B / m`. -/
noncomputable def spinPrecess (s ω t : ℝ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 0,
    Complex.exp (-Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 1]

/-- Unapplied definition of `spinPrecess`. -/
theorem spinPrecess_def (s ω t : ℝ) (u : Fin 2 → ℂ) :
    spinPrecess s ω t u =
      ![Complex.exp (Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 0,
        Complex.exp (-Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 1] :=
  (rfl)

/-- Component evaluation of `spinPrecess` at `0` and `1`. -/
@[simp]
theorem spinPrecess_zero_comp (s ω t : ℝ) (u : Fin 2 → ℂ) :
    spinPrecess s ω t u 0 = Complex.exp (Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 0 :=
  (rfl)

/-- Component evaluation of `spinPrecess` at `1`. -/
@[simp]
theorem spinPrecess_one_comp (s ω t : ℝ) (u : Fin 2 → ℂ) :
    spinPrecess s ω t u 1 = Complex.exp (-Complex.I * ((s * ω * t / 2 : ℝ) : ℂ)) * u 1 :=
  (rfl)

/-- At `t = 0`, `spinPrecess` reduces to the initial spinor `u`. -/
@[simp]
theorem spinPrecess_zero (s ω : ℝ) (u : Fin 2 → ℂ) : spinPrecess s ω 0 u = u := by
  ext i; fin_cases i <;> simp

/-- `spinPrecess` satisfies the Pauli spin-Zeeman Schrödinger equation
`i ħ ∂_t u(t) = -s (g_S e B / (2m)) S_z u(t)` for `g_S = 2` and `e * B = m * ω`. -/
theorem hasDerivAt_spinPrecess {m e B ω hbar : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (hω : e * B = m * ω) (s t : ℝ) (u : Fin 2 → ℂ) :
    HasDerivAt (fun τ ↦ spinPrecess s ω τ u)
      (-(Complex.I / (hbar : ℂ)) •
        (-(s * (gS * (e * B / (2 * m))) : ℝ) : ℂ) •
          spinAngularMomentum hbar 2 (spinPrecess s ω t u)) t := by
  have hθ : HasDerivAt (fun τ : ℝ ↦ ((s * ω * τ / 2 : ℝ) : ℂ)) ((s * ω / 2 : ℝ) : ℂ) t := by
    have h0 : HasDerivAt (fun τ : ℝ ↦ s * ω * τ / 2) (s * ω / 2) t := by
      rw [show (fun τ : ℝ ↦ s * ω * τ / 2) = fun τ ↦ (s * ω / 2) * τ by ext τ; ring]
      simpa using (hasDerivAt_id t).const_mul (s * ω / 2)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h0
  have hd0 : HasDerivAt (fun τ ↦ spinPrecess s ω τ u 0)
      ((Complex.I * ((s * ω / 2 : ℝ) : ℂ)) * spinPrecess s ω t u 0) t := by
    refine (((Complex.hasDerivAt_exp _).comp t (hθ.const_mul Complex.I)).mul_const
      (u 0)).congr_deriv ?_
    simp [spinPrecess_zero_comp]; ring
  have hd1 : HasDerivAt (fun τ ↦ spinPrecess s ω τ u 1)
      ((-Complex.I * ((s * ω / 2 : ℝ) : ℂ)) * spinPrecess s ω t u 1) t := by
    refine (((Complex.hasDerivAt_exp _).comp t (hθ.const_mul (-Complex.I))).mul_const
      (u 1)).congr_deriv ?_
    simp [spinPrecess_one_comp]; ring
  have hpi : HasDerivAt (fun τ ↦ spinPrecess s ω τ u)
      ![Complex.I * ((s * ω / 2 : ℝ) : ℂ) * spinPrecess s ω t u 0,
        -Complex.I * ((s * ω / 2 : ℝ) : ℂ) * spinPrecess s ω t u 1] t := by
    have hfd : HasFDerivAt (fun τ (i : Fin 2) ↦ spinPrecess s ω τ u i)
        (ContinuousLinearMap.pi
          ![ContinuousLinearMap.toSpanSingleton ℝ
              (Complex.I * ((s * ω / 2 : ℝ) : ℂ) * spinPrecess s ω t u 0),
            ContinuousLinearMap.toSpanSingleton ℝ
              (-Complex.I * ((s * ω / 2 : ℝ) : ℂ) * spinPrecess s ω t u 1)]) t := by
      refine hasFDerivAt_pi.mpr fun i : Fin 2 ↦ ?_
      fin_cases i
      · exact hd0.hasFDerivAt
      · exact hd1.hasFDerivAt
    refine (hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      ext i; fin_cases i <;> rfl)).hasDerivAt.congr_deriv ?_
    ext i; fin_cases i <;> simp
  refine hpi.congr_deriv ?_
  ext i; fin_cases i
  · have hmv : (pauliMat 2).mulVec (spinPrecess s ω t u) =
        ![spinPrecess s ω t u 0, -spinPrecess s ω t u 1] := by
      ext j; fin_cases j <;> · rw [pauliMat_two]; simp [Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, Pi.smul_apply, spinAngularMomentum_apply, show (2 : Fin 3) = 2 from rfl,
      hmv]
    simp [gS_def, spinPrecess_zero_comp]
    field_simp [Complex.ofReal_ne_zero.mpr hhbar, Complex.ofReal_ne_zero.mpr hm]
    have hωC : (e : ℂ) * (B : ℂ) = (m : ℂ) * (ω : ℂ) := by exact_mod_cast hω
    linear_combination -((s : ℂ) * u 0) * hωC
  · have hmv : (pauliMat 2).mulVec (spinPrecess s ω t u) =
        ![spinPrecess s ω t u 0, -spinPrecess s ω t u 1] := by
      ext j; fin_cases j <;> · rw [pauliMat_two]; simp [Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, Pi.smul_apply, spinAngularMomentum_apply, show (2 : Fin 3) = 2 from rfl,
      hmv]
    simp [gS_def, spinPrecess_one_comp]
    field_simp [Complex.ofReal_ne_zero.mpr hhbar, Complex.ofReal_ne_zero.mpr hm]
    have hωC : (e : ℂ) * (B : ℂ) = (m : ℂ) * (ω : ℂ) := by exact_mod_cast hω
    linear_combination -((s : ℂ) * u 1) * hωC

/-- Expectation value `⟨u | S_k | u⟩` of the `k`-th spin angular momentum component. -/
noncomputable def spinExp (hbar : ℝ) (u : Fin 2 → ℂ) (k : Fin 3) : ℝ :=
  (∑ a : Fin 2, star (u a) * spinAngularMomentum hbar k u a).re

/-- Unapplied definition of `spinExp`. -/
theorem spinExp_def (hbar : ℝ) (u : Fin 2 → ℂ) (k : Fin 3) :
    spinExp hbar u k = (∑ a : Fin 2, star (u a) * spinAngularMomentum hbar k u a).re := (rfl)

private theorem pauliMat_zero_mulVec (u : Fin 2 → ℂ) : (pauliMat 0).mulVec u = ![u 1, u 0] := by
  ext i; fin_cases i <;> · rw [pauliMat_zero]; simp [Matrix.mulVec, dotProduct]

private theorem pauliMat_one_mulVec (u : Fin 2 → ℂ) :
    (pauliMat 1).mulVec u = ![-(Complex.I * u 1), Complex.I * u 0] := by
  ext i; fin_cases i <;> · rw [pauliMat_one]; simp [Matrix.mulVec, dotProduct]

private theorem pauliMat_two_mulVec (u : Fin 2 → ℂ) : (pauliMat 2).mulVec u = ![u 0, -u 1] := by
  ext i; fin_cases i <;> · rw [pauliMat_two]; simp [Matrix.mulVec, dotProduct]

private theorem spinExp_zero_eq (hbar : ℝ) (u : Fin 2 → ℂ) :
    spinExp hbar u 0 = hbar * (star (u 0) * u 1).re := by
  rw [spinExp_def, Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_zero_mulVec]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private theorem spinExp_one_eq (hbar : ℝ) (u : Fin 2 → ℂ) :
    spinExp hbar u 1 = hbar * (star (u 0) * u 1).im := by
  rw [spinExp_def, Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_one_mulVec]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

private theorem spinExp_two_eq (hbar : ℝ) (u : Fin 2 → ℂ) :
    spinExp hbar u 2 = hbar / 2 * (Complex.normSq (u 0) - Complex.normSq (u 1)) := by
  rw [spinExp_def, Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_two_mulVec]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.normSq_apply]
  ring

/-- Hermiticity: the complex inner product `⟨u | S_k | u⟩` is purely real (`= spinExp`). -/
theorem sum_star_mul_spinAngularMomentum_eq_real (hbar : ℝ) (u : Fin 2 → ℂ) (k : Fin 3) :
    ∑ a : Fin 2, star (u a) * spinAngularMomentum hbar k u a = ((spinExp hbar u k : ℝ) : ℂ) := by
  have him : (∑ a : Fin 2, star (u a) * spinAngularMomentum hbar k u a).im = 0 := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · rw [Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_zero_mulVec]
      push_cast
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im]
      ring
    · rw [Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_one_mulVec]
      push_cast
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    · rw [Fin.sum_univ_two, spinAngularMomentum_apply, pauliMat_two_mulVec]
      push_cast
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
  exact Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)

/-- Exact planar spin precession at the cyclotron frequency (`g_S = 2`): `spinPrecess s ω t u`
rotates `(⟨S_x⟩, ⟨S_y⟩)` by `-s ω t` while keeping `⟨S_z⟩` fixed. -/
theorem spinExp_spinPrecess (s ω t hbar : ℝ) (u : Fin 2 → ℂ) :
    spinExp hbar (spinPrecess s ω t u) 0 =
      Real.cos (s * ω * t) * spinExp hbar u 0 + Real.sin (s * ω * t) * spinExp hbar u 1 ∧
    spinExp hbar (spinPrecess s ω t u) 1 =
      -Real.sin (s * ω * t) * spinExp hbar u 0 + Real.cos (s * ω * t) * spinExp hbar u 1 ∧
    spinExp hbar (spinPrecess s ω t u) 2 = spinExp hbar u 2 := by
  set θ : ℝ := s * ω * t
  have he0 : star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hprod : star (spinPrecess s ω t u 0) * spinPrecess s ω t u 1 =
      Complex.exp (-Complex.I * (θ : ℂ)) * (star (u 0) * u 1) := by
    rw [spinPrecess_zero_comp, spinPrecess_one_comp, star_mul, mul_comm (star (u 0))]
    change star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) * star (u 0) *
      (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * u 1) = _
    rw [he0]
    calc Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * star (u 0) *
          (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * u 1)
        = (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) * (star (u 0) * u 1) := by ring
      _ = Complex.exp (-Complex.I * (θ : ℂ)) * (star (u 0) * u 1) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have he_m : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hn0 : Complex.normSq (spinPrecess s ω t u 0) = Complex.normSq (u 0) := by
    rw [spinPrecess_zero_comp, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
      show ‖Complex.exp (Complex.I * ((s * ω * t / 2 : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _]
    ring
  have hn1 : Complex.normSq (spinPrecess s ω t u 1) = Complex.normSq (u 1) := by
    rw [spinPrecess_one_comp, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
      show -Complex.I * ((s * ω * t / 2 : ℝ) : ℂ) =
        ((-(s * ω * t / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [spinExp_zero_eq, spinExp_zero_eq, spinExp_one_eq, hprod, he_m]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, one_mul,
      Complex.mul_im]
    ring
  · rw [spinExp_one_eq, spinExp_zero_eq, spinExp_one_eq, hprod, he_m]
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, one_mul,
      Complex.mul_re]
    ring
  · rw [spinExp_two_eq, spinExp_two_eq, hn0, hn1]

/-- Classical cyclotron velocity `!₂[s ω R sin(ω t), ω R cos(ω t), 0]` matching `deriv
(cyclotronCenter ω R)` at `s = -1`. -/
noncomputable def cyclotronVelocity (s ω R t : ℝ) : Euclid3 :=
  !₂[s * ω * R * Real.sin (ω * t), ω * R * Real.cos (ω * t), 0]

/-- Unapplied definition of `cyclotronVelocity`. -/
theorem cyclotronVelocity_def (s ω R : ℝ) :
    cyclotronVelocity s ω R =
      fun t ↦ !₂[s * ω * R * Real.sin (ω * t), ω * R * Real.cos (ω * t), 0] :=
  (rfl)

/-- Evaluation formula for `cyclotronVelocity`. -/
@[simp]
theorem cyclotronVelocity_apply (s ω R t : ℝ) :
    cyclotronVelocity s ω R t =
      !₂[s * ω * R * Real.sin (ω * t), ω * R * Real.cos (ω * t), 0] :=
  (rfl)

/-- At `s = -1`, `cyclotronVelocity (-1) ω R t` equals `deriv (cyclotronCenter ω R) t`. -/
theorem cyclotronVelocity_neg_one_eq_deriv (ω R t : ℝ) :
    cyclotronVelocity (-1) ω R t = deriv (cyclotronCenter ω R) t := by
  have hθ : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hx : HasDerivAt (fun τ : ℝ ↦ R * (Real.cos (ω * τ) - 1))
      (-ω * R * Real.sin (ω * t)) t := by
    refine (((Real.hasDerivAt_cos (ω * t)).comp t hθ).sub_const 1 |>.const_mul R).congr_deriv ?_
    ring
  have hy : HasDerivAt (fun τ : ℝ ↦ R * Real.sin (ω * τ)) (ω * R * Real.cos (ω * t)) t := by
    refine (((Real.hasDerivAt_sin (ω * t)).comp t hθ).const_mul R).congr_deriv ?_; ring
  have hfd : HasFDerivAt (fun τ (i : Fin 3) ↦
      ![R * (Real.cos (ω * τ) - 1), R * Real.sin (ω * τ), 0] i)
      (ContinuousLinearMap.pi
        ![ContinuousLinearMap.toSpanSingleton ℝ (-ω * R * Real.sin (ω * t)),
          ContinuousLinearMap.toSpanSingleton ℝ (ω * R * Real.cos (ω * t)), 0]) t := by
    refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_
    fin_cases i
    · exact hx.hasFDerivAt
    · exact hy.hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) t
  let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hd : HasDerivAt (cyclotronCenter ω R)
      !₂[-ω * R * Real.sin (ω * t), ω * R * Real.cos (ω * t), 0] t := by
    refine ((hclm.hasFDerivAt.comp t hfd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by
        rw [cyclotronCenter_apply]; ext i; fin_cases i <;> rfl)).hasDerivAt.congr_deriv ?_
    ext i; fin_cases i <;> simp [hclm]
  rw [hd.deriv, cyclotronVelocity_apply]
  ext i; fin_cases i <;> simp

/-- Spin helicity conservation (`ElectronOAM-arXiv.tex:197-200`): because `g_S = 2`, the spin
expectation vector rotates at the cyclotron frequency `ω`, so `⟨S(t)⟩ · v(t)` is constant in `t`. -/
theorem spinHelicity_const {s : ℝ} (hs : s ^ 2 = 1) (ω R t hbar : ℝ) (u : Fin 2 → ℂ) :
    let S_t : Euclid3 := !₂[spinExp hbar (spinPrecess s ω t u) 0,
        spinExp hbar (spinPrecess s ω t u) 1, spinExp hbar (spinPrecess s ω t u) 2]
    ⟪S_t, cyclotronVelocity s ω R t⟫ = ω * R * spinExp hbar u 1 := by
  intro S_t
  rcases spinExp_spinPrecess s ω t hbar u with ⟨hx, hy, _⟩
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have hcos : Real.cos (s * ω * t) = Real.cos (ω * t) := by
    rcases hs_cases with rfl | rfl <;> simp [Real.cos_neg]
  have hsin : Real.sin (s * ω * t) = s * Real.sin (ω * t) := by
    rcases hs_cases with rfl | rfl <;> simp [Real.sin_neg]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [S_t, cyclotronVelocity_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
  rw [hx, hy, hcos, hsin]
  linear_combination (ω * R * Real.sin (ω * t) ^ 2 * spinExp hbar u 1) * hs +
    (ω * R * spinExp hbar u 1) * Real.cos_sq_add_sin_sq (ω * t)

/-- OAM precession at half the cyclotron frequency (`g_L = 1`): rotation of `(L_x, L_y)` by
`-s g_L (ω / 2) t = -s (ω / 2) t`. -/
noncomputable def oamPrecess (s ω t : ℝ) (L0 : Euclid3) : Euclid3 :=
  !₂[Real.cos (s * (gL * (ω / 2)) * t) * L0 0 + Real.sin (s * (gL * (ω / 2)) * t) * L0 1,
    -Real.sin (s * (gL * (ω / 2)) * t) * L0 0 + Real.cos (s * (gL * (ω / 2)) * t) * L0 1, L0 2]

/-- Contrast with spin (`ElectronOAM-arXiv.tex:200-202`): because `g_L = 1`, a vector precessing
at the orbital rate `ω / 2` does not preserve helicity `L(t) · v(t)`, which oscillates as
`ω R L_y cos(ω t / 2)` and reverses sign after one period `τ = 2π / ω`. -/
theorem oamHelicity_nonconst {s : ℝ} (hs : s ^ 2 = 1) (ω R L_y t : ℝ) :
    ⟪oamPrecess s ω t !₂[0, L_y, 0], cyclotronVelocity s ω R t⟫ =
      ω * R * L_y * Real.cos (ω / 2 * t) := by
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have hcos : Real.cos (s * (gL * (ω / 2)) * t) = Real.cos (ω / 2 * t) := by
    rcases hs_cases with rfl | rfl <;> simp [gL_def, Real.cos_neg]
  have hsin : Real.sin (s * (gL * (ω / 2)) * t) = s * Real.sin (ω / 2 * t) := by
    rcases hs_cases with rfl | rfl <;> simp [gL_def, Real.sin_neg]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [oamPrecess, cyclotronVelocity_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial, mul_zero, zero_add, add_zero]
  rw [hcos, hsin, show ω * t = 2 * (ω / 2 * t) by ring, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination (2 * ω * R * L_y * Real.sin (ω / 2 * t) ^ 2 * Real.cos (ω / 2 * t)) * hs +
    (ω * R * L_y * Real.cos (ω / 2 * t)) * Real.cos_sq_add_sin_sq (ω / 2 * t)

/-- Helicity-failure witness for `oamPrecess`: when `ω ≠ 0`, `R ≠ 0`, `L_y ≠ 0`, and `s^2 = 1`,
`oamPrecess` flips sign between `t = 0` and `t = τ = 2π / ω`. -/
theorem oamHelicity_period_sign_flip {s ω R L_y : ℝ} (hs : s ^ 2 = 1) (hω : ω ≠ 0)
    (hR : R ≠ 0) (hL : L_y ≠ 0) :
    ⟪oamPrecess s ω (cyclotronPeriod ω) !₂[0, L_y, 0],
      cyclotronVelocity s ω R (cyclotronPeriod ω)⟫ =
      -⟪oamPrecess s ω 0 !₂[0, L_y, 0], cyclotronVelocity s ω R 0⟫ ∧
    ⟪oamPrecess s ω (cyclotronPeriod ω) !₂[0, L_y, 0],
      cyclotronVelocity s ω R (cyclotronPeriod ω)⟫ ≠
      ⟪oamPrecess s ω 0 !₂[0, L_y, 0], cyclotronVelocity s ω R 0⟫ := by
  rw [oamHelicity_nonconst hs, oamHelicity_nonconst hs, cyclotronPeriod_apply,
    show ω / 2 * (2 * Real.pi / ω) = Real.pi by field_simp [hω],
    Real.cos_pi, mul_zero, Real.cos_zero]
  refine ⟨by ring, fun h ↦ ?_⟩
  have hz : ω * R * L_y = 0 := by linarith
  exact hL ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hω hR))

/-! ### 2. Solenoid Aharonov-Bohm Potential and Parallel `m`-Vortex States (`Section 5`) -/

/-- Exterior vector potential `A(r) = (Φ / (2π ρ²)) (-y, x, 0)` of a thin solenoid along the
`z`-axis (`ElectronOAM-arXiv.tex:771-774`), scaling as `|Φ| / (2π ρ)`. -/
noncomputable def solenoidExtGauge (Φ : ℝ) (r : Euclid3) : Euclid3 :=
  !₂[-(Φ / (2 * Real.pi)) * (r 1 / (r 0 ^ 2 + r 1 ^ 2)),
    (Φ / (2 * Real.pi)) * (r 0 / (r 0 ^ 2 + r 1 ^ 2)), 0]

/-- Unapplied definition of `solenoidExtGauge`. -/
theorem solenoidExtGauge_def (Φ : ℝ) : solenoidExtGauge Φ =
    fun r : Euclid3 ↦ !₂[-(Φ / (2 * Real.pi)) * (r 1 / (r 0 ^ 2 + r 1 ^ 2)),
      (Φ / (2 * Real.pi)) * (r 0 / (r 0 ^ 2 + r 1 ^ 2)), 0] :=
  (rfl)

/-- Evaluation formula for `solenoidExtGauge`. -/
@[simp]
theorem solenoidExtGauge_apply (Φ : ℝ) (r : Euclid3) :
    solenoidExtGauge Φ r = !₂[-(Φ / (2 * Real.pi)) * (r 1 / (r 0 ^ 2 + r 1 ^ 2)),
      (Φ / (2 * Real.pi)) * (r 0 / (r 0 ^ 2 + r 1 ^ 2)), 0] :=
  (rfl)

/-- Exterior solenoid gauge norm `‖A(r)‖ = |Φ| / (2π √(x² + y²))` (`1 / ρ` decay). -/
theorem norm_solenoidExtGauge (Φ : ℝ) {r : Euclid3} (hr : r 0 ^ 2 + r 1 ^ 2 ≠ 0) :
    ‖solenoidExtGauge Φ r‖ = |Φ| / (2 * Real.pi * Real.sqrt (r 0 ^ 2 + r 1 ^ 2)) := by
  have hρ_pos : 0 < r 0 ^ 2 + r 1 ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr.symm
  have hns : ‖solenoidExtGauge Φ r‖ ^ 2 =
      (|Φ| / (2 * Real.pi * Real.sqrt (r 0 ^ 2 + r 1 ^ 2))) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [solenoidExtGauge_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, div_pow, mul_pow, Real.sq_sqrt hρ_pos.le]
    field_simp [Real.pi_ne_zero, hρ_pos.ne']; ring
  have h1 : 0 ≤ ‖solenoidExtGauge Φ r‖ := norm_nonneg _
  have h2 : 0 ≤ |Φ| / (2 * Real.pi * Real.sqrt (r 0 ^ 2 + r 1 ^ 2)) := by positivity
  nlinarith

/-- Nonvanishing exterior vector potential: `solenoidExtGauge Φ r ≠ 0` whenever `Φ ≠ 0` and
`r 0 ^ 2 + r 1 ^ 2 ≠ 0`. -/
theorem solenoidExtGauge_ne_zero {Φ : ℝ} (hΦ : Φ ≠ 0) {r : Euclid3}
    (hr : r 0 ^ 2 + r 1 ^ 2 ≠ 0) : solenoidExtGauge Φ r ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_solenoidExtGauge Φ hr]
  exact div_ne_zero (abs_ne_zero.mpr hΦ)
    (mul_ne_zero Real.two_pi_pos.ne' (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr.symm)).ne')

private theorem hasFDerivAt_solenoidExtGauge (Φ : ℝ) {r : Euclid3} (hr : r 0 ^ 2 + r 1 ^ 2 ≠ 0) :
    let ρ2 : ℝ := r 0 ^ 2 + r 1 ^ 2
    let c : ℝ := Φ / (2 * Real.pi)
    let p0 : Euclid3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
    let p1 : Euclid3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
    let d0 : Euclid3 →L[ℝ] ℝ := (2 * c * r 0 * r 1 / ρ2 ^ 2) • p0 +
      (-c * (r 0 ^ 2 - r 1 ^ 2) / ρ2 ^ 2) • p1
    let d1 : Euclid3 →L[ℝ] ℝ := (c * (r 1 ^ 2 - r 0 ^ 2) / ρ2 ^ 2) • p0 +
      (-2 * c * r 0 * r 1 / ρ2 ^ 2) • p1
    HasFDerivAt (solenoidExtGauge Φ)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![d0, d1, 0])) r := by
  intro ρ2 c p0 p1 d0 d1
  have hp0 : HasFDerivAt (fun y : Euclid3 ↦ y 0) p0 r := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Euclid3 ↦ y 1) p1 r := p1.hasFDerivAt
  have hρ : HasFDerivAt (fun y : Euclid3 ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * r 0) • p0 + (2 * r 1) • p1) r := by
    refine ((hp0.pow 2).add (hp1.pow 2)).congr_fderiv ?_
    ext w; simp [p0, p1]
  have hd0 : HasFDerivAt (fun y : Euclid3 ↦ -c * (y 1 / (y 0 ^ 2 + y 1 ^ 2))) d0 r := by
    refine (((hp1.fun_mul ((hasDerivAt_inv hr).comp_hasFDerivAt r hρ)).const_mul
      (-c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [div_eq_mul_inv]; rfl)).congr_fderiv ?_
    ext w; simp only [smul_apply, add_apply, smul_eq_mul, PiLp.proj_apply, d0, p0, p1]
    dsimp [ρ2]; field_simp [hr]; ring
  have hd1 : HasFDerivAt (fun y : Euclid3 ↦ c * (y 0 / (y 0 ^ 2 + y 1 ^ 2))) d1 r := by
    refine (((hp0.fun_mul ((hasDerivAt_inv hr).comp_hasFDerivAt r hρ)).const_mul
      c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [div_eq_mul_inv]; rfl)).congr_fderiv ?_
    ext w; simp only [smul_apply, add_apply, smul_eq_mul, PiLp.proj_apply, d1, p0, p1]
    dsimp [ρ2]; field_simp [hr]; ring
  have hpi' : HasFDerivAt (fun y : Euclid3 ↦
      ![-c * (y 1 / (y 0 ^ 2 + y 1 ^ 2)), c * (y 0 / (y 0 ^ 2 + y 1 ^ 2)), 0])
      (ContinuousLinearMap.pi ![d0, d1, 0]) r := by
    refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hasFDerivAt_const 0 r
  let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  refine (hclm.hasFDerivAt.comp r hpi').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [solenoidExtGauge_apply]; ext i; fin_cases i <;> rfl

/-- Zero magnetic field outside the solenoid: `curl3 (solenoidExtGauge Φ) r = ![0, 0, 0]` on the
entire exterior region `r 0 ^ 2 + r 1 ^ 2 ≠ 0`. -/
theorem curl3_solenoidExtGauge (Φ : ℝ) {r : Euclid3} (hr : r 0 ^ 2 + r 1 ^ 2 ≠ 0) :
    curl3 (solenoidExtGauge Φ) r = ![0, 0, 0] := by
  rw [curl3_apply, (hasFDerivAt_solenoidExtGauge Φ hr).fderiv]
  ext i; fin_cases i
  · simp
  · simp
  · simp; ring

/-- Coulomb gauge outside the solenoid: `div3 (solenoidExtGauge Φ) r = 0` on
`r 0 ^ 2 + r 1 ^ 2 ≠ 0`. -/
theorem div3_solenoidExtGauge (Φ : ℝ) {r : Euclid3} (hr : r 0 ^ 2 + r 1 ^ 2 ≠ 0) :
    div3 (solenoidExtGauge Φ) r = 0 := by
  rw [div3_apply, Fin.sum_univ_three, (hasFDerivAt_solenoidExtGauge Φ hr).fderiv]
  simp; ring

/-- Interior-exterior boundary match on the solenoid cylinder `r 0 ^ 2 + r 1 ^ 2 = R₀ ^ 2`:
when `Φ = π R₀² B`, the exterior `1/ρ` vector potential matches `symmGauge3 B r`. -/
theorem solenoidExtGauge_boundary_match {R₀ B : ℝ} (hR₀ : R₀ ≠ 0) {r : Euclid3}
    (hr : r 0 ^ 2 + r 1 ^ 2 = R₀ ^ 2) :
    solenoidExtGauge (Real.pi * R₀ ^ 2 * B) r = symmGauge3 B r := by
  rw [solenoidExtGauge_apply, symmGauge3_apply, hr]
  ext i; fin_cases i
  · simp; field_simp [Real.pi_ne_zero, hR₀]
  · simp; field_simp [Real.pi_ne_zero, hR₀]
  · simp

/-- Quantized magnetic flux line integral `∮ A · dr = Φ` around any circle of radius `ρ > 0`
enclosing the solenoid axis. -/
theorem circle_lineIntegral_solenoidExtGauge (Φ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (z0 : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪solenoidExtGauge Φ !₂[ρ * Real.cos θ, ρ * Real.sin θ, z0],
        !₂[-ρ * Real.sin θ, ρ * Real.cos θ, 0]⟫ = Φ := by
  have hint : ∀ θ : ℝ,
      ⟪solenoidExtGauge Φ !₂[ρ * Real.cos θ, ρ * Real.sin θ, z0],
        !₂[-ρ * Real.sin θ, ρ * Real.cos θ, 0]⟫ = Φ / (2 * Real.pi) := fun θ ↦ by
    have hdenom : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [solenoidExtGauge_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
    rw [hdenom]
    have hid : (-ρ * Real.sin θ) * (-(Φ / (2 * Real.pi)) * (ρ * Real.sin θ / ρ ^ 2)) +
        (ρ * Real.cos θ) * ((Φ / (2 * Real.pi)) * (ρ * Real.cos θ / ρ ^ 2)) =
        Φ / (2 * Real.pi) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      field_simp [Real.pi_ne_zero, hρ]; ring
    rw [hid, Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [hint, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

/-- Parallel Gaussian beam carrying `m : ℕ` units of axial orbital angular momentum (`Section 5`),
extending `psi0ParallelInit` by `(x + i y)^m`. -/
noncomputable def psiMParallelInit (m : ℕ) (σ L p hbar : ℝ) (r : Euclid3) : ℂ :=
  ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m * psi0ParallelInit σ L p hbar r

/-- Unapplied definition of `psiMParallelInit`. -/
theorem psiMParallelInit_def (m : ℕ) (σ L p hbar : ℝ) :
    psiMParallelInit m σ L p hbar = fun r : Euclid3 ↦
      ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m * psi0ParallelInit σ L p hbar r :=
  (rfl)

/-- Evaluation formula for `psiMParallelInit`. -/
@[simp]
theorem psiMParallelInit_apply (m : ℕ) (σ L p hbar : ℝ) (r : Euclid3) :
    psiMParallelInit m σ L p hbar r =
      ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m * psi0ParallelInit σ L p hbar r :=
  (rfl)

/-- At `m = 0`, `psiMParallelInit` reduces to `psi0ParallelInit`. -/
theorem psiMParallelInit_zero (σ L p hbar : ℝ) (r : Euclid3) :
    psiMParallelInit 0 σ L p hbar r = psi0ParallelInit σ L p hbar r := by
  simp [psiMParallelInit_apply]

/-- Axial node on the `z`-axis (`x = y = 0`) for every nonzero vortex charge `m ≥ 1`. -/
theorem psiMParallelInit_z_axis_eq_zero {m : ℕ} (hm : 0 < m) (σ L p hbar z : ℝ) :
    psiMParallelInit m σ L p hbar !₂[0, 0, z] = 0 := by
  simp [psiMParallelInit_apply, zero_pow hm.ne']

private theorem euclid3_single_apply' (j i : Fin 3) :
    (EuclideanSpace.single j (1 : ℝ) : Euclid3) i = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> simp

/-- Axial OAM eigenvalue `L_z ψ_m = m ħ ψ_m` for every `m : ℕ`. -/
theorem angMomZ_psiMParallelInit (m : ℕ) (σ L p hbar : ℝ) (r : Euclid3) :
    angMomZ hbar (psiMParallelInit m σ L p hbar) r =
      ((m : ℂ) * (hbar : ℂ)) * psiMParallelInit m σ L p hbar r := by
  let pC (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)
  let A0 : ℂ := -((2 * (σ : ℂ) ^ 2)⁻¹)
  let B0 : ℂ := -((2 * (L : ℂ) ^ 2)⁻¹)
  let μ0 : ℂ := Complex.I / (hbar : ℂ) * (p : ℂ)
  let C0 : ℂ := (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹
  let q (y : Euclid3) : ℂ := A0 * ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) + B0 * (y 2 : ℂ) ^ 2 +
    μ0 * (y 2 : ℂ)
  have hq : HasFDerivAt q (A0 • ((2 * (r 0 : ℂ)) • pC 0 + (2 * (r 1 : ℂ)) • pC 1) +
      (B0 * (2 * (r 2 : ℂ)) + μ0) • pC 2) r := by
    have h0 := (pC 0).hasFDerivAt (x := r)
    have h1 := (pC 1).hasFDerivAt (x := r)
    have h2 := (pC 2).hasFDerivAt (x := r)
    refine (((((h0.pow 2).add (h1.pow 2)).const_mul A0).add ((h2.pow 2).const_mul B0)).add
      (h2.const_mul μ0)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, pC,
      Complex.ofRealCLM_apply, PiLp.proj_apply]
    ring
  have hpsi0 : HasFDerivAt (psi0ParallelInit σ L p hbar)
      (C0 • (Complex.exp (q r) • (A0 • ((2 * (r 0 : ℂ)) • pC 0 + (2 * (r 1 : ℂ)) • pC 1) +
        (B0 * (2 * (r 2 : ℂ)) + μ0) • pC 2))) r := by
    refine (((Complex.hasDerivAt_exp (q r)).comp_hasFDerivAt r hq).const_mul
      C0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [psi0ParallelInit_apply]; dsimp [C0, q, A0, B0, μ0]; ring_nf
  have hpow : HasFDerivAt (fun y : Euclid3 ↦ ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m)
      (((m : ℂ) * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ (m - 1)) •
        (pC 0 + Complex.I • pC 1)) r := by
    have hlin : HasFDerivAt (fun y : Euclid3 ↦ (y 0 : ℂ) + Complex.I * (y 1 : ℂ))
        (pC 0 + Complex.I • pC 1) r :=
      ((pC 0).hasFDerivAt.add ((pC 1).hasFDerivAt.const_mul Complex.I)).congr_fderiv (by
        ext w; simp [pC])
    exact (hlin.pow m).congr_fderiv (by ext w; simp [nsmul_eq_mul])
  have htot := hpow.fun_mul hpsi0
  rw [angMomZ_apply, show psiMParallelInit m σ L p hbar =
    fun y ↦ ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) ^ m * psi0ParallelInit σ L p hbar y from rfl,
    htot.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, pC,
    Complex.ofRealCLM_apply, PiLp.proj_apply, euclid3_single_apply', Fin.reduceEq, ↓reduceIte,
    Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, zero_add]
  have hpsi0_val : C0 * Complex.exp (q r) = psi0ParallelInit σ L p hbar r := by
    rw [psi0ParallelInit_apply]; dsimp [C0, q, A0, B0, μ0]; ring_nf
  rw [show ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m *
      (C0 * (Complex.exp (q r) * (A0 * (2 * (r 1 : ℂ))))) =
      psi0ParallelInit σ L p hbar r * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m *
        (A0 * (2 * (r 1 : ℂ))) by rw [← hpsi0_val]; ring,
    show ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m *
      (C0 * (Complex.exp (q r) * (A0 * (2 * (r 0 : ℂ))))) =
      psi0ParallelInit σ L p hbar r * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m *
        (A0 * (2 * (r 0 : ℂ))) by rw [← hpsi0_val]; ring]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, Nat.zero_sub, pow_zero, zero_mul, mul_zero, add_zero, mul_one,
      one_mul]
    ring
  | succ k =>
    have hpow_succ : ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ (k + 1) =
        ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ k * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) :=
      pow_succ _ _
    simp only [Nat.succ_sub_one]
    rw [hpow_succ]
    ring_nf
    simp [Complex.I_sq]

/-- Exact 3D squared modulus `‖psiMParallelInit m σ L p hbar r‖²` in terms of `ρ² = x² + y²`. -/
theorem normSq_psiMParallelInit_eq (m : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (p hbar : ℝ) (r : Euclid3) :
    ‖psiMParallelInit m σ L p hbar r‖ ^ 2 =
      (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
        ((r 0 ^ 2 + r 1 ^ 2) ^ m * Real.exp (-(r 0 ^ 2 + r 1 ^ 2) / σ ^ 2)) *
        Real.exp (-(r 2 ^ 2 / L ^ 2)) := by
  have hc : 0 ≤ Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  have hpow : ‖((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) ^ m‖ ^ 2 = (r 0 ^ 2 + r 1 ^ 2) ^ m := by
    rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [sq]
  rw [psiMParallelInit_apply, norm_mul, mul_pow, hpow, psi0ParallelInit_apply, norm_mul, mul_pow,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hc, Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : 2 * (-(((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
      (r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) + Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ)).re =
      -(r 0 ^ 2 + r 1 ^ 2) / σ ^ 2 + -(r 2 ^ 2 / L ^ 2) := by
    have h1 : (((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)).re =
        (r 0 ^ 2 + r 1 ^ 2) / (2 * σ ^ 2) := by
      rw [show ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2) =
        (((r 0 ^ 2 + r 1 ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have h2 : ((r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2)).re = r 2 ^ 2 / (2 * L ^ 2) := by
      rw [show (r 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) = ((r 2 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
    have h3 : (Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ)).re = 0 := by
      rw [show Complex.I / (hbar : ℂ) * (p : ℂ) * (r 2 : ℂ) =
        Complex.I * ((p * r 2 / hbar : ℝ) : ℂ) by push_cast; ring, Complex.I_mul_re,
        Complex.ofReal_im, neg_zero]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, h1, h2, h3]
    field_simp [hσ.ne', hL.ne']; ring
  rw [Nat.cast_ofNat, hre, Real.exp_add]
  ring

private theorem pow_mul_exp_neg_mono_on_core {m : ℕ} {u u0 : ℝ} (hu : 0 ≤ u) (hu0 : u ≤ u0)
    (hm_bound : u0 ≤ (m : ℝ)) : u ^ m * Real.exp (-u) ≤ u0 ^ m * Real.exp (-u0) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · cases m with
    | zero =>
      have hu0_zero : u0 = 0 := by simp at hm_bound; linarith
      simp [hu0_zero]
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), zero_mul]
      exact mul_nonneg (pow_nonneg (hu.trans hu0) _) (Real.exp_pos _).le
  · have hu0_pos : 0 < u0 := lt_of_lt_of_le hu_pos hu0
    have h1 : u / u0 ≤ Real.exp (u / u0 - 1) := by linarith [Real.add_one_le_exp (u / u0 - 1)]
    have h2 : (u / u0) ^ m ≤ Real.exp (m * (u / u0 - 1)) := by
      calc (u / u0) ^ m ≤ (Real.exp (u / u0 - 1)) ^ m :=
            pow_le_pow_left₀ (by positivity) h1 m
        _ = Real.exp (m * (u / u0 - 1)) := by rw [← Real.exp_nat_mul]
    have h3 : (m : ℝ) * (u / u0 - 1) ≤ u - u0 := by
      rw [← sub_nonpos, show (m : ℝ) * (u / u0 - 1) - (u - u0) =
        ((m : ℝ) - u0) * (u - u0) / u0 by field_simp [hu0_pos.ne']]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hu0_pos.le
    have h4 : (u / u0) ^ m ≤ Real.exp (u - u0) := h2.trans (Real.exp_le_exp.mpr h3)
    rw [div_pow, div_le_iff₀ (pow_pos hu0_pos m), Real.exp_sub] at h4
    have h4' : u ^ m ≤ Real.exp u / Real.exp u0 * u0 ^ m := by linarith
    calc u ^ m * Real.exp (-u) = u ^ m * (Real.exp u)⁻¹ := by rw [Real.exp_neg]
      _ ≤ (Real.exp u / Real.exp u0 * u0 ^ m) * (Real.exp u)⁻¹ :=
          mul_le_mul_of_nonneg_right h4' (inv_nonneg.mpr (Real.exp_pos u).le)
      _ = u0 ^ m * Real.exp (-u0) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']

private theorem pow_mul_exp_neg_le_peak (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-u) ≤ (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
  cases m with
  | zero => simp [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  | succ k =>
    set m' : ℕ := k + 1
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
    have h1 : u / (m' : ℝ) ≤ Real.exp (u / (m' : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (u / (m' : ℝ) - 1)]
    have h2 : (u / (m' : ℝ)) ^ m' ≤ Real.exp ((m' : ℝ) * (u / (m' : ℝ) - 1)) := by
      calc (u / (m' : ℝ)) ^ m' ≤ (Real.exp (u / (m' : ℝ) - 1)) ^ m' :=
            pow_le_pow_left₀ (by positivity) h1 m'
        _ = Real.exp ((m' : ℝ) * (u / (m' : ℝ) - 1)) := by rw [← Real.exp_nat_mul]
    have h3 : (m' : ℝ) * (u / (m' : ℝ) - 1) = u - (m' : ℝ) := by
      field_simp [hm'_pos.ne']
    rw [h3, div_pow, div_le_iff₀ (pow_pos hm'_pos m'), Real.exp_sub] at h2
    have h2' : u ^ m' ≤ Real.exp u / Real.exp (m' : ℝ) * (m' : ℝ) ^ m' := by linarith
    calc u ^ m' * Real.exp (-u) = u ^ m' * (Real.exp u)⁻¹ := by rw [Real.exp_neg]
      _ ≤ (Real.exp u / Real.exp (m' : ℝ) * (m' : ℝ) ^ m') * (Real.exp u)⁻¹ :=
          mul_le_mul_of_nonneg_right h2' (inv_nonneg.mpr (Real.exp_pos u).le)
      _ = (m' : ℝ) ^ m' * Real.exp (-(m' : ℝ)) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']

/-- Global peak of `‖psiMParallelInit m σ L p hbar r‖²` on the ring `ρ = √m σ, z = 0`. -/
theorem normSq_psiMParallelInit_le_peak (m : ℕ) {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (p hbar : ℝ) (r : Euclid3) :
    ‖psiMParallelInit m σ L p hbar r‖ ^ 2 ≤
      ‖psiMParallelInit m σ L p hbar !₂[Real.sqrt m * σ, 0, 0]‖ ^ 2 := by
  rw [normSq_psiMParallelInit_eq m hσ hL p hbar r,
    normSq_psiMParallelInit_eq m hσ hL p hbar !₂[Real.sqrt m * σ, 0, 0]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div, neg_zero, Real.exp_zero,
    mul_one]
  set u : ℝ := (r 0 ^ 2 + r 1 ^ 2) / σ ^ 2
  have hu : 0 ≤ u := by positivity
  have hc_nn : 0 ≤ (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ := by positivity
  have hexp_le : Real.exp (-(r 2 ^ 2 / L ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hrad_eq : (r 0 ^ 2 + r 1 ^ 2) ^ m * Real.exp (-(r 0 ^ 2 + r 1 ^ 2) / σ ^ 2) =
      (σ ^ 2) ^ m * (u ^ m * Real.exp (-u)) := by
    dsimp [u]; rw [div_pow, ← neg_div]; field_simp [hσ.ne']
  have hpeak_eq : ((Real.sqrt m * σ) ^ 2) ^ m *
      Real.exp (-((Real.sqrt m * σ) ^ 2) / σ ^ 2) =
      (σ ^ 2) ^ m * ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_pow,
      show -((m : ℝ) * σ ^ 2) / σ ^ 2 = -(m : ℝ) by field_simp [hσ.ne']]; ring
  rw [hrad_eq, hpeak_eq]
  calc (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
        ((σ ^ 2) ^ m * (u ^ m * Real.exp (-u))) * Real.exp (-(r 2 ^ 2 / L ^ 2))
      ≤ (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2))⁻¹ *
          ((σ ^ 2) ^ m * ((m : ℝ) ^ m * Real.exp (-(m : ℝ)))) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_peak m hu) (by positivity)) hc_nn)
          hexp_le (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Aharonov-Bohm core suppression (`ElectronOAM-arXiv.tex:776-782`): inside a solenoid core
`x² + y² ≤ R₀²` with `R₀ ≤ √m σ` (`m ≥ 1`), the squared modulus of `psiMParallelInit` is
monotonically bounded by its boundary value at `ρ = R₀` and suppressed relative to the ring peak
`ρ = √m σ` by `(R₀² / (m σ²))^m exp(m - R₀² / σ²)`. -/
theorem normSq_psiMParallelInit_core_suppression {m : ℕ} (hm : 1 ≤ m) {σ L R₀ : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hR₀ : 0 ≤ R₀) (hcore : R₀ ≤ Real.sqrt m * σ)
    (p hbar : ℝ) {r : Euclid3} (hr : r 0 ^ 2 + r 1 ^ 2 ≤ R₀ ^ 2) :
    ‖psiMParallelInit m σ L p hbar r‖ ^ 2 ≤
        ‖psiMParallelInit m σ L p hbar !₂[R₀, 0, r 2]‖ ^ 2 ∧
      ‖psiMParallelInit m σ L p hbar r‖ ^ 2 ≤
        (R₀ ^ 2 / (m * σ ^ 2)) ^ m * Real.exp (m - R₀ ^ 2 / σ ^ 2) *
          ‖psiMParallelInit m σ L p hbar !₂[Real.sqrt m * σ, 0, r 2]‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set u : ℝ := (r 0 ^ 2 + r 1 ^ 2) / σ ^ 2
  set u0 : ℝ := R₀ ^ 2 / σ ^ 2
  have hu : 0 ≤ u := by positivity
  have hu0 : u ≤ u0 := div_le_div_of_nonneg_right hr (by positivity)
  have hm_bound : u0 ≤ (m : ℝ) := by
    have hsq : R₀ ^ 2 ≤ (Real.sqrt m * σ) ^ 2 :=
      pow_le_pow_left₀ hR₀ hcore 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
    dsimp [u0]; rw [div_le_iff₀ (sq_pos_of_pos hσ)]; linarith
  have hmono := pow_mul_exp_neg_mono_on_core hu hu0 hm_bound
  have h1 : ‖psiMParallelInit m σ L p hbar r‖ ^ 2 ≤
      ‖psiMParallelInit m σ L p hbar !₂[R₀, 0, r 2]‖ ^ 2 := by
    rw [normSq_psiMParallelInit_eq m hσ hL p hbar r,
      normSq_psiMParallelInit_eq m hσ hL p hbar !₂[R₀, 0, r 2]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hrad : (r 0 ^ 2 + r 1 ^ 2) ^ m * Real.exp (-(r 0 ^ 2 + r 1 ^ 2) / σ ^ 2) =
        (σ ^ 2) ^ m * (u ^ m * Real.exp (-u)) := by
      dsimp [u]; rw [div_pow, ← neg_div]; field_simp [hσ.ne']
    have hrad0 : (R₀ ^ 2) ^ m * Real.exp (-R₀ ^ 2 / σ ^ 2) =
        (σ ^ 2) ^ m * (u0 ^ m * Real.exp (-u0)) := by
      dsimp [u0]; rw [div_pow, ← neg_div]; field_simp [hσ.ne']
    rw [hrad, hrad0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity))
      (Real.exp_pos _).le
  refine ⟨h1, h1.trans ?_⟩
  rw [normSq_psiMParallelInit_eq m hσ hL p hbar !₂[R₀, 0, r 2],
    normSq_psiMParallelInit_eq m hσ hL p hbar !₂[Real.sqrt m * σ, 0, r 2]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_pow, mul_pow, Real.exp_sub]
  have hmatch : (R₀ ^ 2) ^ m * Real.exp (-R₀ ^ 2 / σ ^ 2) =
      (R₀ ^ 2 / (m * σ ^ 2)) ^ m * (Real.exp m / Real.exp (R₀ ^ 2 / σ ^ 2)) *
        ((m * σ ^ 2) ^ m * Real.exp (-((m : ℝ) * σ ^ 2) / σ ^ 2)) := by
    have hnum : -((m : ℝ) * σ ^ 2) / σ ^ 2 = -(m : ℝ) := by field_simp [hσ.ne']
    have hden : -R₀ ^ 2 / σ ^ 2 = -(R₀ ^ 2 / σ ^ 2) := by ring
    rw [div_pow, hnum, hden, Real.exp_neg, Real.exp_neg]
    field_simp [hσ.ne', hm_pos.ne', (Real.exp_pos (m : ℝ)).ne',
      (Real.exp_pos (R₀ ^ 2 / σ ^ 2)).ne']
  rw [hmatch]
  refine le_of_eq ?_
  simp only [div_pow, mul_pow]
  ring

/-- Joint non-vacuity witness for Section 2 spin helicity vs. OAM precession and Section 5
Aharonov-Bohm solenoid core suppression. -/
theorem section2_and_solenoid_nonvacuous_witness :
    let u0 : Fin 2 → ℂ := ![(1 : ℂ), 1]
    let Φ : ℝ := 1; let m : ℕ := 9; let σ : ℝ := 1; let L : ℝ := 1
    let r : Euclid3 := !₂[1, 0, 0]
    (∀ t : ℝ, ⟪!₂[spinExp 1 (spinPrecess (-1) 1 t u0) 0,
        spinExp 1 (spinPrecess (-1) 1 t u0) 1,
        spinExp 1 (spinPrecess (-1) 1 t u0) 2],
        cyclotronVelocity (-1) 1 1 t⟫ = 0) ∧
      (⟪oamPrecess (-1) 1 (cyclotronPeriod 1) !₂[0, 1, 0],
        cyclotronVelocity (-1) 1 1 (cyclotronPeriod 1)⟫ ≠
        ⟪oamPrecess (-1) 1 0 !₂[0, 1, 0], cyclotronVelocity (-1) 1 1 0⟫) ∧
      curl3 (solenoidExtGauge Φ) r = ![0, 0, 0] ∧
      solenoidExtGauge Φ r ≠ 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪solenoidExtGauge Φ !₂[1 * Real.cos θ, 1 * Real.sin θ, 0],
          !₂[-1 * Real.sin θ, 1 * Real.cos θ, 0]⟫ = Φ) ∧
      angMomZ 1 (psiMParallelInit m σ L 1 1) r = 9 * psiMParallelInit m σ L 1 1 r ∧
      ‖psiMParallelInit m σ L 1 1 r‖ ^ 2 ≤
        (1 / 9 : ℝ) ^ 9 * Real.exp 8 *
          ‖psiMParallelInit m σ L 1 1 !₂[Real.sqrt 9 * σ, 0, 0]‖ ^ 2 := by
  intro u0 Φ m σ L r
  let R₀ : ℝ := 1
  have hr_nz : r 0 ^ 2 + r 1 ^ 2 ≠ 0 := by simp [r]
  have hr_core : r 0 ^ 2 + r 1 ^ 2 ≤ R₀ ^ 2 := by dsimp [R₀]; simp [r]
  have hcore_le : R₀ ≤ Real.sqrt m * σ := by
    dsimp [R₀, m, σ]; norm_num
  have hspin0 : spinExp 1 u0 1 = 0 := by
    rw [spinExp_one_eq]; simp [u0]
  have hsp : ∀ t : ℝ, ⟪!₂[spinExp 1 (spinPrecess (-1) 1 t u0) 0,
      spinExp 1 (spinPrecess (-1) 1 t u0) 1,
      spinExp 1 (spinPrecess (-1) 1 t u0) 2],
      cyclotronVelocity (-1) 1 1 t⟫ = 0 := fun t ↦ by
    rw [spinHelicity_const (s := -1) (by norm_num) 1 1 t 1 u0, hspin0, mul_zero]
  have hoam := (oamHelicity_period_sign_flip (s := -1) (by norm_num) one_ne_zero one_ne_zero
    one_ne_zero).2
  have hsupp := (normSq_psiMParallelInit_core_suppression (m := m) (by decide)
    one_pos one_pos zero_le_one hcore_le 1 1 hr_core).2
  have hbound : (R₀ ^ 2 / (m * σ ^ 2)) ^ m * Real.exp (m - R₀ ^ 2 / σ ^ 2) =
      (1 / 9 : ℝ) ^ 9 * Real.exp 8 := by
    dsimp [R₀, m, σ]; norm_num
  rw [hbound] at hsupp
  refine ⟨hsp, hoam, curl3_solenoidExtGauge Φ hr_nz, solenoidExtGauge_ne_zero one_ne_zero hr_nz,
    circle_lineIntegral_solenoidExtGauge Φ one_ne_zero 0, ?_, hsupp⟩
  simpa [m] using angMomZ_psiMParallelInit m σ L 1 1 r

end Papers.arxiv_1202_5462


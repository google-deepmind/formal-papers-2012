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

public import Papers.arxiv_1202_5462.NodalLineAndOAM

/-!
# Wavepacket Breathing Widths and Exact Squared Moduli

This module formalizes the exact Gaussian breathing widths and 3D probability densities for
perpendicular wavepacket evolution (Section 4, `OAMFig2.png` and `OAMFig3.png`) of Gallatin and
McMorran, *Propagation of Vortex Electron Wave Functions in a Magnetic Field*, using standard Lean
axioms:

1. Time-dependent squared widths `sigmaXSq`, `sigmaYSq`, `sigmaZSq`, their positivity, periodic
   restoration at `t = n τ`, and the half-period longitudinal pinch `sigmaYSq_half_cyclotronPeriod`.
2. Exact 3D probability density `‖ψ₀(r, t)‖²` (`normSq_psi0Evolved_eq`), global maximum and
   uniqueness at `cyclotronCenter ω R t`.
3. Exact 3D and `xy`-plane squared moduli of `vortexFactor` and `ψ₁(r, t)` (`OAMFig3.png`).
-/

public section

namespace Papers.arxiv_1202_5462

private theorem ofReal_add_I_mul_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
private theorem ofReal_add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp

private theorem normSq_ofReal_add_I_mul (a b : ℝ) :
    Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply, sq]

private theorem normSq_inv_sub_I_mul (a b : ℝ) :
    Complex.normSq (((a : ℂ) - Complex.I * (b : ℂ))⁻¹) = (a ^ 2 + b ^ 2)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_apply]; simp [sq]

private theorem inv_sub_I_mul_re (a b : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ))⁻¹).re = a / (a ^ 2 + b ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]; simp [sq]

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

/-! ### 1. Time-Dependent Gaussian Widths (`OAMFig2.png`) -/

/-- Transverse squared Gaussian width `σ_x(t)² = σ² (cos²(ωt/2) + (2ħ / (m ω σ²))² sin²(ωt/2))`
along `u_⊥` (`OAMFig2.png`). -/
noncomputable def sigmaXSq (m ω σ hbar t : ℝ) : ℝ :=
  σ ^ 2 * (Real.cos (ω / 2 * t) ^ 2 + (2 * hbar / (m * ω * σ ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2)

/-- Unapplied definition of `sigmaXSq`. -/
theorem sigmaXSq_def : sigmaXSq = fun (m ω σ hbar t : ℝ) ↦ σ ^ 2 * (Real.cos (ω / 2 * t) ^ 2 +
    (2 * hbar / (m * ω * σ ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2) := (rfl)

/-- Evaluation formula for `sigmaXSq`. -/
@[simp]
theorem sigmaXSq_apply (m ω σ hbar t : ℝ) : sigmaXSq m ω σ hbar t = σ ^ 2 *
    (Real.cos (ω / 2 * t) ^ 2 + (2 * hbar / (m * ω * σ ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2) :=
  (rfl)

/-- Longitudinal squared Gaussian width `σ_y(t)² = L² (cos²(ωt/2) + (2ħ / (m ω L²))² sin²(ωt/2))`
along `u_∥` (`OAMFig2.png`). -/
noncomputable def sigmaYSq (m ω L hbar t : ℝ) : ℝ :=
  L ^ 2 * (Real.cos (ω / 2 * t) ^ 2 + (2 * hbar / (m * ω * L ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2)

/-- Unapplied definition of `sigmaYSq`. -/
theorem sigmaYSq_def : sigmaYSq = fun (m ω L hbar t : ℝ) ↦ L ^ 2 * (Real.cos (ω / 2 * t) ^ 2 +
    (2 * hbar / (m * ω * L ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2) := (rfl)

/-- Evaluation formula for `sigmaYSq`. -/
@[simp]
theorem sigmaYSq_apply (m ω L hbar t : ℝ) : sigmaYSq m ω L hbar t = L ^ 2 *
    (Real.cos (ω / 2 * t) ^ 2 + (2 * hbar / (m * ω * L ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2) :=
  (rfl)

/-- Axial dispersive squared Gaussian width `σ_z(t)² = σ² (1 + (ħ t / (m σ²))²)` along `z`. -/
noncomputable def sigmaZSq (m σ hbar t : ℝ) : ℝ :=
  σ ^ 2 * (1 + (hbar * t / (m * σ ^ 2)) ^ 2)

/-- Unapplied definition of `sigmaZSq`. -/
theorem sigmaZSq_def : sigmaZSq =
    fun (m σ hbar t : ℝ) ↦ σ ^ 2 * (1 + (hbar * t / (m * σ ^ 2)) ^ 2) := (rfl)

/-- Evaluation formula for `sigmaZSq`. -/
@[simp]
theorem sigmaZSq_apply (m σ hbar t : ℝ) :
    sigmaZSq m σ hbar t = σ ^ 2 * (1 + (hbar * t / (m * σ ^ 2)) ^ 2) := (rfl)

/-- Strict positivity `0 < sigmaXSq m ω σ hbar t` for `m ≠ 0`, `hbar ≠ 0`, and `0 < σ`. -/
theorem sigmaXSq_pos {m hbar σ : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (hσ : 0 < σ) (ω t : ℝ) :
    0 < sigmaXSq m ω σ hbar t := by
  rw [sigmaXSq_apply]; by_cases hω : ω = 0
  · subst hω
    simp only [zero_div, zero_mul, Real.cos_zero, one_pow, mul_zero, div_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sin_zero, add_zero, mul_one]
    exact sq_pos_of_pos hσ
  · have hcs := Real.cos_sq_add_sin_sq (ω / 2 * t)
    have hcoeff : 0 < (2 * hbar / (m * ω * σ ^ 2)) ^ 2 := by positivity
    have hsum : 0 < Real.cos (ω / 2 * t) ^ 2 +
        (2 * hbar / (m * ω * σ ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2 := by
      by_cases hc : Real.cos (ω / 2 * t) = 0
      · rw [hc] at hcs; have hs : Real.sin (ω / 2 * t) ^ 2 = 1 := by linarith
        rw [hc, hs]; positivity
      · have h1 : 0 < Real.cos (ω / 2 * t) ^ 2 := sq_pos_of_ne_zero hc
        have h2 : 0 ≤ (2 * hbar / (m * ω * σ ^ 2)) ^ 2 * Real.sin (ω / 2 * t) ^ 2 := by positivity
        linarith
    exact mul_pos (sq_pos_of_pos hσ) hsum

/-- Strict positivity `0 < sigmaYSq m ω L hbar t` for `m ≠ 0`, `hbar ≠ 0`, and `0 < L`. -/
theorem sigmaYSq_pos {m hbar L : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0) (hL : 0 < L) (ω t : ℝ) :
    0 < sigmaYSq m ω L hbar t := sigmaXSq_pos hm hhbar hL ω t

/-- Strict positivity `0 < sigmaZSq m σ hbar t` for `0 < σ`. -/
theorem sigmaZSq_pos (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (hbar t : ℝ) : 0 < sigmaZSq m σ hbar t := by
  rw [sigmaZSq_apply]; positivity

/-- Periodic restoration of the transverse width at integer multiples `t = n τ` (`OAMFig2.png`). -/
theorem sigmaXSq_mul_cyclotronPeriod (m : ℝ) {ω : ℝ} (hω : ω ≠ 0) (σ hbar : ℝ) (n : ℕ) :
    sigmaXSq m ω σ hbar (n * cyclotronPeriod ω) = σ ^ 2 := by
  rw [sigmaXSq_apply, cyclotronPeriod_apply,
    show ω / 2 * (n * (2 * Real.pi / ω)) = n * Real.pi by field_simp [hω],
    Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, ← pow_mul, mul_comm n 2, pow_mul]; simp

/-- Periodic restoration of the longitudinal length at integer multiples `t = n τ`
(`OAMFig2.png`). -/
theorem sigmaYSq_mul_cyclotronPeriod (m : ℝ) {ω : ℝ} (hω : ω ≠ 0) (L hbar : ℝ) (n : ℕ) :
    sigmaYSq m ω L hbar (n * cyclotronPeriod ω) = L ^ 2 :=
  sigmaXSq_mul_cyclotronPeriod m hω L hbar n

/-- Pinch of `sigmaYSq` at the half-period `t = 0.5 τ` (`OAMFig2.png` caption):
`σ_y(0.5 τ)² = (2ħ / (m ω L))²`, explaining why `t = 0.5 τ` shrinks far below `L`. -/
theorem sigmaYSq_half_cyclotronPeriod (m : ℝ) {ω L : ℝ} (hω : ω ≠ 0) (hL : L ≠ 0) (hbar : ℝ) :
    sigmaYSq m ω L hbar (0.5 * cyclotronPeriod ω) = (2 * hbar / (m * ω * L)) ^ 2 := by
  rw [sigmaYSq_apply, cyclotronPeriod_apply,
    show ω / 2 * (0.5 * (2 * Real.pi / ω)) = Real.pi / 2 by field_simp [hω]; ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; field_simp [hL]; ring

/-! ### 2. Exact Squared Moduli of `ψ₀`, `vortexFactor`, and `ψ₁` (`OAMFig2.png`, `OAMFig3.png`) -/

private theorem betaX_re (m ω σ hbar t : ℝ) : (betaX m ω σ hbar t).re = (σ ^ 2)⁻¹ /
    ((σ ^ 2)⁻¹ ^ 2 + (m * ω / (2 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t))) ^ 2) := by
  rw [betaX_apply, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m * ω / (2 * hbar) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) = (((σ ^ 2)⁻¹ : ℝ) : ℂ) -
        Complex.I * ((m * ω / (2 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) : ℝ) : ℂ)
    by simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]; ring, inv_sub_I_mul_re]

private theorem two_mul_re_psi0QuadExp {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    2 * (psi0QuadExp m ω R σ L hbar t r).re =
      -(uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t +
        uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t +
        r 2 ^ 2 / sigmaZSq m σ hbar t) := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  set S : ℂ := ((Real.sin (ω / 2 * t) : ℝ) : ℂ); set C : ℂ := ((Real.cos (ω / 2 * t) : ℝ) : ℂ)
  have hSC : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hu_perp : (uPerp ω t r : ℂ) = C * (r 0 : ℂ) + S * (r 1 : ℂ) := by
    simp only [uPerp_apply, Complex.ofReal_add, Complex.ofReal_mul]; rfl
  have hu_par : (uPar ω t (r - cyclotronCenter ω R t) : ℂ) =
      -S * (r 0 : ℂ) + C * (r 1 : ℂ) - 2 * (R : ℂ) * S := by
    rw [uPar_sub_cyclotronCenter, uPar_apply]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    dsimp [C, S]
  have hax : alphaX m ω hbar t r =
      Complex.I * ((-(m * ω / (2 * hbar) / Real.sin (ω / 2 * t) * uPerp ω t r) : ℝ) : ℂ) := by
    rw [alphaX_apply]; simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    change -(Complex.I * m * ω / (2 * hbar) * (C / S) * (r 0 : ℂ)) -
        Complex.I * m * ω / (2 * hbar) * (r 1 : ℂ) =
      Complex.I * (-(m * ω / (2 * hbar) / S * (uPerp ω t r : ℂ)))
    rw [hu_perp]; field_simp [hSC]; ring
  have hay : alphaY m ω R hbar t r = Complex.I *
      ((-(m * ω / (2 * hbar) / Real.sin (ω / 2 * t) *
        uPar ω t (r - cyclotronCenter ω R t)) : ℝ) : ℂ) := by
    rw [alphaY_apply]; simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    change -(Complex.I * m * ω / (2 * hbar) * (C / S) * (r 1 : ℂ)) +
        Complex.I * m * ω / (2 * hbar) * (r 0 : ℂ) + Complex.I * m * ω * R / hbar =
      Complex.I * (-(m * ω / (2 * hbar) / S * (uPar ω t (r - cyclotronCenter ω R t) : ℂ)))
    rw [hu_par]; field_simp [hSC]; ring
  have haz : alphaZ m hbar t r = Complex.I * ((-(m / (hbar * t) * r 2) : ℝ) : ℂ) := by
    rw [alphaZ_apply]; push_cast; ring
  have hby_re : (betaY m ω L hbar t).re = (L ^ 2)⁻¹ / ((L ^ 2)⁻¹ ^ 2 +
      (m * ω / (2 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t))) ^ 2) := by
    rw [betaY_apply, ← betaX_apply, betaX_re]
  have hbz_re : (betaZ m σ hbar t).re = (σ ^ 2)⁻¹ / ((σ ^ 2)⁻¹ ^ 2 + (m / (hbar * t)) ^ 2) := by
    rw [betaZ_apply, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m / (hbar * t) =
        (((σ ^ 2)⁻¹ : ℝ) : ℂ) - Complex.I * ((m / (hbar * t) : ℝ) : ℂ) by push_cast; ring,
      inv_sub_I_mul_re]
  have hre0 : (Complex.I * m / (2 * hbar * t) * (r 2 : ℂ) ^ 2 + Complex.I * m * ω / (4 * hbar) *
      (C / S) * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)).re = 0 := by
    rw [show Complex.I * m / (2 * hbar * t) * (r 2 : ℂ) ^ 2 + Complex.I * m * ω / (4 * hbar) *
        (C / S) * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) = Complex.I * ((m / (2 * hbar * t) * r 2 ^ 2 +
          m * ω / (4 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
            (r 0 ^ 2 + r 1 ^ 2) : ℝ) : ℂ) by
      simp only [C, S, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]; ring,
      Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  have hre_term : ∀ (b : ℂ) (x : ℝ), ((2 : ℂ)⁻¹ * b * (Complex.I * (x : ℂ)) ^ 2).re =
      -(1 / 2 * x ^ 2 * b.re) := fun b x ↦ by
    rw [mul_pow, Complex.I_sq, show (2 : ℂ)⁻¹ * b * (-1 * (x : ℂ) ^ 2) =
      (((-(1 / 2 * x ^ 2) : ℝ) : ℂ) * b) by push_cast; ring, Complex.re_ofReal_mul]; ring
  rw [psi0QuadExp, Complex.add_re, hre0, zero_add, Complex.add_re, Complex.add_re, hax, hay, haz,
    hre_term, hre_term, hre_term, betaX_re, hby_re, hbz_re]
  have hsx := (sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t).ne'
  have hsy := (sigmaYSq_pos hm.ne' hhbar.ne' hL ω t).ne'
  have hsz := (sigmaZSq_pos m hσ hbar t).ne'
  simp only [sigmaXSq_apply, sigmaYSq_apply, sigmaZSq_apply] at hsx hsy hsz ⊢
  set Sr : ℝ := Real.sin (ω / 2 * t); set Cr : ℝ := Real.cos (ω / 2 * t)
  have hSr : Sr ≠ 0 := hsin
  field_simp [hm.ne', hω, hhbar.ne', hσ.ne', hL.ne', ht, hSr, hsx, hsy, hsz]; ring

private theorem normSq_two_pi_betaX {m ω σ hbar t : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (hσ : 0 < σ) (hω : ω ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    Complex.normSq (2 * Real.pi * betaX m ω σ hbar t) =
      16 * Real.pi ^ 2 * hbar ^ 2 * Real.sin (ω / 2 * t) ^ 2 * σ ^ 2 /
        (m ^ 2 * ω ^ 2 * sigmaXSq m ω σ hbar t) := by
  have hsx := (sigmaXSq_pos hm hhbar hσ ω t).ne'
  rw [Complex.normSq_mul, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.normSq_ofReal, betaX_apply, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m * ω / (2 * hbar) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) = (((σ ^ 2)⁻¹ : ℝ) : ℂ) -
        Complex.I * ((m * ω / (2 * hbar) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) : ℝ) : ℂ)
      by simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_ofNat]; ring, normSq_inv_sub_I_mul, sigmaXSq_apply]
  rw [sigmaXSq_apply] at hsx
  set S : ℝ := Real.sin (ω / 2 * t); set C : ℝ := Real.cos (ω / 2 * t); have hS : S ≠ 0 := hsin
  field_simp [hm, hω, hhbar, hσ.ne', hS, hsx]; ring

private theorem normSq_two_pi_betaZ {m σ hbar t : ℝ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (hσ : 0 < σ) (ht : t ≠ 0) :
    Complex.normSq (2 * Real.pi * betaZ m σ hbar t) =
      4 * Real.pi ^ 2 * hbar ^ 2 * t ^ 2 * σ ^ 2 / (m ^ 2 * sigmaZSq m σ hbar t) := by
  have hsz := (sigmaZSq_pos m hσ hbar t).ne'
  rw [Complex.normSq_mul, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.normSq_ofReal, betaZ_apply, show ((σ : ℂ) ^ 2)⁻¹ - Complex.I * m / (hbar * t) =
      (((σ ^ 2)⁻¹ : ℝ) : ℂ) - Complex.I * ((m / (hbar * t) : ℝ) : ℂ) by push_cast; ring,
    normSq_inv_sub_I_mul, sigmaZSq_apply]
  rw [sigmaZSq_apply] at hsz; field_simp [hm, hhbar, hσ.ne', ht, hsz]; ring

private theorem norm_cpow_div_two_pow4 (z : ℂ) (k : ℕ) :
    ((‖z ^ ((k : ℂ) / 2)‖ ^ 2) ^ 2) = Complex.normSq z ^ k := by
  rw [show ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
    ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (norm_nonneg _), show (k : ℝ) / 2 * (2 : ℕ) * (2 : ℕ) = ((2 * k : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast, pow_mul, ← Complex.normSq_eq_norm_sq]

/-- Exact 3D probability density `‖ψ₀(r, t)‖²` (`OAMFig2.png`). -/
theorem normSq_psi0Evolved_eq {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    ‖psi0Evolved m ω R σ L hbar t r‖ ^ 2 =
      (Real.sqrt (Real.pi ^ 3 * sigmaXSq m ω σ hbar t * sigmaYSq m ω L hbar t *
          sigmaZSq m σ hbar t))⁻¹ *
        Real.exp (-(uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t +
          uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t +
          r 2 ^ 2 / sigmaZSq m σ hbar t)) := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  set pref : ℂ := propNormN m ω σ L hbar t *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ))
  have hc_pos : 0 < Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  have hsx := sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t
  have hsy := sigmaYSq_pos hm.ne' hhbar.ne' hL ω t
  have hsz := sigmaZSq_pos m hσ hbar t
  set P : ℝ := ‖pref‖ ^ 2
  set Q : ℝ := (Real.sqrt (Real.pi ^ 3 * sigmaXSq m ω σ hbar t * sigmaYSq m ω L hbar t *
    sigmaZSq m σ hbar t))⁻¹
  have hpref_ne : pref ≠ 0 := by
    have hsin_c : Complex.sin (ω / 2 * t) ≠ 0 := by
      rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsin
    have hden : (2 : ℂ) * Real.pi * Complex.I * hbar * t ≠ 0 := by
      simp [Complex.I_ne_zero, hhbar.ne', ht]
    have hpN : propNormN m ω σ L hbar t ≠ 0 := by
      rw [propNormN_apply]
      exact mul_ne_zero (mul_ne_zero
        ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (3 / 2 : ℂ) ≠ 0)).mpr
          (div_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') hden))
        (div_ne_zero (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hω) two_ne_zero)
          (Complex.ofReal_ne_zero.mpr ht)) hsin_c))
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'))
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact mul_ne_zero hpN (mul_ne_zero (mul_ne_zero
      ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
        (mul_ne_zero h2pi (betaX_ne_zero m ω hσ hbar t)))
      ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
        (mul_ne_zero h2pi (betaY_ne_zero m ω hL hbar t))))
      ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)).mpr
        (mul_ne_zero h2pi (betaZ_ne_zero m hσ hbar t))))
  have hPQ : P ^ 2 = Q ^ 2 := by
    have hP2 : P ^ 2 = (Complex.normSq ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ 3 *
        Complex.normSq ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) ^ 2 *
        Complex.normSq ((Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹) ^ 2) *
        (Complex.normSq (2 * Real.pi * betaX m ω σ hbar t) *
          Complex.normSq (2 * Real.pi * betaY m ω L hbar t) *
          Complex.normSq (2 * Real.pi * betaZ m σ hbar t)) := by
      dsimp only [P, pref]; rw [propNormN_apply]; simp only [norm_mul, mul_pow]
      rw [show (3 / 2 : ℂ) = ((3 : ℕ) : ℂ) / 2 by norm_num,
        show (1 / 2 : ℂ) = ((1 : ℕ) : ℂ) / 2 by norm_num, norm_cpow_div_two_pow4 _ 3,
        norm_cpow_div_two_pow4 _ 1, norm_cpow_div_two_pow4 _ 1, norm_cpow_div_two_pow4 _ 1,
        pow_one, pow_one, pow_one, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hnw : Complex.normSq ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) =
        m ^ 2 / (4 * Real.pi ^ 2 * hbar ^ 2 * t ^ 2) := by
      rw [Complex.normSq_div, Complex.normSq_ofReal, sq]
      simp only [Complex.normSq_mul, Complex.normSq_ofNat, Complex.normSq_ofReal, Complex.normSq_I]
      ring
    have hnsin : Complex.normSq ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) =
        (ω / 2 * t) ^ 2 / Real.sin (ω / 2 * t) ^ 2 := by
      rw [show (ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t) =
        ((ω / 2 * t / Real.sin (ω / 2 * t) : ℝ) : ℂ) by
          rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_sin, ← Complex.ofReal_div], Complex.normSq_ofReal]; ring
    have hnnorm : Complex.normSq ((Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) :
        ℂ)⁻¹) ^ 2 = (Real.pi ^ 3 * σ ^ 4 * L ^ 2)⁻¹ := by
      rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hc_pos.le,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le, inv_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt Real.pi_pos.le]; ring
    have hQ2 : Q ^ 2 = (Real.pi ^ 3 * sigmaXSq m ω σ hbar t * sigmaYSq m ω L hbar t *
        sigmaZSq m σ hbar t)⁻¹ := by dsimp only [Q]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hnby : Complex.normSq (2 * Real.pi * betaY m ω L hbar t) = 16 * Real.pi ^ 2 * hbar ^ 2 *
        Real.sin (ω / 2 * t) ^ 2 * L ^ 2 / (m ^ 2 * ω ^ 2 * sigmaYSq m ω L hbar t) := by
      rw [betaY_apply, ← betaX_apply, sigmaYSq_apply, ← sigmaXSq_apply]
      exact normSq_two_pi_betaX hm.ne' hhbar.ne' hL hω hsin
    rw [hP2, hnw, hnsin, hnnorm, normSq_two_pi_betaX hm.ne' hhbar.ne' hσ hω hsin, hnby,
      normSq_two_pi_betaZ hm.ne' hhbar.ne' hσ ht, hQ2]
    set S : ℝ := Real.sin (ω / 2 * t); have hS : S ≠ 0 := hsin
    field_simp [hm.ne', hω, hhbar.ne', hσ.ne', hL.ne', ht, hS, Real.pi_ne_zero, hsx.ne',
      hsy.ne', hsz.ne']; ring
  have hPQ_eq : P = Q := by
    have hP_pos : 0 < P := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hpref_ne)
    have hQ_pos : 0 < Q := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hPQ : (P - Q) * (P + Q) = 0)
      ).resolve_right (add_pos hP_pos hQ_pos).ne')
  rw [psi0Evolved_eq_pref_mul_exp, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  change P * Real.exp ((2 : ℕ) * (psi0QuadExp m ω R σ L hbar t r).re) = Q * _
  rw [hPQ_eq, show ((2 : ℕ) : ℝ) * (psi0QuadExp m ω R σ L hbar t r).re =
    2 * (psi0QuadExp m ω R σ L hbar t r).re by norm_num,
    two_mul_re_psi0QuadExp hm hhbar hσ hL ht hsin r]

private theorem normSq_psi0Evolved_at_center {m ω R σ L hbar t : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    ‖psi0Evolved m ω R σ L hbar t (cyclotronCenter ω R t)‖ ^ 2 =
      (Real.sqrt (Real.pi ^ 3 * sigmaXSq m ω σ hbar t * sigmaYSq m ω L hbar t *
        sigmaZSq m σ hbar t))⁻¹ := by
  rw [normSq_psi0Evolved_eq hm hhbar hσ hL ht hsin (cyclotronCenter ω R t),
    uPerp_cyclotronCenter, sub_self, show uPar ω t 0 = 0 by simp [uPar_apply],
    show (cyclotronCenter ω R t) 2 = 0 by simp]
  simp [Real.exp_zero]

/-- Global maximum of `‖psi0Evolved‖²` at `cyclotronCenter ω R t` (`OAMFig2.png`). -/
theorem normSq_psi0Evolved_le_center {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    ‖psi0Evolved m ω R σ L hbar t r‖ ^ 2 ≤
      ‖psi0Evolved m ω R σ L hbar t (cyclotronCenter ω R t)‖ ^ 2 := by
  rw [normSq_psi0Evolved_eq hm hhbar hσ hL ht hsin r,
    normSq_psi0Evolved_at_center hm hhbar hσ hL ht hsin]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.mpr ?_)
  have hsx := sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t
  have hsy := sigmaYSq_pos hm.ne' hhbar.ne' hL ω t
  have hsz := sigmaZSq_pos m hσ hbar t; rw [neg_nonpos]; positivity

/-- Uniqueness of the global maximum of `‖psi0Evolved‖²`: equality holds if and only if
`r = cyclotronCenter ω R t`. -/
theorem normSq_psi0Evolved_eq_center_iff {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    ‖psi0Evolved m ω R σ L hbar t r‖ ^ 2 =
        ‖psi0Evolved m ω R σ L hbar t (cyclotronCenter ω R t)‖ ^ 2 ↔
      r = cyclotronCenter ω R t := by
  constructor
  · intro heq
    rw [normSq_psi0Evolved_eq hm hhbar hσ hL ht hsin r,
      normSq_psi0Evolved_at_center hm hhbar hσ hL ht hsin] at heq
    have hsx := sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t
    have hsy := sigmaYSq_pos hm.ne' hhbar.ne' hL ω t
    have hsz := sigmaZSq_pos m hσ hbar t
    have hexp1 : Real.exp (-(uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t +
        uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t +
        r 2 ^ 2 / sigmaZSq m σ hbar t)) = 1 :=
      mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (heq.trans (mul_one _).symm)
    have hsum0 : uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t +
        uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t +
        r 2 ^ 2 / sigmaZSq m σ hbar t = 0 := by
      linarith [Real.exp_injective (hexp1.trans Real.exp_zero.symm)]
    have ht1 : 0 ≤ uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t := by positivity
    have ht2 : 0 ≤ uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t := by positivity
    have ht3 : 0 ≤ r 2 ^ 2 / sigmaZSq m σ hbar t := by positivity
    have hup : uPerp ω t (r - cyclotronCenter ω R t) = 0 := by
      rw [uPerp_sub_cyclotronCenter]
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hsx.ne')
    have hupa : uPar ω t (r - cyclotronCenter ω R t) = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hsy.ne')
    have hz : r 2 = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hsz.ne')
    have hxy := uPerp_sq_add_uPar_sq ω t (r - cyclotronCenter ω R t)
    rw [hup, hupa] at hxy; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hxy
    have h0 : (r - cyclotronCenter ω R t) 0 = 0 := by nlinarith
    have h1 : (r - cyclotronCenter ω R t) 1 = 0 := by nlinarith
    exact sub_eq_zero.mp (by ext i; fin_cases i <;> [exact h0; exact h1; simp [hz]])
  · rintro rfl; rfl

/-- Exact 3D squared modulus of `vortexFactor`. -/
theorem normSq_vortexFactor_eq {m ω σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hhbar : 0 < hbar)
    (hω : ω ≠ 0) (t : ℝ) (r : Euclid3) :
    ‖vortexFactor m ω σ hbar t r‖ ^ 2 =
      (-Real.cos (ω / 2 * t) * σ ^ 2 * uPerp ω t r / sigmaXSq m ω σ hbar t +
          hbar * t / m * r 2 / sigmaZSq m σ hbar t) ^ 2 +
        (2 * hbar / (m * ω) * Real.sin (ω / 2 * t) * uPerp ω t r / sigmaXSq m ω σ hbar t +
          σ ^ 2 * r 2 / sigmaZSq m σ hbar t) ^ 2 := by
  set d1 : ℂ := (Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
    (Real.cos (ω / 2 * t) : ℂ)
  set d2 : ℂ := (1 : ℂ) - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)
  have hd1_eq : d1 = ((-Real.cos (ω / 2 * t) : ℝ) : ℂ) +
      Complex.I * ((-(2 * hbar / (m * ω * σ ^ 2) * Real.sin (ω / 2 * t)) : ℝ) : ℂ) := by
    dsimp [d1]; simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero, hm.ne', hω, hσ.ne']; ring_nf; simp [Complex.I_sq]
  have hd2_eq : d2 = ((1 : ℝ) : ℂ) + Complex.I * ((hbar * t / (m * σ ^ 2) : ℝ) : ℂ) := by
    dsimp [d2]; push_cast; field_simp [Complex.I_ne_zero, hm.ne', hσ.ne']
    ring_nf; simp [Complex.I_sq]; ring
  have hns1 : Complex.normSq d1 = sigmaXSq m ω σ hbar t / σ ^ 2 := by
    rw [hd1_eq, normSq_ofReal_add_I_mul, sigmaXSq_apply]; field_simp [hσ.ne']
  have hns2 : Complex.normSq d2 = sigmaZSq m σ hbar t / σ ^ 2 := by
    rw [hd2_eq, normSq_ofReal_add_I_mul, sigmaZSq_apply]; field_simp [hσ.ne']
  have hsx := (sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t).ne'
  have hsz := (sigmaZSq_pos m hσ hbar t).ne'
  have hu : (Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ) =
      (uPerp ω t r : ℂ) := by simp [uPerp_apply]
  have hre : (vortexFactor m ω σ hbar t r).re =
      -Real.cos (ω / 2 * t) * σ ^ 2 * uPerp ω t r / sigmaXSq m ω σ hbar t +
        hbar * t / m * r 2 / sigmaZSq m σ hbar t := by
    rw [vortexFactor_apply, hu]
    change (((uPerp ω t r : ℝ) : ℂ) / d1 + Complex.I * (((r 2 : ℝ) : ℂ) / d2)).re = _
    rw [Complex.add_re, Complex.I_mul_re]; simp_rw [div_eq_mul_inv]
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.inv_re, Complex.inv_im, hd1_eq,
      ofReal_add_I_mul_re, ← hd1_eq, hns1, hd2_eq, ofReal_add_I_mul_im, ← hd2_eq, hns2]
    field_simp [hm.ne', hσ.ne', hsx, hsz]
  have him : (vortexFactor m ω σ hbar t r).im =
      2 * hbar / (m * ω) * Real.sin (ω / 2 * t) * uPerp ω t r / sigmaXSq m ω σ hbar t +
        σ ^ 2 * r 2 / sigmaZSq m σ hbar t := by
    rw [vortexFactor_apply, hu]
    change (((uPerp ω t r : ℝ) : ℂ) / d1 + Complex.I * (((r 2 : ℝ) : ℂ) / d2)).im = _
    rw [Complex.add_im, Complex.I_mul_im]; simp_rw [div_eq_mul_inv]
    rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.inv_im, Complex.inv_re, hd1_eq,
      ofReal_add_I_mul_im, ← hd1_eq, hns1, hd2_eq, ofReal_add_I_mul_re, ← hd2_eq, hns2]
    field_simp [hm.ne', hω, hσ.ne', hsx, hsz]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring

/-- Squared modulus of `vortexFactor` in the `xy`-plane (`z = 0`). -/
theorem normSq_vortexFactor_xy {m ω σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hhbar : 0 < hbar)
    (hω : ω ≠ 0) (t : ℝ) {r : Euclid3} (hz : r 2 = 0) :
    ‖vortexFactor m ω σ hbar t r‖ ^ 2 = σ ^ 2 * uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t := by
  have hsx := (sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t).ne'
  rw [normSq_vortexFactor_eq hm hσ hhbar hω t r, hz]; simp only [mul_zero, zero_div, add_zero]
  rw [show (-Real.cos (ω / 2 * t) * σ ^ 2 * uPerp ω t r / sigmaXSq m ω σ hbar t) ^ 2 +
      (2 * hbar / (m * ω) * Real.sin (ω / 2 * t) * uPerp ω t r / sigmaXSq m ω σ hbar t) ^ 2 =
      σ ^ 2 * uPerp ω t r ^ 2 * sigmaXSq m ω σ hbar t / sigmaXSq m ω σ hbar t ^ 2 by
    rw [sigmaXSq_apply]; field_simp [hm.ne', hω, hσ.ne', hsx]]
  field_simp [hsx]

/-- Twin-lobe `xy`-plane modulus squared `‖ψ₁(r, t)‖²` (`OAMFig3.png`). -/
theorem normSq_psi1Evolved_xy_eq {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) {r : Euclid3} (hz : r 2 = 0) :
    ‖psi1Evolved m ω R σ L hbar t r‖ ^ 2 =
      (uPerp ω t r ^ 2 / (σ ^ 2 * sigmaXSq m ω σ hbar t)) *
        ‖psi0Evolved m ω R σ L hbar t r‖ ^ 2 := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  rw [psi1Evolved_eq_vortexFactor hm hσ hhbar ht hsin r, norm_mul, norm_mul, mul_pow, mul_pow,
    normSq_vortexFactor_xy hm hσ hhbar hω t hz,
    show ‖((σ : ℂ) ^ 2)⁻¹‖ ^ 2 = (σ ^ 4)⁻¹ by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le, inv_pow]; ring]
  have hsx := (sigmaXSq_pos hm.ne' hhbar.ne' hσ ω t).ne'
  field_simp [hσ.ne', hsx]

/-- Exact 3D squared modulus `‖ψ₁(r, t)‖²` (`OAMFig3.png`). -/
theorem normSq_psi1Evolved_eq {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    ‖psi1Evolved m ω R σ L hbar t r‖ ^ 2 =
      (((-Real.cos (ω / 2 * t) * σ ^ 2 * uPerp ω t r / sigmaXSq m ω σ hbar t +
            hbar * t / m * r 2 / sigmaZSq m σ hbar t) ^ 2 +
          (2 * hbar / (m * ω) * Real.sin (ω / 2 * t) * uPerp ω t r / sigmaXSq m ω σ hbar t +
            σ ^ 2 * r 2 / sigmaZSq m σ hbar t) ^ 2) / σ ^ 4) *
        ((Real.sqrt (Real.pi ^ 3 * sigmaXSq m ω σ hbar t * sigmaYSq m ω L hbar t *
            sigmaZSq m σ hbar t))⁻¹ *
          Real.exp (-(uPerp ω t r ^ 2 / sigmaXSq m ω σ hbar t +
            uPar ω t (r - cyclotronCenter ω R t) ^ 2 / sigmaYSq m ω L hbar t +
            r 2 ^ 2 / sigmaZSq m σ hbar t))) := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  rw [psi1Evolved_eq_vortexFactor hm hσ hhbar ht hsin r, norm_mul, norm_mul, mul_pow, mul_pow,
    normSq_vortexFactor_eq hm hσ hhbar hω t r, normSq_psi0Evolved_eq hm hhbar hσ hL ht hsin r,
    show ‖((σ : ℂ) ^ 2)⁻¹‖ ^ 2 = (σ ^ 4)⁻¹ by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le, inv_pow]; ring]
  ring

end Papers.arxiv_1202_5462

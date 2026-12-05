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

public import Papers.arxiv_1202_5462.HeisenbergVortex

/-!
# Rotating Coordinates, Nodal Line Locus, and Figure 1 Snapshots

This module formalizes the nodal-line geometry (`(3.12)`) and cyclotron orbit kinematics
(`OAMFig1.png`) of Section 4 of Gallatin and McMorran, *Propagation of Vortex Electron Wave
Functions in a Magnetic Field*, using standard Lean axioms:

1. Rotating transverse/longitudinal coordinates `uPerp`, `uPar`, cyclotron peak trajectory
   `cyclotronCenter`, and cyclotron period `τ = 2π / ω`.
2. The 3D nodal-line locus `(3.12)`, including the off-plane collinear counterexample and
   sharp non-degeneracy repair `vortexFactor_eq_zero_iff`.
3. Collinearity with cyclotron velocity only at `t = n τ` (`nodalLine_parallel_velocity_iff`),
   exact period-`τ` invariance of `vortexFactor` (refuting an `xy`-plane sign alternation), and the
   Figure 1 (`OAMFig1.png`) orbit and nodal-line snapshots at `t = 0, 0.25 τ, 0.5 τ, 0.75 τ`.
-/

public section

namespace Papers.arxiv_1202_5462

private theorem ofReal_add_I_mul_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by simp
private theorem ofReal_add_I_mul_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp

/-! ### 1. Rotating Coordinates and Cyclotron Orbit -/

/-- Rotating transverse coordinate `u_⊥(r, t) = cos(ω t / 2) x + sin(ω t / 2) y` (`(3.9)`). -/
noncomputable def uPerp (ω t : ℝ) (r : Euclid3) : ℝ :=
  Real.cos (ω / 2 * t) * r 0 + Real.sin (ω / 2 * t) * r 1

/-- Unapplied definition of `uPerp`. -/
theorem uPerp_def (ω t : ℝ) : uPerp ω t =
    fun r : Euclid3 ↦ Real.cos (ω / 2 * t) * r 0 + Real.sin (ω / 2 * t) * r 1 := (rfl)

/-- Evaluation formula for `uPerp`. -/
@[simp]
theorem uPerp_apply (ω t : ℝ) (r : Euclid3) :
    uPerp ω t r = Real.cos (ω / 2 * t) * r 0 + Real.sin (ω / 2 * t) * r 1 := (rfl)

/-- Rotating longitudinal coordinate `u_∥(r, t) = -sin(ω t / 2) x + cos(ω t / 2) y`. -/
noncomputable def uPar (ω t : ℝ) (r : Euclid3) : ℝ :=
  -Real.sin (ω / 2 * t) * r 0 + Real.cos (ω / 2 * t) * r 1

/-- Unapplied definition of `uPar`. -/
theorem uPar_def (ω t : ℝ) : uPar ω t =
    fun r : Euclid3 ↦ -Real.sin (ω / 2 * t) * r 0 + Real.cos (ω / 2 * t) * r 1 := (rfl)

/-- Evaluation formula for `uPar`. -/
@[simp]
theorem uPar_apply (ω t : ℝ) (r : Euclid3) :
    uPar ω t r = -Real.sin (ω / 2 * t) * r 0 + Real.cos (ω / 2 * t) * r 1 := (rfl)

/-- Classical cyclotron orbit center `(R (cos(ω t) - 1), R sin(ω t), 0)` (`OAMFig1.png`). -/
noncomputable def cyclotronCenter (ω R t : ℝ) : Euclid3 :=
  !₂[R * (Real.cos (ω * t) - 1), R * Real.sin (ω * t), 0]

/-- Unapplied definition of `cyclotronCenter`. -/
theorem cyclotronCenter_def (ω R : ℝ) : cyclotronCenter ω R =
    fun t : ℝ ↦ !₂[R * (Real.cos (ω * t) - 1), R * Real.sin (ω * t), 0] := (rfl)

/-- Evaluation formula for `cyclotronCenter`. -/
@[simp]
theorem cyclotronCenter_apply (ω R t : ℝ) :
    cyclotronCenter ω R t = !₂[R * (Real.cos (ω * t) - 1), R * Real.sin (ω * t), 0] := (rfl)

/-- Cyclotron orbital period `τ = 2π / ω`. -/
noncomputable def cyclotronPeriod (ω : ℝ) : ℝ := 2 * Real.pi / ω

/-- Unapplied definition of `cyclotronPeriod`. -/
theorem cyclotronPeriod_def : cyclotronPeriod = fun ω : ℝ ↦ 2 * Real.pi / ω := (rfl)

/-- Evaluation formula for `cyclotronPeriod`. -/
@[simp]
theorem cyclotronPeriod_apply (ω : ℝ) : cyclotronPeriod ω = 2 * Real.pi / ω := (rfl)

/-- Rotational invariance of squared transverse norm: `u_⊥² + u_∥² = x² + y²`. -/
theorem uPerp_sq_add_uPar_sq (ω t : ℝ) (r : Euclid3) :
    uPerp ω t r ^ 2 + uPar ω t r ^ 2 = r 0 ^ 2 + r 1 ^ 2 := by
  simp only [uPerp_apply, uPar_apply]
  linear_combination (r 0 ^ 2 + r 1 ^ 2) * Real.cos_sq_add_sin_sq (ω / 2 * t)

/-- The cyclotron center always lies on the line `u_⊥ = 0`. -/
theorem uPerp_cyclotronCenter (ω R t : ℝ) : uPerp ω t (cyclotronCenter ω R t) = 0 := by
  rw [uPerp_apply, cyclotronCenter_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ω * t = 2 * (ω / 2 * t) by ring, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination 2 * R * Real.cos (ω / 2 * t) * Real.cos_sq_add_sin_sq (ω / 2 * t)

/-- Shifting `r` by `cyclotronCenter ω R t` leaves `u_⊥` invariant. -/
theorem uPerp_sub_cyclotronCenter (ω R t : ℝ) (r : Euclid3) :
    uPerp ω t (r - cyclotronCenter ω R t) = uPerp ω t r := by
  have h0 := uPerp_cyclotronCenter ω R t
  simp only [uPerp_apply, PiLp.sub_apply] at h0 ⊢; linarith

/-- Longitudinal coordinate of `cyclotronCenter ω R t` along `u_∥`. -/
theorem uPar_cyclotronCenter (ω R t : ℝ) :
    uPar ω t (cyclotronCenter ω R t) = 2 * R * Real.sin (ω / 2 * t) := by
  rw [uPar_apply, cyclotronCenter_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ω * t = 2 * (ω / 2 * t) by ring, Real.cos_two_mul, Real.sin_two_mul]; ring

/-- Shifting `r` by `cyclotronCenter ω R t` shifts `u_∥` by `-2 R sin(ω t / 2)`. -/
theorem uPar_sub_cyclotronCenter (ω R t : ℝ) (r : Euclid3) :
    uPar ω t (r - cyclotronCenter ω R t) = uPar ω t r - 2 * R * Real.sin (ω / 2 * t) := by
  have h0 := uPar_cyclotronCenter ω R t
  simp only [uPar_apply, PiLp.sub_apply] at h0 ⊢; linarith

/-- After one cyclotron period `τ = 2π / ω`, `u_⊥` reverses sign (half-frequency rotation). -/
theorem uPerp_add_cyclotronPeriod {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) (r : Euclid3) :
    uPerp ω (t + cyclotronPeriod ω) r = -uPerp ω t r := by
  rw [uPerp_apply, uPerp_apply, cyclotronPeriod_apply,
    show ω / 2 * (t + 2 * Real.pi / ω) = ω / 2 * t + Real.pi by field_simp [hω],
    Real.cos_add_pi, Real.sin_add_pi]; ring

/-- At integer multiples `n τ`, `u_⊥(r, n τ) = (-1)^n x`. -/
theorem uPerp_mul_cyclotronPeriod {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) (r : Euclid3) :
    uPerp ω (n * cyclotronPeriod ω) r = (-1 : ℝ) ^ n * r 0 := by
  rw [uPerp_apply, cyclotronPeriod_apply,
    show ω / 2 * (n * (2 * Real.pi / ω)) = n * Real.pi by field_simp [hω],
    Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

/-! ### 2. Nodal Line Locus (`(3.12)`), Erratum, and Figure 1 Snapshots -/

private theorem vortexFactor_mul_d1_d2 {m σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ω t : ℝ) (r : Euclid3) :
    ((Real.sin (ω / 2 * t) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
        (Real.cos (ω / 2 * t) : ℂ)) *
      ((1 : ℂ) - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) * vortexFactor m ω σ hbar t r =
      ((Real.cos (ω / 2 * t) * r 0 + Real.sin (ω / 2 * t) * r 1 +
          (2 * hbar / (m * ω * σ ^ 2)) * Real.sin (ω / 2 * t) * r 2 : ℝ) : ℂ) +
        Complex.I * ((hbar * t / (m * σ ^ 2) *
          (Real.cos (ω / 2 * t) * r 0 + Real.sin (ω / 2 * t) * r 1) -
            Real.cos (ω / 2 * t) * r 2 : ℝ) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  set S : ℂ := ((Real.sin (ω / 2 * t) : ℝ) : ℂ)
  set C : ℂ := ((Real.cos (ω / 2 * t) : ℝ) : ℂ)
  set d1 : ℂ := S * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - C
  set d2 : ℂ := (1 : ℂ) - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)
  rw [vortexFactor_apply]
  change d1 * d2 * ((C * (r 0 : ℂ) + S * (r 1 : ℂ)) / d1 + Complex.I * ((r 2 : ℂ) / d2)) = _
  rw [show d1 * d2 * ((C * (r 0 : ℂ) + S * (r 1 : ℂ)) / d1 + Complex.I * ((r 2 : ℂ) / d2)) =
      d2 * (C * (r 0 : ℂ) + S * (r 1 : ℂ)) + d1 * (Complex.I * (r 2 : ℂ)) by
    rw [mul_add, mul_comm d1 d2, mul_assoc d2 d1 _, mul_div_cancel₀ _
        (vortexFactor_transverseDenom_ne_zero hm hσ hhbar ω t), mul_comm d2 d1, mul_assoc d1 d2 _,
      mul_left_comm d2 Complex.I _,
      mul_div_cancel₀ _ (vortexFactor_axialDenom_ne_zero hm hσ hbar t)]]
  dsimp [d1, d2, S, C]; by_cases hω : ω = 0
  · subst hω; simp; field_simp [Complex.I_ne_zero, hmC, hσC]; ring_nf; simp [Complex.I_sq]; ring
  · have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    push_cast; field_simp [Complex.I_ne_zero, hmC, hωC, hσC]; ring_nf; simp [Complex.I_sq]; ring

private theorem vortexFactor_eq_zero_iff_sys {m σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ω t : ℝ) (r : Euclid3) :
    vortexFactor m ω σ hbar t r = 0 ↔
      Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1 +
        (2 * hbar / (m * ω * σ ^ 2)) * Real.sin (ω * t / 2) * r 2 = 0 ∧
      hbar * t / (m * σ ^ 2) *
        (Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1) -
        Real.cos (ω * t / 2) * r 2 = 0 := by
  have hθ : ω / 2 * t = ω * t / 2 := by ring
  rw [← mul_eq_zero_iff_left (mul_ne_zero
      (vortexFactor_transverseDenom_ne_zero hm hσ hhbar ω t)
      (vortexFactor_axialDenom_ne_zero hm hσ hbar t)),
    vortexFactor_mul_d1_d2 hm hσ hhbar ω t r, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    ofReal_add_I_mul_re, ofReal_add_I_mul_im, hθ]

/-- Sufficient condition for `vortexFactor = 0`: every point on the nodal line `(3.12)`
(`z = 0` and `cos(ω t / 2) x + sin(ω t / 2) y = 0`) is a zero of `vortexFactor`. -/
theorem vortexFactor_eq_zero_of_nodalLine (m ω σ hbar t : ℝ) {r : Euclid3} (hz : r 2 = 0)
    (hxy : uPerp ω t r = 0) : vortexFactor m ω σ hbar t r = 0 := by
  rw [vortexFactor_apply, hz]; rw [uPerp_apply] at hxy
  rw [show (Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) + (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ) = 0
    from by exact_mod_cast hxy, zero_div, zero_add]; simp

/-- Unconditional nodal characterization in the `xy`-plane (`z = 0`). -/
theorem vortexFactor_eq_zero_iff_xy {m σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (ω t : ℝ) {r : Euclid3} (hz : r 2 = 0) :
    vortexFactor m ω σ hbar t r = 0 ↔
      Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1 = 0 := by
  rw [vortexFactor_eq_zero_iff_sys hm hσ hhbar ω t r, hz]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ by simp [h]⟩

/-- Erratum for `(3.12)` (parametric form): whenever the collinearity determinant
`cos(ω t / 2) + (2 ħ² t / (m² ω σ⁴)) sin(ω t / 2)` vanishes, `vortexFactor` also vanishes off the
`z = 0` plane at `r = !₂[0, -(2 ħ / (m ω σ²)), 1]`. -/
theorem vortexFactor_eq_zero_of_det_eq_zero {m ω σ hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (hω : ω ≠ 0)
    (hdet : Real.cos (ω * t / 2) +
      (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2) = 0) :
    let r : Euclid3 := !₂[0, -(2 * hbar / (m * ω * σ ^ 2)), 1]
    vortexFactor m ω σ hbar t r = 0 ∧ r 2 ≠ 0 := by
  intro r
  refine ⟨(vortexFactor_eq_zero_iff_sys hm hσ hhbar ω t r).mpr ⟨by simp [r]; ring, ?_⟩, by simp [r]⟩
  simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show hbar * t / (m * σ ^ 2) *
      (Real.cos (ω * t / 2) * 0 + Real.sin (ω * t / 2) * -(2 * hbar / (m * ω * σ ^ 2))) -
      Real.cos (ω * t / 2) * 1 = -(Real.cos (ω * t / 2) +
        (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2)) by
    field_simp [hm.ne', hω, hσ.ne']; ring, hdet, neg_zero]

/-- Counterexample refuting the unconditioned `z = 0` assertion in `(3.12)`: at
`m = 1, ω = 1, σ = 1, t = 3π/2, ħ = 1 / √(3π)`, `vortexFactor` and `psi1Evolved` vanish at
`!₂[0, -2 ħ, 1]` with `z = 1 ≠ 0`. -/
theorem vortexFactor_eq_zero_plane_counterexample :
    let m : ℝ := 1; let ω : ℝ := 1; let σ : ℝ := 1
    let t : ℝ := 3 * Real.pi / 2; let hbar : ℝ := 1 / Real.sqrt (3 * Real.pi)
    let r : Euclid3 := !₂[0, -(2 * hbar), 1]
    0 < m ∧ 0 < σ ∧ 0 < hbar ∧ ω ≠ 0 ∧ t ≠ 0 ∧ Real.sin (ω / 2 * t) ≠ 0 ∧
      vortexFactor m ω σ hbar t r = 0 ∧ r 2 ≠ 0 ∧
      (∀ R L : ℝ, psi1Evolved m ω R σ L hbar t r = 0) := by
  intro m ω σ t hbar r
  have hpi : 0 < 3 * Real.pi := by positivity
  have hhbar : 0 < hbar := div_pos one_pos (Real.sqrt_pos.mpr hpi)
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hang : ω / 2 * t = Real.pi / 4 + Real.pi / 2 := by dsimp [ω, t]; ring
  have hsin_val : Real.sin (ω / 2 * t) = Real.sqrt 2 / 2 := by
    rw [hang, Real.sin_add_pi_div_two, Real.cos_pi_div_four]
  have hcos_val : Real.cos (ω / 2 * t) = -(Real.sqrt 2 / 2) := by
    rw [hang, Real.cos_add_pi_div_two, Real.sin_pi_div_four]
  have hsin_ne : Real.sin (ω / 2 * t) ≠ 0 := by rw [hsin_val]; positivity
  have hcoeff : 2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4) = 1 := by
    dsimp [m, ω, σ, t, hbar]; rw [one_div_pow, Real.sq_sqrt hpi.le]; field_simp
  have hdet : Real.cos (ω * t / 2) +
      (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2) = 0 := by
    rw [show ω * t / 2 = ω / 2 * t by ring, hcoeff, hcos_val, hsin_val]; ring
  have hres := vortexFactor_eq_zero_of_det_eq_zero (m := m) (ω := ω) (σ := σ) (hbar := hbar)
    (t := t) one_pos one_pos hhbar one_ne_zero hdet
  rw [← show r = !₂[0, -(2 * hbar / (m * ω * σ ^ 2)), 1] by dsimp [r, m, ω, σ]; simp] at hres
  refine ⟨one_pos, one_pos, hhbar, one_ne_zero, ht, hsin_ne, hres.1, hres.2, fun R L ↦ ?_⟩
  rw [psi1Evolved_eq_vortexFactor one_pos one_pos hhbar ht hsin_ne r, hres.1, zero_mul, zero_mul]

/-- Repaired 3D nodal-line characterization `(3.12)` under the sharp non-degeneracy condition on the
collinearity determinant `cos(ω t / 2) + (2 ħ² t / (m² ω σ⁴)) sin(ω t / 2)`. -/
theorem vortexFactor_eq_zero_iff {m ω σ hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hhbar : 0 < hbar)
    (hdet : ω = 0 ∨ Real.cos (ω * t / 2) +
      (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2) ≠ 0) (r : Euclid3) :
    vortexFactor m ω σ hbar t r = 0 ↔
      r 2 = 0 ∧ Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1 = 0 := by
  constructor
  · intro hv; rcases (vortexFactor_eq_zero_iff_sys hm hσ hhbar ω t r).mp hv with ⟨hre, him⟩
    have hz : r 2 = 0 := by
      have hz0 : ω = 0 → r 2 = 0 := fun hω0 ↦ by
        subst hω0; simp only [zero_mul, mul_zero, zero_div, Real.cos_zero, one_mul, Real.sin_zero,
          add_zero] at hre him; rw [hre, mul_zero, zero_sub, neg_eq_zero] at him; exact him
      rcases hdet with rfl | hdet_ne
      · exact hz0 rfl
      · by_cases hω : ω = 0
        · exact hz0 hω
        · have helim : (Real.cos (ω * t / 2) +
              (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2)) * r 2 = 0 := by
            have h1 : Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1 =
                -((2 * hbar / (m * ω * σ ^ 2)) * Real.sin (ω * t / 2) * r 2) := by linarith
            rw [h1] at him
            rw [show (Real.cos (ω * t / 2) +
                (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2)) * r 2 =
                -(hbar * t / (m * σ ^ 2) *
                  -((2 * hbar / (m * ω * σ ^ 2)) * Real.sin (ω * t / 2) * r 2) -
                  Real.cos (ω * t / 2) * r 2) by field_simp [hm.ne', hω, hσ.ne']; ring,
              him, neg_zero]
          exact (mul_eq_zero.mp helim).resolve_left hdet_ne
    exact ⟨hz, (vortexFactor_eq_zero_iff_xy hm hσ hhbar ω t hz).mp hv⟩
  · rintro ⟨hz, hxy⟩; exact (vortexFactor_eq_zero_iff_xy hm hσ hhbar ω t hz).mpr hxy

/-- Cotangent form of `(3.12)` when `sin(ω t / 2) ≠ 0` and the collinearity determinant is
nonzero. -/
theorem vortexFactor_eq_zero_cot_iff {m ω σ hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (hsin : Real.sin (ω * t / 2) ≠ 0)
    (hdet : Real.cos (ω * t / 2) +
      (2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * t / 2) ≠ 0) (r : Euclid3) :
    vortexFactor m ω σ hbar t r = 0 ↔
      r 2 = 0 ∧ r 1 = -(Real.cos (ω * t / 2) / Real.sin (ω * t / 2)) * r 0 := by
  rw [vortexFactor_eq_zero_iff hm hσ hhbar (Or.inr hdet) r]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by field_simp [hsin]; linarith,
    fun h ↦ by rw [h]; field_simp [hsin]; ring⟩

/-- Unconditional 3D nodal characterization `(3.12)` in the first quarter-period
`0 ≤ ω t / 2 ≤ π / 2` (`0 < ω`, `0 ≤ t`), where the determinant is strictly positive. -/
theorem vortexFactor_eq_zero_iff_first_quarter {m ω σ hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hhbar : 0 < hbar) (hω : 0 < ω) (ht0 : 0 ≤ t) (ht1 : ω * t / 2 ≤ Real.pi / 2) (r : Euclid3) :
    vortexFactor m ω σ hbar t r = 0 ↔
      r 2 = 0 ∧ Real.cos (ω * t / 2) * r 0 + Real.sin (ω * t / 2) * r 1 = 0 := by
  refine vortexFactor_eq_zero_iff hm hσ hhbar (Or.inr ?_) r
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · have hcos_nn : 0 ≤ Real.cos (ω * t / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], ht1⟩
    have hsin_pos : 0 < Real.sin (ω * t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hc_pos : 0 < 2 * hbar ^ 2 * t / (m ^ 2 * ω * σ ^ 4) := by positivity
    linarith [mul_pos hc_pos hsin_pos]

/-- The origin always lies on the nodal line (`vortexFactor = 0`). -/
theorem vortexFactor_zero_eq_zero (m ω σ hbar t : ℝ) : vortexFactor m ω σ hbar t 0 = 0 :=
  vortexFactor_eq_zero_of_nodalLine m ω σ hbar t rfl (by simp [uPerp_apply])

/-- The moving Gaussian peak `cyclotronCenter ω R t` always lies on the nodal line. -/
theorem vortexFactor_cyclotronCenter_eq_zero (m ω R σ hbar t : ℝ) :
    vortexFactor m ω σ hbar t (cyclotronCenter ω R t) = 0 :=
  vortexFactor_eq_zero_of_nodalLine m ω σ hbar t (by simp) (uPerp_cyclotronCenter ω R t)

/-- Hence the evolved vortex state `psi1Evolved` vanishes at the wavepacket center. -/
theorem psi1Evolved_cyclotronCenter_eq_zero {m ω R σ L hbar t : ℝ} (hm : 0 < m)
    (hσ : 0 < σ) (hhbar : 0 < hbar) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    psi1Evolved m ω R σ L hbar t (cyclotronCenter ω R t) = 0 := by
  rw [psi1Evolved_eq_vortexFactor hm hσ hhbar ht hsin,
    vortexFactor_cyclotronCenter_eq_zero, zero_mul, zero_mul]

/-- The nodal-line tangent `(-sin(ω t / 2), cos(ω t / 2))` is parallel to the cyclotron orbit
velocity `(-R ω sin(ω t), R ω cos(ω t))` if and only if `t = n τ` for an integer `n`. -/
theorem nodalLine_parallel_velocity_iff {ω R : ℝ} (hω : ω ≠ 0) (hR : R ≠ 0) (t : ℝ) :
    (-R * ω * Real.sin (ω * t)) * Real.cos (ω * t / 2) -
        (R * ω * Real.cos (ω * t)) * (-Real.sin (ω * t / 2)) = 0 ↔
      ∃ n : ℤ, t = n * cyclotronPeriod ω := by
  have hsin2 : Real.sin (ω * t) = 2 * Real.sin (ω * t / 2) * Real.cos (ω * t / 2) := by
    conv_lhs => rw [show ω * t = 2 * (ω * t / 2) by ring, Real.sin_two_mul]
  have hcos2 : Real.cos (ω * t) = Real.cos (ω * t / 2) ^ 2 - Real.sin (ω * t / 2) ^ 2 := by
    conv_lhs => rw [show ω * t = 2 * (ω * t / 2) by ring, Real.cos_two_mul']
  have hid : (-R * ω * Real.sin (ω * t)) * Real.cos (ω * t / 2) -
      (R * ω * Real.cos (ω * t)) * (-Real.sin (ω * t / 2)) = -(R * ω * Real.sin (ω * t / 2)) := by
    rw [hsin2, hcos2]
    linear_combination -(R * ω * Real.sin (ω * t / 2)) * Real.cos_sq_add_sin_sq (ω * t / 2)
  rw [hid, neg_eq_zero, mul_eq_zero, or_iff_right (mul_ne_zero hR hω), Real.sin_eq_zero_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [cyclotronPeriod_apply]; field_simp [hω]; linarith⟩,
    fun ⟨n, h⟩ ↦ ⟨n, by subst h; rw [cyclotronPeriod_apply]; field_simp [hω]⟩⟩

/-- Period-`τ` invariance of `vortexFactor` in the `xy`-plane (`z = 0`): because both
`cos(ω t / 2)` and `sin(ω t / 2)` negate under `t ↦ t + τ`, their ratio cancels the sign flip. -/
theorem vortexFactor_add_cyclotronPeriod_xy {m ω σ hbar t : ℝ} (hω : ω ≠ 0) {r : Euclid3}
    (hz : r 2 = 0) :
    vortexFactor m ω σ hbar (t + cyclotronPeriod ω) r = vortexFactor m ω σ hbar t r := by
  have hθ : ω / 2 * (t + cyclotronPeriod ω) = ω / 2 * t + Real.pi := by
    rw [cyclotronPeriod_apply]; field_simp [hω]
  rw [vortexFactor_apply, vortexFactor_apply, hz, hθ, Real.cos_add_pi, Real.sin_add_pi]
  simp only [Complex.ofReal_zero, zero_div, mul_zero, add_zero, Complex.ofReal_neg]
  rw [show (-((Real.cos (ω / 2 * t) : ℝ) : ℂ) * (r 0 : ℂ) +
      -((Real.sin (ω / 2 * t) : ℝ) : ℂ) * (r 1 : ℂ)) = -(((Real.cos (ω / 2 * t) : ℝ) : ℂ) *
        (r 0 : ℂ) + ((Real.sin (ω / 2 * t) : ℝ) : ℂ) * (r 1 : ℂ)) by ring,
    show (-((Real.sin (ω / 2 * t) : ℝ) : ℂ) * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) -
        -((Real.cos (ω / 2 * t) : ℝ) : ℂ)) = -(((Real.sin (ω / 2 * t) : ℝ) : ℂ) *
        (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - ((Real.cos (ω / 2 * t) : ℝ) : ℂ)) by ring,
    neg_div_neg_eq]

/-- Exact value of `vortexFactor` at integer multiples `t = n τ`: the `-x` sign remains invariant
across all periods rather than alternating `(-1)^n`. -/
theorem vortexFactor_mul_cyclotronPeriod {m ω σ hbar : ℝ} (hω : ω ≠ 0) (n : ℕ) (r : Euclid3) :
    vortexFactor m ω σ hbar (n * cyclotronPeriod ω) r = -(r 0 : ℂ) + Complex.I *
      ((r 2 : ℂ) / (1 - (hbar : ℂ) * (n * cyclotronPeriod ω : ℝ) / (Complex.I * m * σ ^ 2))) := by
  have hθ : ω / 2 * (n * cyclotronPeriod ω) = n * Real.pi := by
    rw [cyclotronPeriod_apply]; field_simp [hω]
  rw [vortexFactor_apply, hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  congr 1; field_simp [pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))]

/-- Counterexample refuting `vortexFactor (t + τ) = -vortexFactor t` in the `xy`-plane:
at `t = 0` and `r = !₂[1, 0, 0]`, both sides equal `-1`. -/
theorem vortexFactor_add_cyclotronPeriod_xy_neg_counterexample (m : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (σ hbar : ℝ) :
    ∃ r : Euclid3, r 2 = 0 ∧
      vortexFactor m ω σ hbar (0 + cyclotronPeriod ω) r ≠ -vortexFactor m ω σ hbar 0 r := by
  refine ⟨!₂[1, 0, 0], rfl, ?_⟩
  rw [vortexFactor_add_cyclotronPeriod_xy hω rfl, vortexFactor_zero]; norm_num

/-- Figure 1 (`OAMFig1.png`) orbit and nodal-line snapshots at `t = 0`, `0.25 τ`, `0.5 τ`, and
`0.75 τ` (`τ = 2π / ω`, `0 < ω`). The `0.75 τ` 3D characterization holds off the collinear plane
dispersion locus `3 π ħ² = m² ω² σ⁴`. -/
theorem oamfig1_snapshots {m ω σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hhbar : 0 < hbar)
    (hω : 0 < ω) (h75 : 3 * Real.pi * hbar ^ 2 ≠ m ^ 2 * ω ^ 2 * σ ^ 4) (R : ℝ)
    (r : Euclid3) :
    let τ := cyclotronPeriod ω
    (cyclotronCenter ω R 0 = !₂[0, 0, 0] ∧
      (vortexFactor m ω σ hbar 0 r = 0 ↔ r 2 = 0 ∧ r 0 = 0)) ∧
    (cyclotronCenter ω R (0.25 * τ) = !₂[-R, R, 0] ∧
      (vortexFactor m ω σ hbar (0.25 * τ) r = 0 ↔ r 2 = 0 ∧ r 1 = -r 0)) ∧
    (cyclotronCenter ω R (0.5 * τ) = !₂[-2 * R, 0, 0] ∧
      (vortexFactor m ω σ hbar (0.5 * τ) r = 0 ↔ r 2 = 0 ∧ r 1 = 0)) ∧
    (cyclotronCenter ω R (0.75 * τ) = !₂[-R, -R, 0] ∧
      (vortexFactor m ω σ hbar (0.75 * τ) r = 0 ↔ r 2 = 0 ∧ r 1 = r 0)) := by
  intro τ; have hτ : τ = 2 * Real.pi / ω := rfl; have hτ_nn : 0 ≤ τ := by rw [hτ]; positivity
  refine ⟨⟨by simp [cyclotronCenter_apply], ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [vortexFactor_eq_zero_iff_first_quarter hm hσ hhbar hω le_rfl
      (by rw [mul_zero, zero_div]; positivity) r]; simp
  · rw [cyclotronCenter_apply, hτ, show ω * (0.25 * (2 * Real.pi / ω)) = Real.pi / 2 by
      field_simp [hω.ne']; ring]; ext i; fin_cases i <;> simp
  · have h25 : ω * (0.25 * τ) / 2 = Real.pi / 4 := by rw [hτ]; field_simp [hω.ne']; ring
    rw [vortexFactor_eq_zero_iff_first_quarter hm hσ hhbar hω (mul_nonneg (by norm_num) hτ_nn)
        (by rw [h25]; linarith [Real.pi_pos]) r, h25, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : 0 < Real.sqrt 2 / 2 := by positivity
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · rw [cyclotronCenter_apply, hτ, show ω * (0.5 * (2 * Real.pi / ω)) = Real.pi by
      field_simp [hω.ne']; ring]; ext i; fin_cases i <;> simp; ring
  · have h50 : ω * (0.5 * τ) / 2 = Real.pi / 2 := by rw [hτ]; field_simp [hω.ne']; ring
    rw [vortexFactor_eq_zero_iff_first_quarter hm hσ hhbar hω (mul_nonneg (by norm_num) hτ_nn)
      (by rw [h50]) r, h50, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [cyclotronCenter_apply, hτ, show ω * (0.75 * (2 * Real.pi / ω)) = Real.pi + Real.pi / 2 by
      field_simp [hω.ne']; ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext i; fin_cases i <;> simp
  · have h75a : ω * (0.75 * τ) / 2 = Real.pi / 4 + Real.pi / 2 := by
      rw [hτ]; field_simp [hω.ne']; ring
    have hcos : Real.cos (ω * (0.75 * τ) / 2) = -(Real.sqrt 2 / 2) := by
      rw [h75a, Real.cos_add_pi_div_two, Real.sin_pi_div_four]
    have hsin : Real.sin (ω * (0.75 * τ) / 2) = Real.sqrt 2 / 2 := by
      rw [h75a, Real.sin_add_pi_div_two, Real.cos_pi_div_four]
    have hdet : Real.cos (ω * (0.75 * τ) / 2) +
        (2 * hbar ^ 2 * (0.75 * τ) / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * (0.75 * τ) / 2) ≠ 0 := by
      rw [show Real.cos (ω * (0.75 * τ) / 2) +
          (2 * hbar ^ 2 * (0.75 * τ) / (m ^ 2 * ω * σ ^ 4)) * Real.sin (ω * (0.75 * τ) / 2) =
          (Real.sqrt 2 / 2) * (3 * Real.pi * hbar ^ 2 - m ^ 2 * ω ^ 2 * σ ^ 4) /
            (m ^ 2 * ω ^ 2 * σ ^ 4) by
        rw [hcos, hsin, hτ]; field_simp [hm.ne', hω.ne', hσ.ne']; ring]
      exact div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr h75)) (by positivity)
    rw [vortexFactor_eq_zero_iff hm hσ hhbar (Or.inr hdet) r, hcos, hsin]
    have hsq : 0 < Real.sqrt 2 / 2 := by positivity
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

end Papers.arxiv_1202_5462

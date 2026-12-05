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

public import Papers.arxiv_1202_5462.WavepacketLimits
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cyclotron-Period OAM Expectation and Joint Non-Vacuity

This module formalizes the 3D angular momentum expectation vector at integer cyclotron periods
`t = n τ` (Section 4 of Gallatin and McMorran, *Propagation of Vortex Electron Wave Functions in a
Magnetic Field*) and resolves the lines 511–514 sign-alternation claim, using standard Lean
axioms:

1. Transverse `angMomX` (`L_x`) alongside `angMomY` and `angMomZ`.
2. Unit `L²` normalization of `psi0PeriodState` and `1 / σ²` `L²`-norm of `psi1PeriodState`.
3. Exact 3D expectation values `⟨L_y⟩ = ħ / σ²` and `⟨L_x⟩ = ⟨L_z⟩ = 0` for `psi1PeriodState` for
   every `n : ℕ`, refuting the parallel/antiparallel switching claim (`electronOAM-arXiv.tex:511`).
4. Joint non-vacuity witness for Section 4 parameters (`L = 10 σ`, `R = 1000 L`, non-collinearity).
-/

public section

namespace Papers.arxiv_1202_5462

open MeasureTheory

/-- First component `L_x = -i ħ (y ∂_z - z ∂_y)` of orbital angular momentum on `Euclid3 → ℂ`. -/
noncomputable def angMomX (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  -Complex.I * hbar * ((r 1 : ℂ) * partialZ f r - (r 2 : ℂ) * partialY f r)

/-- Unapplied definition of `angMomX`. -/
theorem angMomX_def (hbar : ℝ) :
    angMomX hbar = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      -Complex.I * hbar *
        ((r 1 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 2 1) -
          (r 2 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 1 1)) := by
  funext f r; rw [angMomX, partialZ_apply, partialY_apply]

/-- Evaluation formula for `angMomX`. -/
@[simp]
theorem angMomX_apply (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) :
    angMomX hbar f r =
      -Complex.I * hbar *
        ((r 1 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 2 1) -
          (r 2 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 1 1)) := by
  rw [angMomX, partialZ_apply, partialY_apply]

private theorem integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) := by
  simpa [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < k)

private theorem integral_odd_pow_mul_exp_neg_mul_sq (b : ℝ) {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, (-x) ^ k * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x ^ k * Real.exp (-b * x ^ 2) :=
    integral_neg_eq_self (fun x ↦ x ^ k * Real.exp (-b * x ^ 2)) volume
  have heq : (fun x : ℝ ↦ (-x) ^ k * Real.exp (-b * (-x) ^ 2)) =
      fun x ↦ -(x ^ k * Real.exp (-b * x ^ 2)) := by
    ext x; rw [hk.neg_pow, neg_sq]; ring
  rw [heq, integral_neg] at hneg; linarith

private theorem integral_sq_mul_exp_neg_mul_sq' {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = 1 / (2 * b) * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.exp (-b * u ^ 2))
      (Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -b * u ^ 2) (-b * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-b))
    refine ((hasDerivAt_id x).mul h1.exp).congr_deriv ?_; simp only [id_eq, one_mul]; ring
  have hf := integrable_mul_exp_neg_mul_sq hb
  have hf' : Integrable (fun x : ℝ ↦
      Real.exp (-b * x ^ 2) - (2 * b) * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul (2 * b))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  rw [integral_sub (integrable_exp_neg_mul_sq hb)
      ((integrable_pow_mul_exp_neg_mul_sq hb 2).const_mul (2 * b)),
    integral_const_mul, integral_gaussian b, sub_eq_zero] at hzero
  have hb2 : 2 * b ≠ 0 := by positivity
  rw [one_div, inv_mul_eq_div, eq_div_iff hb2, mul_comm, hzero.symm]

private theorem integral_pow0_mul_exp_neg_inv {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 0 * Real.exp (-(1 / a ^ 2) * x ^ 2) = a * Real.sqrt Real.pi := by
  simp only [pow_zero, one_mul]; rw [integral_gaussian (1 / a ^ 2), div_div_eq_mul_div, div_one,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le, mul_comm]

private theorem integral_pow2_mul_exp_neg_inv {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / a ^ 2) * x ^ 2) = (a ^ 3 / 2) * Real.sqrt Real.pi := by
  rw [integral_sq_mul_exp_neg_mul_sq' (by positivity : 0 < 1 / a ^ 2), div_div_eq_mul_div,
    div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq ha.le]; field_simp [ha.ne']

private noncomputable def monomGauss3 (bx by_ bz : ℝ) (a b c : ℕ) (K : ℂ) (r : Euclid3) : ℂ :=
  K * (((r 0 ^ a * Real.exp (-bx * r 0 ^ 2)) * (r 1 ^ b * Real.exp (-by_ * r 1 ^ 2)) *
    (r 2 ^ c * Real.exp (-bz * r 2 ^ 2)) : ℝ) : ℂ)

private noncomputable def monomGauss1 (bx by_ bz : ℝ) (a b c : ℕ) (K : ℂ) (i : Fin 3) (x : ℝ) : ℂ :=
  match i with
  | 0 => K * ((x ^ a * Real.exp (-bx * x ^ 2) : ℝ) : ℂ)
  | 1 => ((x ^ b * Real.exp (-by_ * x ^ 2) : ℝ) : ℂ)
  | 2 => ((x ^ c * Real.exp (-bz * x ^ 2) : ℝ) : ℂ)

private theorem monomGauss3_eq_prod (bx by_ bz : ℝ) (a b c : ℕ) (K : ℂ) (v : Fin 3 → ℝ) :
    monomGauss3 bx by_ bz a b c K (WithLp.toLp 2 v) =
      ∏ i : Fin 3, monomGauss1 bx by_ bz a b c K i (v i) := by
  simp only [monomGauss3, monomGauss1, Fin.prod_univ_three]; push_cast; ring

private theorem integrable_monomGauss1 {bx by_ bz : ℝ} (hbx : 0 < bx) (hby : 0 < by_)
    (hbz : 0 < bz) (a b c : ℕ) (K : ℂ) (i : Fin 3) :
    Integrable (monomGauss1 bx by_ bz a b c K i) := by
  fin_cases i
  · exact (integrable_pow_mul_exp_neg_mul_sq hbx a).ofReal.const_mul K
  · exact (integrable_pow_mul_exp_neg_mul_sq hby b).ofReal
  · exact (integrable_pow_mul_exp_neg_mul_sq hbz c).ofReal

private theorem integrable_monomGauss3 {bx by_ bz : ℝ} (hbx : 0 < bx) (hby : 0 < by_)
    (hbz : 0 < bz) (a b c : ℕ) (K : ℂ) :
    Integrable (monomGauss3 bx by_ bz a b c K) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦ monomGauss3 bx by_ bz a b c K (WithLp.toLp 2 v))
  simp_rw [monomGauss3_eq_prod]
  exact Integrable.fintype_prod (integrable_monomGauss1 hbx hby hbz a b c K)

private theorem integral_monomGauss3 {bx by_ bz : ℝ} (hbx : 0 < bx) (hby : 0 < by_)
    (hbz : 0 < bz) (a b c : ℕ) (K : ℂ) :
    ∫ r : Euclid3, monomGauss3 bx by_ bz a b c K r =
      K * ((∫ x : ℝ, x ^ a * Real.exp (-bx * x ^ 2) : ℝ) : ℂ) *
        ((∫ y : ℝ, y ^ b * Real.exp (-by_ * y ^ 2) : ℝ) : ℂ) *
        ((∫ z : ℝ, z ^ c * Real.exp (-bz * z ^ 2) : ℝ) : ℂ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ, monomGauss3 bx by_ bz a b c K (WithLp.toLp 2 v) = _
  simp_rw [monomGauss3_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod (f := monomGauss1 bx by_ bz a b c K),
    Fin.prod_univ_three]
  dsimp only [monomGauss1]
  rw [integral_const_mul,
    show (fun x : ℝ ↦ ((x ^ a * Real.exp (-bx * x ^ 2) : ℝ) : ℂ)) =
      fun x ↦ Complex.ofRealCLM (x ^ a * Real.exp (-bx * x ^ 2)) from rfl,
    show (fun y : ℝ ↦ ((y ^ b * Real.exp (-by_ * y ^ 2) : ℝ) : ℂ)) =
      fun y ↦ Complex.ofRealCLM (y ^ b * Real.exp (-by_ * y ^ 2)) from rfl,
    show (fun z : ℝ ↦ ((z ^ c * Real.exp (-bz * z ^ 2) : ℝ) : ℂ)) =
      fun z ↦ Complex.ofRealCLM (z ^ c * Real.exp (-bz * z ^ 2)) from rfl,
    Complex.ofRealCLM.integral_comp_comm (integrable_pow_mul_exp_neg_mul_sq hbx a),
    Complex.ofRealCLM.integral_comp_comm (integrable_pow_mul_exp_neg_mul_sq hby b),
    Complex.ofRealCLM.integral_comp_comm (integrable_pow_mul_exp_neg_mul_sq hbz c)]
  simp only [Complex.ofRealCLM_apply]

private theorem integral_monomGauss3_eq_zero_of_odd {bx by_ bz : ℝ} (hbx : 0 < bx) (hby : 0 < by_)
    (hbz : 0 < bz) {a b c : ℕ} (hodd : Odd a ∨ Odd b ∨ Odd c) (K : ℂ) :
    ∫ r : Euclid3, monomGauss3 bx by_ bz a b c K r = 0 := by
  rw [integral_monomGauss3 hbx hby hbz a b c K]
  rcases hodd with ha | hb | hc
  · rw [integral_odd_pow_mul_exp_neg_mul_sq bx ha]; simp
  · rw [integral_odd_pow_mul_exp_neg_mul_sq by_ hb]; simp
  · rw [integral_odd_pow_mul_exp_neg_mul_sq bz hc]; simp

private theorem normSq_cpow_neg_half_one_add_I_mul (d : ℝ) :
    ‖((1 : ℂ) + Complex.I * (d : ℂ)) ^ (-(1 / 2 : ℂ))‖ ^ 2 = (Real.sqrt (1 + d ^ 2))⁻¹ := by
  set z : ℂ := (1 : ℂ) + Complex.I * (d : ℂ)
  have hz0 : z ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [z] using congrArg Complex.re h0)
  have hsq : (z ^ (-(1 / 2 : ℂ))) ^ 2 = z⁻¹ := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = (-1 : ℂ) by norm_num,
      Complex.cpow_neg_one]
  set P : ℂ := z ^ (-(1 / 2 : ℂ))
  have hP2 : (‖P‖ ^ 2) ^ 2 = ((Real.sqrt (1 + d ^ 2))⁻¹) ^ 2 := by
    rw [← pow_mul, mul_comm 2 2, pow_mul, ← norm_pow, hsq, norm_inv, inv_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, show z.re = 1 by simp [z],
      show z.im = d by simp [z], inv_pow, Real.sq_sqrt (by positivity)]; ring
  have hpos1 : 0 < ‖P‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact inv_ne_zero hz0 hsq.symm))
  have hpos2 : 0 < (Real.sqrt (1 + d ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hP2 :
    (‖P‖ ^ 2 - (Real.sqrt (1 + d ^ 2))⁻¹) * (‖P‖ ^ 2 + (Real.sqrt (1 + d ^ 2))⁻¹) = 0)
    ).resolve_right (add_pos hpos1 hpos2).ne')

private theorem disp_eq_one_add_I_mul (m σ hbar t : ℝ) (hm : 0 < m) (hσ : 0 < σ) :
    (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * m * σ ^ 2) =
      (1 : ℂ) + Complex.I * ((hbar * t / (m * σ ^ 2) : ℝ) : ℂ) := by
  push_cast; field_simp [Complex.I_ne_zero, hm.ne', hσ.ne']; ring_nf; simp [Complex.I_sq]; ring

private theorem zeta_re_and_normSq (d : ℝ) :
    (((1 : ℂ) + Complex.I * (d : ℂ))⁻¹).re = (1 + d ^ 2)⁻¹ ∧
      Complex.normSq ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹ = (1 + d ^ 2)⁻¹ := by
  have hns : Complex.normSq ((1 : ℂ) + Complex.I * (d : ℂ)) = 1 + d ^ 2 := by
    simp [Complex.normSq_apply, sq]
  exact ⟨by rw [Complex.inv_re, hns]; simp, by rw [Complex.normSq_inv, hns]⟩

private noncomputable def coordC'' (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)

private theorem coordC''_apply (i : Fin 3) (r : Euclid3) : coordC'' i r = (r i : ℂ) := rfl

private noncomputable def periodD (m ω σ hbar : ℝ) (n : ℕ) : ℝ :=
  hbar * (n * cyclotronPeriod ω) / (m * σ ^ 2)

private noncomputable def periodS (m ω σ hbar : ℝ) (n : ℕ) : ℝ :=
  1 + periodD m ω σ hbar n ^ 2

private lemma periodS_pos (m ω σ hbar : ℝ) (n : ℕ) : 0 < periodS m ω σ hbar n := by
  dsimp [periodS]; positivity

private noncomputable def periodSigmaZ (m ω σ hbar : ℝ) (n : ℕ) : ℝ :=
  σ * Real.sqrt (periodS m ω σ hbar n)

private lemma periodSigmaZ_pos {σ : ℝ} (hσ : 0 < σ) (m ω hbar : ℝ) (n : ℕ) :
    0 < periodSigmaZ m ω σ hbar n :=
  mul_pos hσ (Real.sqrt_pos.mpr (periodS_pos m ω σ hbar n))

private lemma periodSigmaZ_sq (m ω σ hbar : ℝ) (n : ℕ) :
    periodSigmaZ m ω σ hbar n ^ 2 = periodS m ω σ hbar n * σ ^ 2 := by
  dsimp [periodSigmaZ]
  rw [mul_pow, Real.sq_sqrt (periodS_pos m ω σ hbar n).le, mul_comm (periodS m ω σ hbar n)]

private noncomputable def periodZeta (m ω σ hbar : ℝ) (n : ℕ) : ℂ :=
  ((1 : ℂ) + Complex.I * (periodD m ω σ hbar n : ℂ))⁻¹

private noncomputable def periodK (m ω σ L hbar : ℝ) (n : ℕ) : ℂ :=
  ((σ ^ 4 * (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) *
    Real.sqrt (periodS m ω σ hbar n)) : ℝ)⁻¹ : ℂ)

private noncomputable def periodGauss3 (m ω σ L hbar : ℝ) (n a b c : ℕ) (K : ℂ) :
    Euclid3 → ℂ :=
  monomGauss3 (1 / σ ^ 2) (1 / L ^ 2) (1 / periodSigmaZ m ω σ hbar n ^ 2) a b c K

private lemma integrable_periodGauss3 {m ω σ L hbar : ℝ} (hσ : 0 < σ) (hL : 0 < L) (n a b c : ℕ)
    (K : ℂ) : Integrable (periodGauss3 m ω σ L hbar n a b c K) :=
  integrable_monomGauss3 (by positivity) (by positivity)
    (one_div_pos.mpr (sq_pos_of_pos (periodSigmaZ_pos hσ m ω hbar n))) a b c K

private lemma integral_periodGauss3_eq_zero_of_odd {m ω σ L hbar : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (n : ℕ) {a b c : ℕ} (hodd : Odd a ∨ Odd b ∨ Odd c) (K : ℂ) :
    ∫ r : Euclid3, periodGauss3 m ω σ L hbar n a b c K r = 0 :=
  integral_monomGauss3_eq_zero_of_odd (by positivity) (by positivity)
    (one_div_pos.mpr (sq_pos_of_pos (periodSigmaZ_pos hσ m ω hbar n))) hodd K

private theorem normSq_psi0PeriodState_eq {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hL : 0 < L) (n : ℕ) (r : Euclid3) :
    let s : ℝ := periodS m ω σ hbar n
    ‖psi0PeriodState m ω R σ L hbar n r‖ ^ 2 =
      (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) * Real.sqrt s)⁻¹ *
        (Real.exp (-(1 / σ ^ 2) * r 0 ^ 2) * Real.exp (-(1 / L ^ 2) * r 1 ^ 2) *
          Real.exp (-(1 / (s * σ ^ 2)) * r 2 ^ 2)) := by
  intro s
  let d : ℝ := periodD m ω σ hbar n
  set t : ℝ := n * cyclotronPeriod ω
  have hc_nn : 0 ≤ Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  have hs_pos : 0 < s := periodS_pos m ω σ hbar n
  set dz : ℂ := (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * m * σ ^ 2)
  have hdz_eq : dz = (1 : ℂ) + Complex.I * (d : ℂ) := disp_eq_one_add_I_mul m σ hbar t hm hσ
  have hζ := zeta_re_and_normSq d
  rw [psi0PeriodState_apply]
  dsimp only
  rw [show (1 : ℂ) - (hbar : ℂ) * ((n * cyclotronPeriod ω : ℝ) : ℂ) /
      (Complex.I * (m : ℂ) * (σ : ℂ) ^ 2) = dz from rfl]
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc_nn,
    norm_pow, norm_neg, norm_one, one_pow, one_pow, mul_one,
    show ‖dz ^ (-(1 / 2 : ℂ))‖ ^ 2 = (Real.sqrt s)⁻¹ by
      rw [hdz_eq]; exact normSq_cpow_neg_half_one_add_I_mul d,
    Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : 2 * (-((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) - (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
      Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
      ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / dz).re =
      (-(1 / σ ^ 2) * r 0 ^ 2) + (-(1 / L ^ 2) * r 1 ^ 2) + (-(1 / (s * σ ^ 2)) * r 2 ^ 2) := by
    have hdiv : (((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / dz).re =
        (r 2 ^ 2 / (2 * σ ^ 2)) * (dz⁻¹).re := by
      rw [div_eq_mul_inv, show ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) =
        ((r 2 ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    have h1 : (((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2))).re = r 0 ^ 2 / (2 * σ ^ 2) := by
      rw [show (r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) = ((r 0 ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
    have h2 : (((r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2))).re = r 1 ^ 2 / (2 * L ^ 2) := by
      rw [show (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) = ((r 1 ^ 2 / (2 * L ^ 2) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
    have h3 : (Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ)).re = 0 := by
      rw [show Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) =
        Complex.I * ((m * ω * R * r 1 / hbar : ℝ) : ℂ) by push_cast; ring, Complex.I_mul_re,
        Complex.ofReal_im, neg_zero]
    rw [Complex.sub_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
      h1, h2, h3, hdiv, hdz_eq, hζ.1]
    dsimp [s, periodS, d]
    field_simp [hσ.ne', hL.ne', show (1 + periodD m ω σ hbar n ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  rw [Nat.cast_ofNat, hre, Real.exp_add, Real.exp_add]
  ring

/-- Unit `L²` normalization `∫ r, ‖psi0PeriodState m ω R σ L hbar n r‖² = 1` for all `n : ℕ`. -/
theorem integral_normSq_psi0PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hL : 0 < L) (n : ℕ) :
    ∫ r : Euclid3, ‖psi0PeriodState m ω R σ L hbar n r‖ ^ 2 = 1 := by
  let s : ℝ := periodS m ω σ hbar n
  have hs_pos : 0 < s := periodS_pos m ω σ hbar n
  let σz : ℝ := periodSigmaZ m ω σ hbar n
  have hσz_pos : 0 < σz := periodSigmaZ_pos hσ m ω hbar n
  let K : ℝ := (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) * Real.sqrt s)⁻¹
  have hEq : (fun r : Euclid3 ↦ ‖psi0PeriodState m ω R σ L hbar n r‖ ^ 2) =
      fun r ↦ RCLike.re (periodGauss3 m ω σ L hbar n 0 0 0 (K : ℂ) r) := by
    ext r; rw [normSq_psi0PeriodState_eq hm hσ hL n r]
    change _ = (periodGauss3 m ω σ L hbar n 0 0 0 (K : ℂ) r).re
    dsimp only [K, periodGauss3, monomGauss3]
    rw [periodSigmaZ_sq, mul_comm s]
    dsimp only [s]
    simp only [pow_zero, one_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hint := integrable_periodGauss3 (m := m) (ω := ω) (hbar := hbar) hσ hL n 0 0 0 (K : ℂ)
  rw [hEq, integral_re hint]
  change (∫ r : Euclid3, periodGauss3 m ω σ L hbar n 0 0 0 (K : ℂ) r).re = 1
  dsimp only [periodGauss3]
  rw [integral_monomGauss3 (by positivity) (by positivity) (by positivity) 0 0 0 _,
    integral_pow0_mul_exp_neg_inv hσ, integral_pow0_mul_exp_neg_inv hL,
    integral_pow0_mul_exp_neg_inv hσz_pos]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsrt : Real.sqrt (periodS m ω σ hbar n) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  dsimp [K, σz, periodSigmaZ, s]
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le]
  field_simp [hσ.ne', hL.ne', hpi, hsrt]
  rw [Real.sq_sqrt Real.pi_pos.le]

private theorem normSq_vortexFactor_mul_cyclotronPeriod {m ω σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hω : ω ≠ 0) (n : ℕ) (r : Euclid3) :
    let d : ℝ := periodD m ω σ hbar n
    let s : ℝ := periodS m ω σ hbar n
    ‖vortexFactor m ω σ hbar (n * cyclotronPeriod ω) r‖ ^ 2 =
      r 0 ^ 2 - (2 * d / s) * (r 0 * r 2) + s⁻¹ * r 2 ^ 2 := by
  intro d s
  have hv := vortexFactor_mul_cyclotronPeriod (m := m) (ω := ω) (σ := σ) (hbar := hbar) hω n r
  have hdz : ((1 : ℂ) - (hbar : ℂ) * (n * cyclotronPeriod ω : ℝ) / (Complex.I * m * σ ^ 2))⁻¹ =
      ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹ := by
    congr 1; exact disp_eq_one_add_I_mul m σ hbar _ hm hσ
  have hζ := zeta_re_and_normSq d
  set ζ : ℂ := ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹
  have him_z : ζ.im = -(d / s) := by
    have hns1 : Complex.normSq ((1 : ℂ) + Complex.I * (d : ℂ)) = s := by
      simp [s, periodS, d, Complex.normSq_apply, sq]
    rw [Complex.inv_im, hns1]
    simp [neg_div]
  have hns_z : ζ.re * ζ.re + ζ.im * ζ.im = s⁻¹ := by
    simpa [Complex.normSq_apply, s, periodS, d] using hζ.2
  rw [hv, div_eq_mul_inv, hdz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (-(r 0 : ℂ) + Complex.I * ((r 2 : ℂ) * ζ)).re = -r 0 - r 2 * ζ.im := by
    simp [Complex.mul_re]; ring
  have him : (-(r 0 : ℂ) + Complex.I * ((r 2 : ℂ) * ζ)).im = r 2 * ζ.re := by
    simp [Complex.mul_im]
  rw [hre, him, show (-r 0 - r 2 * ζ.im) * (-r 0 - r 2 * ζ.im) + r 2 * ζ.re * (r 2 * ζ.re) =
    r 0 ^ 2 + 2 * ζ.im * (r 0 * r 2) + (ζ.re * ζ.re + ζ.im * ζ.im) * r 2 ^ 2 by ring,
    hns_z, him_z]
  ring

/-- `L²`-norm `∫ r, ‖psi1PeriodState m ω R σ L hbar n r‖² = 1 / σ²` for all `n : ℕ`. -/
theorem integral_normSq_psi1PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (n : ℕ) :
    ∫ r : Euclid3, ‖psi1PeriodState m ω R σ L hbar n r‖ ^ 2 = 1 / σ ^ 2 := by
  let d : ℝ := periodD m ω σ hbar n
  let s : ℝ := periodS m ω σ hbar n
  have hs_pos : 0 < s := periodS_pos m ω σ hbar n
  let σz : ℝ := periodSigmaZ m ω σ hbar n
  have hσz_pos : 0 < σz := periodSigmaZ_pos hσ m ω hbar n
  let K : ℝ := (σ ^ 4 * (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) * Real.sqrt s))⁻¹
  let f1 : Euclid3 → ℝ := fun r ↦ RCLike.re (periodGauss3 m ω σ L hbar n 2 0 0 K r)
  let f2 : Euclid3 → ℝ := fun r ↦
    RCLike.re (periodGauss3 m ω σ L hbar n 1 0 1 (-(2 * d / s * K) : ℝ) r)
  let f3 : Euclid3 → ℝ := fun r ↦ RCLike.re (periodGauss3 m ω σ L hbar n 0 0 2 (s⁻¹ * K : ℝ) r)
  have hi1 : Integrable f1 :=
    (integrable_periodGauss3 (m := m) (ω := ω) (hbar := hbar) hσ hL n 2 0 0 K).re
  have hi2 : Integrable f2 :=
    (integrable_periodGauss3 (m := m) (ω := ω) (hbar := hbar) hσ hL n 1 0 1 _).re
  have hi3 : Integrable f3 :=
    (integrable_periodGauss3 (m := m) (ω := ω) (hbar := hbar) hσ hL n 0 0 2 _).re
  have hEq : (fun r : Euclid3 ↦ ‖psi1PeriodState m ω R σ L hbar n r‖ ^ 2) =
      fun r ↦ (f1 r + f2 r) + f3 r := by
    ext r
    have hv := normSq_vortexFactor_mul_cyclotronPeriod (m := m) (ω := ω) (σ := σ) (hbar := hbar)
      hm hσ hω n r
    have h0 := normSq_psi0PeriodState_eq (ω := ω) (R := R) (L := L) (hbar := hbar) hm hσ hL n r
    have hinv4 : ‖((σ : ℂ) ^ 2)⁻¹‖ ^ 2 = (σ ^ 4)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hσ.le, inv_pow]; ring
    rw [psi1PeriodState_apply, norm_mul, norm_mul, mul_pow, mul_pow, hv, hinv4, h0]
    change _ = (periodGauss3 m ω σ L hbar n 2 0 0 K r).re +
      (periodGauss3 m ω σ L hbar n 1 0 1 (-(2 * d / s * K) : ℝ) r).re +
      (periodGauss3 m ω σ L hbar n 0 0 2 (s⁻¹ * K : ℝ) r).re
    dsimp only [periodGauss3, monomGauss3]
    rw [periodSigmaZ_sq, mul_comm s]
    dsimp only [s, d]
    simp only [Complex.re_ofReal_mul, Complex.ofReal_re, pow_zero, pow_one, one_mul]
    dsimp only [K]; rw [mul_inv]; ring
  have hi12 : Integrable (fun r ↦ f1 r + f2 r) := hi1.add hi2
  rw [hEq, integral_add hi12 hi3, integral_add hi1 hi2]
  have hint2 : ∫ r : Euclid3, f2 r = 0 := by
    change ∫ r : Euclid3, RCLike.re (periodGauss3 m ω σ L hbar n 1 0 1 _ r) = 0
    rw [integral_re (integrable_periodGauss3 hσ hL n 1 0 1 _),
      integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _]
    simp
  have hint1 : ∫ r : Euclid3, f1 r = 1 / (2 * σ ^ 2) := by
    change (∫ r : Euclid3, RCLike.re (periodGauss3 m ω σ L hbar n 2 0 0 K r)) = _
    rw [integral_re (integrable_periodGauss3 hσ hL n 2 0 0 K)]
    change (∫ r : Euclid3, periodGauss3 m ω σ L hbar n 2 0 0 (K : ℂ) r).re = _
    dsimp only [periodGauss3]
    rw [integral_monomGauss3 (by positivity) (by positivity) (by positivity) 2 0 0 _,
      integral_pow2_mul_exp_neg_inv hσ, integral_pow0_mul_exp_neg_inv hL,
      integral_pow0_mul_exp_neg_inv hσz_pos]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsrt : Real.sqrt (periodS m ω σ hbar n) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    dsimp [K, σz, periodSigmaZ, s]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le]
    field_simp [hσ.ne', hL.ne', hpi, hsrt]
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hint3 : ∫ r : Euclid3, f3 r = 1 / (2 * σ ^ 2) := by
    change (∫ r : Euclid3, RCLike.re (periodGauss3 m ω σ L hbar n 0 0 2 (s⁻¹ * K : ℝ) r)) = _
    rw [integral_re (integrable_periodGauss3 hσ hL n 0 0 2 _)]
    change (∫ r : Euclid3, periodGauss3 m ω σ L hbar n 0 0 2 (s⁻¹ * K : ℝ) r).re = _
    dsimp only [periodGauss3]
    rw [integral_monomGauss3 (by positivity) (by positivity) (by positivity) 0 0 2 _,
      integral_pow0_mul_exp_neg_inv hσ, integral_pow0_mul_exp_neg_inv hL,
      integral_pow2_mul_exp_neg_inv hσz_pos]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsrt : Real.sqrt (periodS m ω σ hbar n) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hs0 : periodS m ω σ hbar n ≠ 0 := hs_pos.ne'
    dsimp [K, σz, periodSigmaZ, s]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le, mul_pow,
      show Real.sqrt (periodS m ω σ hbar n) ^ 3 =
          periodS m ω σ hbar n * Real.sqrt (periodS m ω σ hbar n) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hs_pos.le]]
    field_simp [hσ.ne', hL.ne', hs0, hpi, hsrt]
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hint1, hint2, hint3, add_zero]; ring

private theorem hasFDerivAt_coordC'' (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ (y i : ℂ)) (coordC'' i) r := (coordC'' i).hasFDerivAt

private theorem coordC''_single (i j : Fin 3) :
    coordC'' i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordC''_apply]

private theorem hasFDerivAt_psi0PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (n : ℕ) (r : Euclid3) :
    let t : ℝ := n * cyclotronPeriod ω
    let d : ℝ := hbar * t / (m * σ ^ 2)
    let ζ : ℂ := ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹
    HasFDerivAt (psi0PeriodState m ω R σ L hbar n)
      (psi0PeriodState m ω R σ L hbar n r •
        ((-((r 0 : ℂ) / (σ : ℂ) ^ 2)) • coordC'' 0 +
          (-((r 1 : ℂ) / (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ)) • coordC'' 1 +
          (-(ζ * (r 2 : ℂ) / (σ : ℂ) ^ 2)) • coordC'' 2)) r := by
  intro t d ζ
  set C0 : ℂ := (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ *
    (-1 : ℂ) ^ n * ((1 : ℂ) + Complex.I * (d : ℂ)) ^ (-(1 / 2 : ℂ))
  let q0 : Euclid3 → ℂ := fun y ↦ -((y 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) -
    (y 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
    Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (y 1 : ℂ) -
    ζ * ((y 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2))
  have hc0 := hasFDerivAt_coordC'' 0 r
  have hc1 := hasFDerivAt_coordC'' 1 r
  have hc2 := hasFDerivAt_coordC'' 2 r
  have hq0 : HasFDerivAt q0
      ((-((r 0 : ℂ) / (σ : ℂ) ^ 2)) • coordC'' 0 +
        (-((r 1 : ℂ) / (L : ℂ) ^ 2) +
          Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ)) • coordC'' 1 +
        (-(ζ * (r 2 : ℂ) / (σ : ℂ) ^ 2)) • coordC'' 2) r := by
    have h0 := (hc0.pow 2).const_mul (-((2 * (σ : ℂ) ^ 2)⁻¹))
    have h1a := (hc1.pow 2).const_mul (-((2 * (L : ℂ) ^ 2)⁻¹))
    have h1b := hc1.const_mul (Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ))
    have h2 := (hc2.pow 2).const_mul (-(ζ * (2 * (σ : ℂ) ^ 2)⁻¹))
    refine (((h0.add h1a).add h1b).add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by dsimp [q0]; ring) |>.congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, smul_eq_mul, coordC''_apply]; ring
  have hexp := ((Complex.hasDerivAt_exp (q0 r)).comp_hasFDerivAt r hq0).const_mul C0
  have hpsi_eq : ∀ y : Euclid3, psi0PeriodState m ω R σ L hbar n y = C0 * Complex.exp (q0 y) := by
    intro y; rw [psi0PeriodState_apply]; dsimp only
    rw [disp_eq_one_add_I_mul m σ hbar (n * cyclotronPeriod ω) hm hσ]
    dsimp [C0, q0, ζ, d, t]; rw [div_eq_mul_inv]; ring_nf
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    hpsi_eq y)).congr_fderiv ?_
  rw [hpsi_eq r]
  ext w; simp only [smul_apply, smul_eq_mul]; ring

private theorem partials_psi1PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hω : ω ≠ 0) (n : ℕ) (r : Euclid3) :
    let t : ℝ := n * cyclotronPeriod ω
    let d : ℝ := hbar * t / (m * σ ^ 2)
    let ζ : ℂ := ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹
    let μ : ℂ := Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ)
    partialX (psi1PeriodState m ω R σ L hbar n) r =
      (-1 + (r 0 : ℂ) ^ 2 / (σ : ℂ) ^ 2 - Complex.I * ζ * (r 0 : ℂ) * (r 2 : ℂ) / (σ : ℂ) ^ 2) *
        ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r ∧
    partialY (psi1PeriodState m ω R σ L hbar n) r =
      (-(r 0 : ℂ) + Complex.I * ζ * (r 2 : ℂ)) * (-((r 1 : ℂ) / (L : ℂ) ^ 2) + μ) *
        ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r ∧
    partialZ (psi1PeriodState m ω R σ L hbar n) r =
      (Complex.I * ζ + ζ * (r 0 : ℂ) * (r 2 : ℂ) / (σ : ℂ) ^ 2 -
          Complex.I * ζ ^ 2 * (r 2 : ℂ) ^ 2 / (σ : ℂ) ^ 2) *
        ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r := by
  intro t d ζ μ
  let vFn : Euclid3 → ℂ := fun y ↦ (-(y 0 : ℂ) + Complex.I * ζ * (y 2 : ℂ)) * ((σ : ℂ) ^ 2)⁻¹
  have hv_eq : ∀ y : Euclid3,
      psi1PeriodState m ω R σ L hbar n y = vFn y * psi0PeriodState m ω R σ L hbar n y := by
    intro y
    rw [psi1PeriodState_apply, vortexFactor_mul_cyclotronPeriod hω n y,
      div_eq_mul_inv, disp_eq_one_add_I_mul m σ hbar _ hm hσ]
    dsimp [vFn, ζ, d, t]; ring
  have hvFn : HasFDerivAt vFn
      ((-((σ : ℂ) ^ 2)⁻¹) • coordC'' 0 + (Complex.I * ζ * ((σ : ℂ) ^ 2)⁻¹) • coordC'' 2) r := by
    have h0 := (hasFDerivAt_coordC'' 0 r).const_mul (-((σ : ℂ) ^ 2)⁻¹)
    have h2 := (hasFDerivAt_coordC'' 2 r).const_mul (Complex.I * ζ * ((σ : ℂ) ^ 2)⁻¹)
    refine (h0.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp [vFn]; ring) |>.congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, smul_eq_mul, coordC''_apply]
  have hpsi0 := hasFDerivAt_psi0PeriodState (ω := ω) (R := R) (L := L) (hbar := hbar) hm hσ n r
  have hfd := (hvFn.fun_mul hpsi0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ hv_eq y)
  rw [partialX_apply, partialY_apply, partialZ_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordC''_single, Fin.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [vFn, ζ, d, t]; ring
  · dsimp [vFn, ζ, d, t, μ]; ring
  · dsimp [vFn, ζ, d, t]; ring

private theorem star_psi0_mul_psi0_period {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hL : 0 < L) (n : ℕ) (r : Euclid3) :
    let s : ℝ := periodS m ω σ hbar n
    star (psi0PeriodState m ω R σ L hbar n r) * psi0PeriodState m ω R σ L hbar n r *
        ((σ : ℂ) ^ 4)⁻¹ =
      (((σ ^ 4 * (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) * Real.sqrt s))⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-(1 / σ ^ 2) * r 0 ^ 2) * Real.exp (-(1 / L ^ 2) * r 1 ^ 2) *
          Real.exp (-(1 / (s * σ ^ 2)) * r 2 ^ 2) : ℝ) : ℂ) := by
  intro s
  have hcm : star (psi0PeriodState m ω R σ L hbar n r) * psi0PeriodState m ω R σ L hbar n r =
      ((‖psi0PeriodState m ω R σ L hbar n r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [hcm, normSq_psi0PeriodState_eq hm hσ hL n r]
  dsimp only [s]
  push_cast; rw [mul_inv]; ring

private theorem star_psi1PeriodState_eq {m ω σ hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    (hω : ω ≠ 0) (R L : ℝ) (n : ℕ) (r : Euclid3) :
    let t : ℝ := n * cyclotronPeriod ω
    let d : ℝ := hbar * t / (m * σ ^ 2)
    let ζ : ℂ := ((1 : ℂ) + Complex.I * (d : ℂ))⁻¹
    star (psi1PeriodState m ω R σ L hbar n r) =
      (-(r 0 : ℂ) - Complex.I * star ζ * (r 2 : ℂ)) * ((σ : ℂ) ^ 2)⁻¹ *
        star (psi0PeriodState m ω R σ L hbar n r) := by
  intro t d ζ
  have hv := vortexFactor_mul_cyclotronPeriod (m := m) (ω := ω) (σ := σ) (hbar := hbar) hω n r
  have hdz : ((1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * m * σ ^ 2))⁻¹ = ζ := by
    dsimp [ζ, d, t]; congr 1; exact disp_eq_one_add_I_mul m σ hbar _ hm hσ
  rw [psi1PeriodState_apply, hv, div_eq_mul_inv, hdz]
  simp only [star_mul, star_add, star_neg, star_inv₀, star_pow]
  have hrx : star (r 0 : ℂ) = (r 0 : ℂ) := by simp
  have hrz : star (r 2 : ℂ) = (r 2 : ℂ) := by simp
  have hrσ : star (σ : ℂ) = (σ : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := by simp
  rw [hrx, hrz, hrσ, hI]; ring

private lemma period_op_prod {m ω R σ L hbar : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hL : 0 < L)
    (n : ℕ) (r : Euclid3) (c1 pref ra x1 rb x2 : ℂ) :
    (c1 * ((σ : ℂ) ^ 2)⁻¹ * star (psi0PeriodState m ω R σ L hbar n r)) *
        (pref * (ra * (x1 * ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r) -
          rb * (x2 * ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r))) =
      c1 * pref * (ra * x1 - rb * x2) *
        periodGauss3 m ω σ L hbar n 0 0 0 (periodK m ω σ L hbar n) r := by
  have h0 := star_psi0_mul_psi0_period (ω := ω) (R := R) (hbar := hbar) hm hσ hL n r
  have hmul :
      (c1 * ((σ : ℂ) ^ 2)⁻¹ * star (psi0PeriodState m ω R σ L hbar n r)) *
        (pref * (ra * (x1 * ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r) -
          rb * (x2 * ((σ : ℂ) ^ 2)⁻¹ * psi0PeriodState m ω R σ L hbar n r))) =
      c1 * pref * (ra * x1 - rb * x2) *
        (star (psi0PeriodState m ω R σ L hbar n r) * psi0PeriodState m ω R σ L hbar n r *
          ((σ : ℂ) ^ 4)⁻¹) := by
    have hσ4 : ((σ : ℂ) ^ 2)⁻¹ * ((σ : ℂ) ^ 2)⁻¹ = ((σ : ℂ) ^ 4)⁻¹ := by ring
    rw [← hσ4]; ring
  rw [hmul, h0]
  dsimp only [periodGauss3, monomGauss3, periodK]
  rw [periodSigmaZ_sq, mul_comm (periodS m ω σ hbar n)]
  simp only [pow_zero, one_mul, neg_mul, Complex.ofReal_inv]

private theorem integral_sum_eight_monomGauss3 (g t1 t2 t3 t4 t5 t6 t7 t8 : Euclid3 → ℂ)
    (ht1 : Integrable t1) (ht2 : Integrable t2) (ht3 : Integrable t3) (ht4 : Integrable t4)
    (ht5 : Integrable t5) (ht6 : Integrable t6) (ht7 : Integrable t7) (ht8 : Integrable t8)
    (hEq : ∀ r, g r = t1 r + t2 r + t3 r + t4 r + t5 r + t6 r + t7 r + t8 r)
    (h1 : ∫ r, t1 r = 0) (h2 : ∫ r, t2 r = 0) (h3 : ∫ r, t3 r = 0) (h4 : ∫ r, t4 r = 0)
    (h5 : ∫ r, t5 r = 0) (h6 : ∫ r, t6 r = 0) (h7 : ∫ r, t7 r = 0) (h8 : ∫ r, t8 r = 0) :
    ∫ r : Euclid3, g r = 0 := by
  have ia : ∀ {a b : Euclid3 → ℂ}, Integrable a → Integrable b →
      Integrable (fun r ↦ a r + b r) := fun ha hb ↦ ha.add hb
  have hfn : g = fun r ↦ ((((((t1 r + t2 r) + t3 r) + t4 r) + t5 r) + t6 r) + t7 r) + t8 r :=
    funext hEq
  rw [hfn,
    integral_add (ia (ia (ia (ia (ia (ia ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8,
    integral_add (ia (ia (ia (ia (ia ht1 ht2) ht3) ht4) ht5) ht6) ht7,
    integral_add (ia (ia (ia (ia ht1 ht2) ht3) ht4) ht5) ht6,
    integral_add (ia (ia (ia ht1 ht2) ht3) ht4) ht5,
    integral_add (ia (ia ht1 ht2) ht3) ht4,
    integral_add (ia ht1 ht2) ht3,
    integral_add ht1 ht2,
    h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-- Exact `L_y` OAM expectation value of `psi1PeriodState` at `t = n τ`:
`∫ r, star (ψ₁(r, nτ)) * L_y ψ₁(r, nτ) = ħ / σ²` for all `n : ℕ`. -/
theorem expectation_angMomY_psi1PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (n : ℕ) :
    ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomY hbar (psi1PeriodState m ω R σ L hbar n) r =
      ((hbar / σ ^ 2 : ℝ) : ℂ) := by
  let d : ℝ := periodD m ω σ hbar n
  let s : ℝ := periodS m ω σ hbar n
  have hs_pos : 0 < s := periodS_pos m ω σ hbar n
  let σz : ℝ := periodSigmaZ m ω σ hbar n
  have hσz_pos : 0 < σz := periodSigmaZ_pos hσ m ω hbar n
  let ζ : ℂ := periodZeta m ω σ hbar n
  let K : ℂ := periodK m ω σ L hbar n
  let t1 := periodGauss3 m ω σ L hbar n 2 0 0 ((hbar : ℂ) * ζ * K)
  let t2 := periodGauss3 m ω σ L hbar n 0 0 2 ((hbar : ℂ) * star ζ * K)
  let t3 := periodGauss3 m ω σ L hbar n 2 0 2
    ((hbar : ℂ) * (ζ - star ζ) * (1 - ζ) / (σ : ℂ) ^ 2 * K)
  let t4 := periodGauss3 m ω σ L hbar n 1 0 1 ((hbar : ℂ) * Complex.I * (star ζ * ζ - 1) * K)
  let t5 := periodGauss3 m ω σ L hbar n 3 0 1
    ((hbar : ℂ) * (-Complex.I * (ζ - 1) / (σ : ℂ) ^ 2) * K)
  let t6 := periodGauss3 m ω σ L hbar n 1 0 3
    ((hbar : ℂ) * (Complex.I * star ζ * ζ * (1 - ζ) / (σ : ℂ) ^ 2) * K)
  have hi1 : Integrable t1 := integrable_periodGauss3 hσ hL n 2 0 0 _
  have hi2 : Integrable t2 := integrable_periodGauss3 hσ hL n 0 0 2 _
  have hi3 : Integrable t3 := integrable_periodGauss3 hσ hL n 2 0 2 _
  have hi4 : Integrable t4 := integrable_periodGauss3 hσ hL n 1 0 1 _
  have hi5 : Integrable t5 := integrable_periodGauss3 hσ hL n 3 0 1 _
  have hi6 : Integrable t6 := integrable_periodGauss3 hσ hL n 1 0 3 _
  have ia : ∀ {a b : Euclid3 → ℂ}, Integrable a → Integrable b →
      Integrable (fun r ↦ a r + b r) := fun ha hb ↦ ha.add hb
  have hEq : (fun r : Euclid3 ↦ star (psi1PeriodState m ω R σ L hbar n r) *
        angMomY hbar (psi1PeriodState m ω R σ L hbar n) r) =
      fun r ↦ ((((t1 r + t2 r) + t3 r) + t4 r) + t5 r) + t6 r := by
    ext r
    rcases partials_psi1PeriodState (R := R) (L := L) hm hσ hω n r with ⟨hpx, _, hpz⟩
    have hst := star_psi1PeriodState_eq (hbar := hbar) hm hσ hω R L n r
    rw [angMomY_apply, ← partialX_apply, ← partialZ_apply, hpx, hpz, hst,
      period_op_prod (m := m) (ω := ω) (R := R) (L := L) (hbar := hbar) hm hσ hL n r]
    dsimp only [t1, t2, t3, t4, t5, t6, periodGauss3, monomGauss3, K, periodK,
      ζ, periodZeta, periodD]
    rw [periodSigmaZ_sq, mul_comm (periodS m ω σ hbar n)]
    simp only [pow_zero, pow_one, one_mul]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hEq,
    integral_add (ia (ia (ia (ia hi1 hi2) hi3) hi4) hi5) hi6,
    integral_add (ia (ia (ia hi1 hi2) hi3) hi4) hi5,
    integral_add (ia (ia hi1 hi2) hi3) hi4,
    integral_add (ia hi1 hi2) hi3,
    integral_add hi1 hi2,
    integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _,
    integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 3)) _,
    integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _,
    add_zero, add_zero, add_zero]
  dsimp only [t1, t2, t3, periodGauss3]
  rw [integral_monomGauss3 (by positivity) (by positivity) (by positivity) 2 0 0 _,
    integral_monomGauss3 (by positivity) (by positivity) (by positivity) 0 0 2 _,
    integral_monomGauss3 (by positivity) (by positivity) (by positivity) 2 0 2 _,
    integral_pow2_mul_exp_neg_inv hσ, integral_pow0_mul_exp_neg_inv hσ,
    integral_pow0_mul_exp_neg_inv hL,
    integral_pow0_mul_exp_neg_inv hσz_pos, integral_pow2_mul_exp_neg_inv hσz_pos]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsrt : (Real.sqrt (periodS m ω σ hbar n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_pos).ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hζ_eq : ζ = ((1 : ℂ) - Complex.I * (d : ℂ)) / (s : ℂ) := by
    dsimp [ζ, periodZeta, s, periodS]
    have hns : ((1 : ℂ) + Complex.I * (d : ℂ)) * ((1 : ℂ) - Complex.I * (d : ℂ)) =
        ((1 + d ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; simp [Complex.I_sq]
    rw [eq_div_iff (by exact_mod_cast hs_pos.ne')]
    rw [inv_mul_eq_iff_eq_mul₀ (by intro h0; have := congrArg Complex.re h0; simp at this)]
    linear_combination -hns
  have hstar_eq : star ζ = ((1 : ℂ) + Complex.I * (d : ℂ)) / (s : ℂ) := by
    rw [hζ_eq, star_div₀]
    simp only [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have halg : ζ + (s : ℂ) * star ζ + ((s : ℂ) / 2) * (ζ - star ζ) * (1 - ζ) = 2 := by
    rw [hstar_eq, hζ_eq]
    have hs_eq : (s : ℂ) = 1 + (d : ℂ) ^ 2 := by dsimp [s, periodS]; push_cast; rfl
    field_simp [hsC]; rw [hs_eq]; ring_nf; simp [Complex.I_sq]; ring
  have hK_eval : K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz * Real.sqrt Real.pi : ℝ) : ℂ) =
      (2 * (σ : ℂ) ^ 2)⁻¹ := by
    dsimp [K, periodK, σz, periodSigmaZ]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le]
    push_cast; field_simp [hσC, hLC, hpi, hsrt]
    rw [show (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le]
  have hK_z2 : K * ((σ * Real.sqrt Real.pi : ℝ) : ℂ) * ((L * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) = (s : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ := by
    dsimp [K, periodK, σz, periodSigmaZ, s]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le, mul_pow,
      show Real.sqrt (periodS m ω σ hbar n) ^ 3 =
          periodS m ω σ hbar n * Real.sqrt (periodS m ω σ hbar n) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hs_pos.le]]
    push_cast; field_simp [hσC, hLC, hpi, hsrt]
    rw [show (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le]
  have hK_xz : K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) =
      (s : ℂ) * (σ : ℂ) ^ 2 * (4 * (σ : ℂ) ^ 2)⁻¹ := by
    dsimp [K, periodK, σz, periodSigmaZ, s]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL.le, mul_pow,
      show Real.sqrt (periodS m ω σ hbar n) ^ 3 =
          periodS m ω σ hbar n * Real.sqrt (periodS m ω σ hbar n) by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt hs_pos.le]]
    push_cast; field_simp [hσC, hLC, hpi, hsrt]
    rw [show (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le]
    ring
  have hT1 : (hbar : ℂ) * ζ * K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz * Real.sqrt Real.pi : ℝ) : ℂ) =
      (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ζ := by
    calc (hbar : ℂ) * ζ * K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
          ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz * Real.sqrt Real.pi : ℝ) : ℂ)
        = (hbar : ℂ) * ζ * (K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
            ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz * Real.sqrt Real.pi : ℝ) : ℂ)) := by ring
      _ = (hbar : ℂ) * ζ * (2 * (σ : ℂ) ^ 2)⁻¹ := by rw [hK_eval]
      _ = (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ζ := by ring
  have hT2 : (hbar : ℂ) * star ζ * K * ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) =
      (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ((s : ℂ) * star ζ) := by
    calc (hbar : ℂ) * star ζ * K * ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
          ((L * Real.sqrt Real.pi : ℝ) : ℂ) * ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ)
        = (hbar : ℂ) * star ζ * (K * ((σ * Real.sqrt Real.pi : ℝ) : ℂ) *
            ((L * Real.sqrt Real.pi : ℝ) : ℂ) *
            ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ)) := by ring
      _ = (hbar : ℂ) * star ζ * ((s : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹) := by rw [hK_z2]
      _ = (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ((s : ℂ) * star ζ) := by ring
  have hT3 : (hbar : ℂ) * (ζ - star ζ) * (1 - ζ) / (σ : ℂ) ^ 2 * K *
      ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) * ((L * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) =
      (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * (((s : ℂ) / 2) * (ζ - star ζ) * (1 - ζ)) := by
    calc (hbar : ℂ) * (ζ - star ζ) * (1 - ζ) / (σ : ℂ) ^ 2 * K *
          ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) * ((L * Real.sqrt Real.pi : ℝ) : ℂ) *
          ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ)
        = (hbar : ℂ) * (ζ - star ζ) * (1 - ζ) / (σ : ℂ) ^ 2 *
            (K * ((σ ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ) *
              ((L * Real.sqrt Real.pi : ℝ) : ℂ) *
              ((σz ^ 3 / 2 * Real.sqrt Real.pi : ℝ) : ℂ)) := by ring
      _ = (hbar : ℂ) * (ζ - star ζ) * (1 - ζ) / (σ : ℂ) ^ 2 *
            ((s : ℂ) * (σ : ℂ) ^ 2 * (4 * (σ : ℂ) ^ 2)⁻¹) := by rw [hK_xz]
      _ = (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * (((s : ℂ) / 2) * (ζ - star ζ) * (1 - ζ)) := by
          field_simp [hσC]; ring
  rw [hT1, hT2, hT3]
  calc (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ζ +
        (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * ((s : ℂ) * star ζ) +
        (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * (((s : ℂ) / 2) * (ζ - star ζ) * (1 - ζ))
      = (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ *
          (ζ + (s : ℂ) * star ζ + ((s : ℂ) / 2) * (ζ - star ζ) * (1 - ζ)) := by ring
    _ = (hbar : ℂ) * (2 * (σ : ℂ) ^ 2)⁻¹ * 2 := by rw [halg]
    _ = ((hbar / σ ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hσC]

/-- Exact `L_x` OAM expectation value of `psi1PeriodState` vanishes at `t = n τ` for all
`n : ℕ`. -/
theorem expectation_angMomX_psi1PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (n : ℕ) :
    ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomX hbar (psi1PeriodState m ω R σ L hbar n) r = 0 := by
  let ζ : ℂ := periodZeta m ω σ hbar n
  let μ : ℂ := Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ)
  let K : ℂ := periodK m ω σ L hbar n
  let A1 : ℂ := ζ
  let A2 : ℂ := -Complex.I * (ζ / (σ : ℂ) ^ 2 - ((L : ℂ) ^ 2)⁻¹)
  let A3 : ℂ := ζ / (L : ℂ) ^ 2 - ζ ^ 2 / (σ : ℂ) ^ 2
  let t1 := periodGauss3 m ω σ L hbar n 1 1 0 (-(hbar : ℂ) * A1 * K)
  let t2 := periodGauss3 m ω σ L hbar n 0 1 1 (-Complex.I * star ζ * (hbar : ℂ) * A1 * K)
  let t3 := periodGauss3 m ω σ L hbar n 2 1 1 (-(hbar : ℂ) * A2 * K)
  let t4 := periodGauss3 m ω σ L hbar n 1 1 2
    ((-(hbar : ℂ) * A3 - Complex.I * star ζ * (hbar : ℂ) * A2) * K)
  let t5 := periodGauss3 m ω σ L hbar n 0 1 3 (-Complex.I * star ζ * (hbar : ℂ) * A3 * K)
  let t6 := periodGauss3 m ω σ L hbar n 2 0 1 (Complex.I * (hbar : ℂ) * μ * K)
  let t7 := periodGauss3 m ω σ L hbar n 1 0 2 (-(hbar : ℂ) * μ * (star ζ - ζ) * K)
  let t8 := periodGauss3 m ω σ L hbar n 0 0 3 (Complex.I * (hbar : ℂ) * μ * star ζ * ζ * K)
  refine integral_sum_eight_monomGauss3 _ t1 t2 t3 t4 t5 t6 t7 t8
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (fun r ↦ ?_)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inl (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inl (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inl (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inr (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inr (by decide : Odd 3))) _)
  rcases partials_psi1PeriodState (R := R) (L := L) hm hσ hω n r with ⟨_, hpy, hpz⟩
  have hst := star_psi1PeriodState_eq (hbar := hbar) hm hσ hω R L n r
  rw [angMomX_apply, ← partialZ_apply, ← partialY_apply, hpz, hpy, hst,
    period_op_prod (m := m) (ω := ω) (R := R) (L := L) (hbar := hbar) hm hσ hL n r]
  dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, periodGauss3, monomGauss3, K, periodK,
    ζ, periodZeta, periodD, μ, A1, A2, A3]
  rw [periodSigmaZ_sq, mul_comm (periodS m ω σ hbar n)]
  simp only [pow_zero, pow_one, one_mul]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Exact `L_z` OAM expectation value of `psi1PeriodState` vanishes at `t = n τ` for all
`n : ℕ`. -/
theorem expectation_angMomZ_psi1PeriodState {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (n : ℕ) :
    ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomZ hbar (psi1PeriodState m ω R σ L hbar n) r = 0 := by
  let ζ : ℂ := periodZeta m ω σ hbar n
  let μ : ℂ := Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ)
  let K : ℂ := periodK m ω σ L hbar n
  let σ2i : ℂ := ((σ : ℂ) ^ 2)⁻¹
  let L2i : ℂ := ((L : ℂ) ^ 2)⁻¹
  let t1 := periodGauss3 m ω σ L hbar n 3 1 0 (Complex.I * (hbar : ℂ) * (L2i - σ2i) * K)
  let t2 := periodGauss3 m ω σ L hbar n 2 1 1 ((hbar : ℂ) * (star ζ - ζ) * (σ2i - L2i) * K)
  let t3 := periodGauss3 m ω σ L hbar n 1 1 2
    (Complex.I * (hbar : ℂ) * star ζ * ζ * (L2i - σ2i) * K)
  let t4 := periodGauss3 m ω σ L hbar n 1 1 0 (Complex.I * (hbar : ℂ) * K)
  let t5 := periodGauss3 m ω σ L hbar n 0 1 1 (-(star ζ * (hbar : ℂ)) * K)
  let t6 := periodGauss3 m ω σ L hbar n 3 0 0 (-(Complex.I * (hbar : ℂ) * μ) * K)
  let t7 := periodGauss3 m ω σ L hbar n 2 0 1 ((hbar : ℂ) * μ * (star ζ - ζ) * K)
  let t8 := periodGauss3 m ω σ L hbar n 1 0 2 (-(Complex.I * (hbar : ℂ) * μ * star ζ * ζ) * K)
  refine integral_sum_eight_monomGauss3 _ t1 t2 t3 t4 t5 t6 t7 t8
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (integrable_periodGauss3 hσ hL n _ _ _ _) (integrable_periodGauss3 hσ hL n _ _ _ _)
    (fun r ↦ ?_)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 3)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inl (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inl (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 3)) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inr (Or.inr (by decide : Odd 1))) _)
    (integral_periodGauss3_eq_zero_of_odd hσ hL n (Or.inl (by decide : Odd 1)) _)
  rcases partials_psi1PeriodState (R := R) (L := L) hm hσ hω n r with ⟨hpx, hpy, _⟩
  have hst := star_psi1PeriodState_eq (hbar := hbar) hm hσ hω R L n r
  rw [angMomZ_apply, ← partialY_apply, ← partialX_apply, hpy, hpx, hst,
    period_op_prod (m := m) (ω := ω) (R := R) (L := L) (hbar := hbar) hm hσ hL n r]
  dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, periodGauss3, monomGauss3, K, periodK,
    ζ, periodZeta, periodD, μ, σ2i, L2i]
  rw [periodSigmaZ_sq, mul_comm (periodS m ω σ hbar n)]
  simp only [pow_zero, pow_one, one_mul]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Refutation of the parallel/antiparallel alternation claim at `t = n τ`
(`ElectronOAM-arXiv.tex:511-514`): for `0 < m, ω, R, σ, L, hbar` and every `n : ℕ`, the
classical velocity at `t = n τ` is `(0, ω R, 0)`, the exact 3D quantum OAM expectation vector of
`psi1PeriodState` is `(0, ħ / σ², 0)` (normalized `⟨L_y⟩ / ⟨ψ₁ | ψ₁⟩ = ħ`), and their dot product
`ω R ħ / σ²` is strictly positive for both even and odd `n` (never antiparallel). -/
theorem oam_direction_at_cyclotronPeriod_always_parallel {m ω R σ L hbar : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (hR : 0 < R) (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (n : ℕ) :
    let t : ℝ := n * cyclotronPeriod ω
    let v : Euclid3 := deriv (cyclotronCenter ω R) t
    let expX : ℂ := ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomX hbar (psi1PeriodState m ω R σ L hbar n) r
    let expY : ℂ := ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomY hbar (psi1PeriodState m ω R σ L hbar n) r
    let expZ : ℂ := ∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar n r) *
        angMomZ hbar (psi1PeriodState m ω R σ L hbar n) r
    let normSq : ℝ := ∫ r : Euclid3, ‖psi1PeriodState m ω R σ L hbar n r‖ ^ 2
    v = !₂[0, ω * R, 0] ∧
      expX = 0 ∧ expY = ((hbar / σ ^ 2 : ℝ) : ℂ) ∧ expZ = 0 ∧
      normSq = 1 / σ ^ 2 ∧ expY / (normSq : ℂ) = (hbar : ℂ) ∧
      0 < v 0 * expX.re + v 1 * expY.re + v 2 * expZ.re := by
  intro t v expX expY expZ normSq
  have hderiv : HasDerivAt (cyclotronCenter ω R)
      !₂[-ω * R * Real.sin (ω * t), ω * R * Real.cos (ω * t), 0] t := by
    have hθ : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hx : HasDerivAt (fun s : ℝ ↦ R * (Real.cos (ω * s) - 1))
        (-ω * R * Real.sin (ω * t)) t := by
      refine (((Real.hasDerivAt_cos (ω * t)).comp t hθ).sub_const 1 |>.const_mul R).congr_deriv ?_
      ring
    have hy : HasDerivAt (fun s : ℝ ↦ R * Real.sin (ω * s)) (ω * R * Real.cos (ω * t)) t := by
      refine (((Real.hasDerivAt_sin (ω * t)).comp t hθ).const_mul R).congr_deriv ?_; ring
    have hfd : HasFDerivAt (fun s (i : Fin 3) ↦
        ![R * (Real.cos (ω * s) - 1), R * Real.sin (ω * s), 0] i)
        (ContinuousLinearMap.pi
          ![ContinuousLinearMap.toSpanSingleton ℝ (-ω * R * Real.sin (ω * t)),
            ContinuousLinearMap.toSpanSingleton ℝ (ω * R * Real.cos (ω * t)), 0]) t := by
      refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_
      fin_cases i
      · exact hx.hasFDerivAt
      · exact hy.hasFDerivAt
      · exact hasFDerivAt_const (0 : ℝ) t
    let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    refine ((hclm.hasFDerivAt.comp t hfd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        ext i; fin_cases i <;> simp [cyclotronCenter_apply, hclm])).hasDerivAt.congr_deriv ?_
    ext i; fin_cases i <;> simp [hclm]
  have hv_eq : v = !₂[0, ω * R, 0] := by
    dsimp [v]; rw [hderiv.deriv]
    have hθ : ω * t = (2 * n : ℕ) * Real.pi := by
      dsimp [t]; rw [cyclotronPeriod_apply]; field_simp [hω.ne']; push_cast; ring
    rw [hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ext i; fin_cases i <;> simp
  have hx := expectation_angMomX_psi1PeriodState (R := R) (hbar := hbar) hm hω.ne' hσ hL n
  have hy := expectation_angMomY_psi1PeriodState (R := R) (hbar := hbar) hm hω.ne' hσ hL n
  have hz := expectation_angMomZ_psi1PeriodState (R := R) (hbar := hbar) hm hω.ne' hσ hL n
  have hn := integral_normSq_psi1PeriodState (R := R) (hbar := hbar) hm hω.ne' hσ hL n
  have hnorm_div : expY / (normSq : ℂ) = (hbar : ℂ) := by
    dsimp only [expY, normSq]; rw [hy, hn]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']
  have halign : 0 < v 0 * expX.re + v 1 * expY.re + v 2 * expZ.re := by
    dsimp only [expX, expY, expZ]
    rw [hv_eq, hx, hy, hz]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.zero_re, Complex.ofReal_re, mul_zero, zero_add, add_zero]
    exact mul_pos (mul_pos hω hR) (div_pos hhbar (sq_pos_of_pos hσ))
  exact ⟨hv_eq, hx, hy, hz, hn, hnorm_div, halign⟩

/-- Joint non-vacuity witness for Section 4 parameters (`L = 10 σ`, `R = 1000 L`, off the
collinear `0.75 τ` plane dispersion locus): confirms every hypothesis of `oamfig1_snapshots`,
`normSq_psi0Evolved_eq`, `normSq_psi1Evolved_eq`, and
`oam_direction_at_cyclotronPeriod_always_parallel` holds simultaneously on a genuine 3D vortex
wavepacket. -/
theorem nodalLineAndOAM_nonvacuous_witness :
    let m : ℝ := 1; let ω : ℝ := 1; let σ : ℝ := 1; let L : ℝ := 10
    let R : ℝ := 10000; let hbar : ℝ := 1
    0 < m ∧ 0 < ω ∧ 0 < σ ∧ 0 < L ∧ 0 < R ∧ 0 < hbar ∧
      3 * Real.pi * hbar ^ 2 ≠ m ^ 2 * ω ^ 2 * σ ^ 4 ∧
      (∫ r : Euclid3, ‖psi0PeriodState m ω R σ L hbar 0 r‖ ^ 2 = 1) ∧
      (∫ r : Euclid3, ‖psi0PeriodState m ω R σ L hbar 1 r‖ ^ 2 = 1) ∧
      (∫ r : Euclid3, ‖psi1PeriodState m ω R σ L hbar 1 r‖ ^ 2 = 1 / σ ^ 2) ∧
      (∫ r : Euclid3, star (psi1PeriodState m ω R σ L hbar 1 r) *
        angMomY hbar (psi1PeriodState m ω R σ L hbar 1) r = ((hbar / σ ^ 2 : ℝ) : ℂ)) ∧
      deriv (cyclotronCenter ω R) (1 * cyclotronPeriod ω) = !₂[0, ω * R, 0] := by
  intro m ω σ L R hbar
  have h75 : 3 * Real.pi * hbar ^ 2 ≠ m ^ 2 * ω ^ 2 * σ ^ 4 := by
    dsimp [m, ω, σ, hbar]; norm_num; linarith [Real.two_le_pi]
  have h00 := integral_normSq_psi0PeriodState (m := m) (ω := ω) (R := R) (σ := σ) (L := L)
    (hbar := hbar) one_pos one_pos (by dsimp [L]; norm_num) 0
  have h01 := integral_normSq_psi0PeriodState (m := m) (ω := ω) (R := R) (σ := σ) (L := L)
    (hbar := hbar) one_pos one_pos (by dsimp [L]; norm_num) 1
  have hpar := oam_direction_at_cyclotronPeriod_always_parallel
    (m := m) (ω := ω) (R := R) (σ := σ) (L := L) (hbar := hbar)
    one_pos one_pos (by norm_num) one_pos (by norm_num) one_pos 1
  refine ⟨one_pos, one_pos, one_pos, by norm_num, by norm_num, one_pos, h75, h00, h01,
    hpar.2.2.2.2.1, hpar.2.2.1, ?_⟩
  simpa using hpar.1

end Papers.arxiv_1202_5462


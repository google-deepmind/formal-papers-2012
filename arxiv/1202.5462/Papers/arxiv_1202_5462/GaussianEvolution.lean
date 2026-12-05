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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Gaussian Wavepacket Time Evolution and Axial OAM Conservation

This module formalizes the analytic propagator integrals and Hamiltonian conservation law of
Section 4 (Equations `(3.5)`–`(3.8)` and `(3.13)`–`(3.16)`) of Gallatin and McMorran,
*Propagation of Vortex Electron Wave Functions in a Magnetic Field*, using standard Lean axioms:

1. **First-moment complex Gaussian integral and Feynman differentiation**:
   `integrable_mul_cexp_quadratic`, `integral_mul_cexp_quadratic`, and
   `deriv_integral_cexp_quadratic`, derived via differentiation under the integral sign.
2. **Perpendicular Gaussian propagator integrals (`(3.5)`, `(3.7)`, `(3.8)`)**:
   `psi0_propagator_integrable`, `psi0_propagator_integral`, `psi1_feynman_parametric_deriv`,
   `psi1_propagator_integrable`, `psi1_propagator_integral`, and the counterexample
   `psi1_eq_3_7_stray_N_counterexample` for the stray `propNormN` factor in `(3.7)`.
3. **Parallel propagation and axial OAM conservation (`(3.14)`–`(3.16)`)**:
   `psi0Parallel_propagator_integrable`, `psi0Parallel_propagator_integral`, the
   counterexample `psi0Parallel_eq_3_14_missing_half_counterexample` for the omitted `1/2` factor
   in `(3.14)`, `angMomZ_psi0ParallelEvolved`, `covariantDeriv`, `magneticHamiltonian`,
   `magneticHamiltonian_eq_covariantMomentumSq`, `commutator_angMomZ_magneticHamiltonian`
   (`[L_z, H] ψ = 0` for `C³` wavefunctions), and `hamiltonian_line759_coeff_counterexample`
   refuting the `e² B² / (2m)` coefficient on line 759 against `e² B² / (8m)`.
-/

public section

namespace Papers.arxiv_1202_5462

open Filter Laplacian MeasureTheory
open scoped RealInnerProductSpace Topology

/-! ### 1. First-Moment Complex Gaussian Integral and Feynman Differentiation -/

private theorem exp_mul3 (a b c : ℂ) :
    Complex.exp a * Complex.exp b * Complex.exp c = Complex.exp (a + b + c) := by
  rw [← Complex.exp_add, ← Complex.exp_add]

private theorem integrable_euclid3_prod {f : Euclid3 → ℂ} {c : ℂ} {g : Fin 3 → ℝ → ℂ}
    (hEq : ∀ v : Fin 3 → ℝ, f (WithLp.toLp 2 v) = c * ∏ i : Fin 3, g i (v i))
    (hg : ∀ i : Fin 3, Integrable (g i)) : Integrable f := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦ f (WithLp.toLp 2 v))
  rw [funext hEq]; exact (Integrable.fintype_prod hg).const_mul c

private theorem integral_euclid3_prod {f : Euclid3 → ℂ} {c : ℂ} {g : Fin 3 → ℝ → ℂ}
    (hEq : ∀ v : Fin 3 → ℝ, f (WithLp.toLp 2 v) = c * ∏ i : Fin 3, g i (v i)) :
    ∫ r : Euclid3, f r = c * ∏ i : Fin 3, ∫ u : ℝ, g i u := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ, f (WithLp.toLp 2 v) = _
  rw [funext hEq, integral_const_mul, integral_fintype_prod_volume_eq_prod]

private theorem norm_mul_cexp_le {b : ℂ} (hb : b.re < 0) (c d lam : ℂ)
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) (u : ℝ) :
    ‖(u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d)‖ ≤
      Real.exp ((|c.re| + 2) ^ 2 / (2 * (-b.re)) + d.re) *
        Real.exp (-((-b.re) / 2) * u ^ 2) := by
  have ha : 0 < -b.re := neg_pos.mpr hb
  have hu_exp : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have hlam_norm : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
  have hlam_re : |lam.re| ≤ 1 := (Complex.abs_re_le_norm lam).trans hlam_norm.le
  have heq : (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d).re =
      b.re * u ^ 2 + (c.re + lam.re) * u + d.re := by
    rw [show ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hlin : (c.re + lam.re) * u ≤ (|c.re| + 1) * |u| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have hsq_comp : (|c.re| + 2) * |u| ≤
      (-b.re) / 2 * u ^ 2 + (|c.re| + 2) ^ 2 / (2 * (-b.re)) := by
    have h1 : 2 * (-b.re) * ((|c.re| + 2) * |u|) ≤ (-b.re) ^ 2 * u ^ 2 + (|c.re| + 2) ^ 2 := by
      nlinarith [sq_abs u, sq_nonneg ((-b.re) * |u| - (|c.re| + 2))]
    have hid : (2 * (-b.re)) * ((-b.re) / 2 * u ^ 2 + (|c.re| + 2) ^ 2 / (2 * (-b.re))) =
        (-b.re) ^ 2 * u ^ 2 + (|c.re| + 2) ^ 2 := by field_simp [hb.ne]; ring
    exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * (-b.re))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, heq]
  calc |u| * Real.exp (b.re * u ^ 2 + (c.re + lam.re) * u + d.re)
      ≤ Real.exp |u| * Real.exp (b.re * u ^ 2 + (|c.re| + 1) * |u| + d.re) :=
        mul_le_mul hu_exp (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (b.re * u ^ 2 + (|c.re| + 2) * |u| + d.re) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (((|c.re| + 2) ^ 2 / (2 * (-b.re)) + d.re) + -((-b.re) / 2) * u ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_add _ _

private theorem hasDerivAt_integral_cexp_quadratic_raw {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)) ∧
      HasDerivAt (fun lam : ℂ ↦ ∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d))
        (∫ u : ℝ, (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)) 0 := by
  let F : ℂ → ℝ → ℂ := fun lam u ↦ Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d)
  let F' : ℂ → ℝ → ℂ := fun lam u ↦ (u : ℂ) * F lam u
  have h_diff : ∀ᵐ u ∂volume, ∀ lam ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (F · u) (F' lam u) lam := Filter.Eventually.of_forall fun u lam _ ↦ by
    have hlin : HasDerivAt (fun z : ℂ ↦ b * (u : ℂ) ^ 2 + (c + z) * (u : ℂ) + d) (u : ℂ) lam := by
      simpa using ((((hasDerivAt_id lam).const_add c).mul_const (u : ℂ)).const_add
        (b * (u : ℂ) ^ 2)).add_const d
    exact ((Complex.hasDerivAt_exp _).comp lam hlin).congr_deriv (by dsimp [F', F]; ring)
  simpa [F, F'] using hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun lam ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (by simpa [F] using integrable_cexp_quadratic' hb c d)
    (by fun_prop : Continuous (F' 0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u lam hlam ↦ norm_mul_cexp_le hb c d lam hlam u)
    ((integrable_exp_neg_mul_sq (by linarith : 0 < (-b.re) / 2)).const_mul _) h_diff

/-- Integrability of the first-moment complex Gaussian `u ↦ u * exp(b u² + c u + d)` when
`b.re < 0`. -/
theorem integrable_mul_cexp_quadratic {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)) :=
  (hasDerivAt_integral_cexp_quadratic_raw hb c d).1

/-- Feynman differentiation under the integral sign for `u ↦ exp(b u² + (c + λ) u + d)` at
`λ = 0`. -/
theorem hasDerivAt_integral_cexp_quadratic {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    HasDerivAt
      (fun lam : ℂ ↦ ∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d))
      (∫ u : ℝ, (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)) 0 :=
  (hasDerivAt_integral_cexp_quadratic_raw hb c d).2

/-- Closed-form first-moment complex Gaussian integral for `b.re < 0`. -/
theorem integral_mul_cexp_quadratic {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    ∫ u : ℝ, (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d) =
      (-c / (2 * b)) * (Real.pi / -b) ^ (1 / 2 : ℂ) * Complex.exp (d - c ^ 2 / (4 * b)) := by
  have hb0 : b ≠ 0 := fun hz ↦ by simp [hz] at hb
  have h1 := hasDerivAt_integral_cexp_quadratic hb c d
  rw [show (fun lam : ℂ ↦ ∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d)) =
      fun lam : ℂ ↦ (Real.pi / -b) ^ (1 / 2 : ℂ) * Complex.exp (d - (c + lam) ^ 2 / (4 * b))
    from funext fun lam ↦ by simpa using integral_cexp_quadratic hb (c + lam) d] at h1
  have hpoly : HasDerivAt (fun lam : ℂ ↦ d - (c + lam) ^ 2 / (4 * b)) (-(2 * c / (4 * b))) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_add c).pow 2).div_const (4 * b)).const_sub d
      |>.congr_deriv (by simp)
  exact h1.unique ((((Complex.hasDerivAt_exp _).comp 0 hpoly).const_mul _).congr_deriv
    (by simp only [add_zero]; field_simp [hb0]; ring))

/-- Derivative of the parametric complex Gaussian integral with respect to the linear shift `λ`
at `λ = 0`. -/
theorem deriv_integral_cexp_quadratic {b : ℂ} (hb : b.re < 0) (c d : ℂ) :
    deriv (fun lam : ℂ ↦ ∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + (c + lam) * (u : ℂ) + d)) 0 =
      ∫ u : ℝ, (u : ℂ) * Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d) :=
  (hasDerivAt_integral_cexp_quadratic hb c d).deriv

private theorem ne_zero_of_re_inv_pos {β : ℂ} (hβ : 0 < (β⁻¹).re) : β ≠ 0 :=
  fun h0 ↦ by simp [h0] at hβ

private theorem re_neg_inv_two_mul_lt_zero {β : ℂ} (hβ : 0 < (β⁻¹).re) :
    (-(2 * β)⁻¹).re < 0 := by
  have hEq : -(2 * β)⁻¹ = ((-((1 / 2 : ℝ)) : ℝ) : ℂ) * β⁻¹ := by push_cast; ring
  rw [hEq, Complex.re_ofReal_mul]; nlinarith

private theorem integrable_cexp_inv_beta {β : ℂ} (hβ : 0 < (β⁻¹).re) (c : ℂ) :
    Integrable (fun u : ℝ ↦ Complex.exp (-(2 * β)⁻¹ * (u : ℂ) ^ 2 + c * (u : ℂ))) := by
  simpa only [add_zero] using integrable_cexp_quadratic' (re_neg_inv_two_mul_lt_zero hβ) c 0

private theorem integral_cexp_inv_beta {β : ℂ} (hβ : 0 < (β⁻¹).re) (c : ℂ) :
    ∫ u : ℝ, Complex.exp (-(2 * β)⁻¹ * (u : ℂ) ^ 2 + c * (u : ℂ)) =
      (2 * Real.pi * β) ^ (1 / 2 : ℂ) * Complex.exp ((2 : ℂ)⁻¹ * β * c ^ 2) := by
  have hβ0 : β ≠ 0 := ne_zero_of_re_inv_pos hβ
  have h := integral_cexp_quadratic (re_neg_inv_two_mul_lt_zero hβ) c 0
  simp only [add_zero, neg_neg, zero_sub] at h
  rw [h]; congr 2 <;> [field_simp [hβ0]; (field_simp [hβ0]; ring)]

private theorem integrable_mul_cexp_inv_beta {β : ℂ} (hβ : 0 < (β⁻¹).re) (c : ℂ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) * Complex.exp (-(2 * β)⁻¹ * (u : ℂ) ^ 2 + c * (u : ℂ))) := by
  simpa only [add_zero] using integrable_mul_cexp_quadratic (re_neg_inv_two_mul_lt_zero hβ) c 0

private theorem integral_mul_cexp_inv_beta {β : ℂ} (hβ : 0 < (β⁻¹).re) (c : ℂ) :
    ∫ u : ℝ, (u : ℂ) * Complex.exp (-(2 * β)⁻¹ * (u : ℂ) ^ 2 + c * (u : ℂ)) =
      β * c * (2 * Real.pi * β) ^ (1 / 2 : ℂ) * Complex.exp ((2 : ℂ)⁻¹ * β * c ^ 2) := by
  have hβ0 : β ≠ 0 := ne_zero_of_re_inv_pos hβ
  have h := integral_mul_cexp_quadratic (re_neg_inv_two_mul_lt_zero hβ) c 0
  simp only [add_zero, neg_neg, zero_sub] at h
  rw [h, show -c / (2 * -(2 * β)⁻¹) = β * c by field_simp [hβ0],
    show (Real.pi : ℂ) / (2 * β)⁻¹ = 2 * Real.pi * β by field_simp [hβ0],
    show -(c ^ 2 / (4 * -(2 * β)⁻¹)) = (2 : ℂ)⁻¹ * β * c ^ 2 by field_simp [hβ0]; ring]

private theorem cpow_ne_zero_of_ne_zero {z e : ℂ} (hz : z ≠ 0) (he : e ≠ 0) : z ^ e ≠ 0 :=
  (Complex.cpow_ne_zero_iff_of_exponent_ne_zero he).mpr hz

/-! ### 2. Perpendicular Gaussian Propagator Integrals (`(3.5)`, `(3.7)`, `(3.8)`) -/

private noncomputable def perpPreFactor (m ω σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  propNormN m ω σ L hbar t *
    Complex.exp
      (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
        Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
          ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2))

private noncomputable def perpFactor (m ω R σ L hbar t : ℝ) (r : Euclid3) (lam : ℂ)
    (i : Fin 3) (u : ℝ) : ℂ :=
  match i with
  | 0 => Complex.exp
      (-(2 * betaX m ω σ hbar t)⁻¹ * (u : ℂ) ^ 2 + (alphaX m ω hbar t r - lam) * (u : ℂ))
  | 1 => Complex.exp
      (-(2 * betaY m ω L hbar t)⁻¹ * (u : ℂ) ^ 2 + alphaY m ω R hbar t r * (u : ℂ))
  | 2 => Complex.exp
      (-(2 * betaZ m σ hbar t)⁻¹ * (u : ℂ) ^ 2 + (alphaZ m hbar t r + Complex.I * lam) * (u : ℂ))

private theorem perpIntegrand_eq_prod (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) (lam : ℂ) (v : Fin 3 → ℝ) :
    magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
        Complex.exp (lam * (-(WithLp.toLp 2 v 0 : ℂ) + Complex.I * (WithLp.toLp 2 v 2 : ℂ))) *
        psi0Init σ L (m * ω * R) hbar (WithLp.toLp 2 v) =
      perpPreFactor m ω σ L hbar t r *
        ∏ i : Fin 3, perpFactor m ω R σ L hbar t r lam i (v i) := by
  rw [magneticPropagator_apply, psi0Init_apply, perpPreFactor, Fin.prod_univ_three]
  dsimp only [perpFactor]
  have hexp :
      (Complex.I / (2 * (hbar : ℂ))) *
          ((m * (r 2 - v 2) ^ 2 / t +
            (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
              ((r 0 - v 0) ^ 2 + (r 1 - v 1) ^ 2) +
            m * ω * (r 0 * v 1 - r 1 * v 0) : ℝ) : ℂ) +
          lam * (-(v 0 : ℂ) + Complex.I * (v 2 : ℂ)) +
          (-(((v 0 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
            (v 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (v 1 : ℂ)) =
        (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
          Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
            ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
            ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) +
          (-(2 * betaX m ω σ hbar t)⁻¹ * (v 0 : ℂ) ^ 2 +
            (alphaX m ω hbar t r - lam) * (v 0 : ℂ)) +
          (-(2 * betaY m ω L hbar t)⁻¹ * (v 1 : ℂ) ^ 2 + alphaY m ω R hbar t r * (v 1 : ℂ)) +
          (-(2 * betaZ m σ hbar t)⁻¹ * (v 2 : ℂ) ^ 2 +
            (alphaZ m hbar t r + Complex.I * lam) * (v 2 : ℂ)) := by
    rw [alphaX_apply, alphaY_apply, alphaZ_apply, betaX_apply, betaY_apply, betaZ_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hσ.ne', Complex.ofReal_ne_zero.mpr hL.ne',
      Complex.ofReal_ne_zero.mpr hhbar.ne', Complex.ofReal_ne_zero.mpr ht]
    ring
  set eK := Complex.exp ((Complex.I / (2 * (hbar : ℂ))) *
    ((m * (r 2 - v 2) ^ 2 / t + (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
      ((r 0 - v 0) ^ 2 + (r 1 - v 1) ^ 2) + m * ω * (r 0 * v 1 - r 1 * v 0) : ℝ) : ℂ))
  set eL := Complex.exp (lam * (-(v 0 : ℂ) + Complex.I * (v 2 : ℂ)))
  set eI := Complex.exp (-(((v 0 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
    (v 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
    Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (v 1 : ℂ))
  rw [show ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) * eK * eL *
        ((Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ * eI) =
      propNormN m ω σ L hbar t * (eK * eL * eI) by rw [propNormN_apply]; ring,
    exp_mul3, hexp, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc (propNormN m ω σ L hbar t), ← Complex.exp_add]; congr 2; ring

private theorem integrable_perpFactor {m ω R σ L hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (r : Euclid3) (lam : ℂ) (i : Fin 3) :
    Integrable (perpFactor m ω R σ L hbar t r lam i) := by
  fin_cases i
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaX]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaY]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaZ]; positivity) _

private theorem psi0_propagator_parametric_integrable (m ω R : ℝ) {σ L hbar t : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) (lam : ℂ) :
    Integrable (fun r' : Euclid3 ↦
      magneticPropagator m ω hbar r r' t *
        Complex.exp (lam * (-(r' 0 : ℂ) + Complex.I * (r' 2 : ℂ))) *
        psi0Init σ L (m * ω * R) hbar r') :=
  integrable_euclid3_prod (perpIntegrand_eq_prod m ω R hσ hL hhbar ht r lam)
    (integrable_perpFactor hσ hL r lam)

private theorem psi0_propagator_parametric_integral (m ω R : ℝ) {σ L hbar t : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) (lam : ℂ) :
    ∫ r' : Euclid3,
        magneticPropagator m ω hbar r r' t *
          Complex.exp (lam * (-(r' 0 : ℂ) + Complex.I * (r' 2 : ℂ))) *
          psi0Init σ L (m * ω * R) hbar r' =
      perpPreFactor m ω σ L hbar t r *
        ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)) *
        Complex.exp
          ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * (alphaX m ω hbar t r - lam) ^ 2 +
            (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
            (2 : ℂ)⁻¹ * betaZ m σ hbar t * (alphaZ m hbar t r + Complex.I * lam) ^ 2) := by
  rw [integral_euclid3_prod (perpIntegrand_eq_prod m ω R hσ hL hhbar ht r lam),
    Fin.prod_univ_three]
  dsimp only [perpFactor]
  rw [integral_cexp_inv_beta (by rw [re_inv_betaX]; positivity),
    integral_cexp_inv_beta (by rw [re_inv_betaY]; positivity),
    integral_cexp_inv_beta (by rw [re_inv_betaZ]; positivity)]
  set sx := (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ)
  set sy := (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ)
  set sz := (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)
  set ex := Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * (alphaX m ω hbar t r - lam) ^ 2)
  set ey := Complex.exp ((2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2)
  set ez := Complex.exp ((2 : ℂ)⁻¹ * betaZ m σ hbar t * (alphaZ m hbar t r + Complex.I * lam) ^ 2)
  rw [show perpPreFactor m ω σ L hbar t r * (sx * ex * (sy * ey) * (sz * ez)) =
    perpPreFactor m ω σ L hbar t r * (sx * sy * sz) * (ex * ey * ez) by ring, exp_mul3]

/-- Integrability of the magnetic propagator convolution with `psi0Init` (`(3.5)`). -/
theorem psi0_propagator_integrable (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    Integrable (fun r' : Euclid3 ↦
      magneticPropagator m ω hbar r r' t * psi0Init σ L (m * ω * R) hbar r') := by
  simpa using psi0_propagator_parametric_integrable m ω R hσ hL hhbar ht r 0

/-- Exact evaluation of the propagated zero-OAM Gaussian state `psi0Evolved` (`(3.5)`). -/
theorem psi0_propagator_integral (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    ∫ r' : Euclid3, magneticPropagator m ω hbar r r' t * psi0Init σ L (m * ω * R) hbar r' =
      psi0Evolved m ω R σ L hbar t r := by
  simpa [perpPreFactor, psi0Evolved_apply] using
    psi0_propagator_parametric_integral m ω R hσ hL hhbar ht r 0

/-- Feynman parametric differentiation formula (`(3.7)` repaired, without the stray `N`
factor). -/
theorem psi1_feynman_parametric_deriv (m ω R : ℝ) {σ L hbar t : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    ((1 / σ ^ 2 : ℝ) : ℂ) * deriv (fun lam : ℂ ↦
        ∫ r' : Euclid3,
          magneticPropagator m ω hbar r r' t *
            Complex.exp (lam * (-(r' 0 : ℂ) + Complex.I * (r' 2 : ℂ))) *
            psi0Init σ L (m * ω * R) hbar r') 0 =
      psi1Evolved m ω R σ L hbar t r := by
  let A : ℂ := perpPreFactor m ω σ L hbar t r *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ))
  let g : ℂ → ℂ := fun lam ↦
    (2 : ℂ)⁻¹ * betaX m ω σ hbar t * (alphaX m ω hbar t r - lam) ^ 2 +
      (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
      (2 : ℂ)⁻¹ * betaZ m σ hbar t * (alphaZ m hbar t r + Complex.I * lam) ^ 2
  have h_eq : (fun lam : ℂ ↦ ∫ r' : Euclid3, magneticPropagator m ω hbar r r' t *
      Complex.exp (lam * (-(r' 0 : ℂ) + Complex.I * (r' 2 : ℂ))) *
      psi0Init σ L (m * ω * R) hbar r') = fun lam : ℂ ↦ A * Complex.exp (g lam) :=
    funext (psi0_propagator_parametric_integral m ω R hσ hL hhbar ht r)
  have hdx : HasDerivAt (fun lam : ℂ ↦ (alphaX m ω hbar t r - lam) ^ 2)
      (-2 * alphaX m ω hbar t r) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_sub _).pow 2).congr_deriv (by simp)
  have hdz : HasDerivAt (fun lam : ℂ ↦ (alphaZ m hbar t r + Complex.I * lam) ^ 2)
      (2 * Complex.I * alphaZ m hbar t r) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).const_add _).pow 2).congr_deriv
      (by simp; ring)
  have hg : HasDerivAt g (vortexFactorRaw m ω σ hbar t r) 0 :=
    (((hdx.const_mul ((2 : ℂ)⁻¹ * betaX m ω σ hbar t)).add_const _).add
      (hdz.const_mul ((2 : ℂ)⁻¹ * betaZ m σ hbar t))).congr_deriv
      (by rw [vortexFactorRaw_apply]; ring)
  have hF : HasDerivAt (fun lam : ℂ ↦ A * Complex.exp (g lam))
      (vortexFactorRaw m ω σ hbar t r * psi0Evolved m ω R σ L hbar t r) 0 :=
    (((Complex.hasDerivAt_exp _).comp 0 hg).const_mul A).congr_deriv (by
      simp only [A, g, perpPreFactor, psi0Evolved_apply, sub_zero, mul_zero, add_zero]; ring)
  rw [h_eq, hF.deriv, psi1Evolved_apply]; push_cast; ring

private noncomputable def psi1FactorX (m ω R σ L hbar t : ℝ) (r : Euclid3) (i : Fin 3)
    (u : ℝ) : ℂ :=
  match i with
  | 0 => (u : ℂ) * perpFactor m ω R σ L hbar t r 0 0 u
  | 1 => perpFactor m ω R σ L hbar t r 0 1 u
  | 2 => perpFactor m ω R σ L hbar t r 0 2 u

private noncomputable def psi1FactorZ (m ω R σ L hbar t : ℝ) (r : Euclid3) (i : Fin 3)
    (u : ℝ) : ℂ :=
  match i with
  | 0 => perpFactor m ω R σ L hbar t r 0 0 u
  | 1 => perpFactor m ω R σ L hbar t r 0 1 u
  | 2 => (u : ℂ) * perpFactor m ω R σ L hbar t r 0 2 u

private theorem integrable_psi1FactorX {m ω R σ L hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (r : Euclid3) (i : Fin 3) : Integrable (psi1FactorX m ω R σ L hbar t r i) := by
  fin_cases i
  · exact integrable_mul_cexp_inv_beta (by rw [re_inv_betaX]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaY]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaZ]; positivity) _

private theorem integrable_psi1FactorZ {m ω R σ L hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (r : Euclid3) (i : Fin 3) : Integrable (psi1FactorZ m ω R σ L hbar t r i) := by
  fin_cases i
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaX]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaY]; positivity) _
  · exact integrable_mul_cexp_inv_beta (by rw [re_inv_betaZ]; positivity) _

private theorem psi1Integrand_eq_split (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) (v : Fin 3 → ℝ) :
    magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
        psi1Init σ L (m * ω * R) hbar (WithLp.toLp 2 v) =
      ((1 / (σ : ℂ) ^ 2) * perpPreFactor m ω σ L hbar t r) *
        (-(∏ i : Fin 3, psi1FactorX m ω R σ L hbar t r i (v i)) +
          Complex.I * ∏ i : Fin 3, psi1FactorZ m ω R σ L hbar t r i (v i)) := by
  rw [psi1Init_eq]; have h0 := perpIntegrand_eq_prod m ω R hσ hL hhbar ht r 0 v
  simp only [zero_mul, Complex.exp_zero, mul_one] at h0
  have hv0 : (WithLp.toLp 2 v : Euclid3) 0 = v 0 := rfl
  have hv2 : (WithLp.toLp 2 v : Euclid3) 2 = v 2 := rfl
  rw [hv0, hv2, show magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
      ((1 / (σ : ℂ) ^ 2) * (-(v 0 : ℂ) + Complex.I * (v 2 : ℂ)) *
        psi0Init σ L (m * ω * R) hbar (WithLp.toLp 2 v)) =
      (1 / (σ : ℂ) ^ 2) * (-(v 0 : ℂ) + Complex.I * (v 2 : ℂ)) *
        (magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
          psi0Init σ L (m * ω * R) hbar (WithLp.toLp 2 v)) by ring, h0]
  simp only [Fin.prod_univ_three, psi1FactorX, psi1FactorZ]; ring

/-- Integrability of the magnetic propagator convolution with `psi1Init` (`(3.8)`). -/
theorem psi1_propagator_integrable (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    Integrable (fun r' : Euclid3 ↦
      magneticPropagator m ω hbar r r' t * psi1Init σ L (m * ω * R) hbar r') := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦
    magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
      psi1Init σ L (m * ω * R) hbar (WithLp.toLp 2 v))
  rw [funext (psi1Integrand_eq_split m ω R hσ hL hhbar ht r)]
  exact (((Integrable.fintype_prod (integrable_psi1FactorX hσ hL r)).neg).add
    ((Integrable.fintype_prod (integrable_psi1FactorZ hσ hL r)).const_mul Complex.I)).const_mul _

/-- Exact evaluation of the propagated unit-OAM vortex state `psi1Evolved` (`(3.8)`). -/
theorem psi1_propagator_integral (m ω R : ℝ) {σ L hbar t : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    ∫ r' : Euclid3, magneticPropagator m ω hbar r r' t * psi1Init σ L (m * ω * R) hbar r' =
      psi1Evolved m ω R σ L hbar t r := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change ∫ v : Fin 3 → ℝ,
    magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
      psi1Init σ L (m * ω * R) hbar (WithLp.toLp 2 v) = _
  have hix : Integrable
      (fun v : Fin 3 → ℝ ↦ -∏ i : Fin 3, psi1FactorX m ω R σ L hbar t r i (v i)) :=
    (Integrable.fintype_prod (integrable_psi1FactorX (m := m) (ω := ω) (R := R) (hbar := hbar)
      (t := t) hσ hL r)).neg
  have hiz : Integrable
      (fun v : Fin 3 → ℝ ↦ Complex.I * ∏ i : Fin 3, psi1FactorZ m ω R σ L hbar t r i (v i)) :=
    (Integrable.fintype_prod (integrable_psi1FactorZ (m := m) (ω := ω) (R := R) (hbar := hbar)
      (t := t) hσ hL r)).const_mul Complex.I
  have hbx_re : 0 < (betaX m ω σ hbar t)⁻¹.re := by rw [re_inv_betaX]; positivity
  have hby_re : 0 < (betaY m ω L hbar t)⁻¹.re := by rw [re_inv_betaY]; positivity
  have hbz_re : 0 < (betaZ m σ hbar t)⁻¹.re := by rw [re_inv_betaZ]; positivity
  have hIx0 := integral_mul_cexp_inv_beta hbx_re (alphaX m ω hbar t r - 0)
  have hIz0 := integral_mul_cexp_inv_beta hbz_re (alphaZ m hbar t r + Complex.I * 0)
  have hIx := integral_cexp_inv_beta hbx_re (alphaX m ω hbar t r - 0)
  have hIy := integral_cexp_inv_beta hby_re (alphaY m ω R hbar t r)
  have hIz := integral_cexp_inv_beta hbz_re (alphaZ m hbar t r + Complex.I * 0)
  simp only [sub_zero, mul_zero, add_zero] at hIx0 hIz0 hIx hIz
  rw [funext (psi1Integrand_eq_split m ω R hσ hL hhbar ht r), integral_const_mul,
    integral_add hix hiz, integral_neg, integral_const_mul,
    integral_fintype_prod_volume_eq_prod, integral_fintype_prod_volume_eq_prod,
    Fin.prod_univ_three, Fin.prod_univ_three]
  dsimp only [psi1FactorX, psi1FactorZ, perpFactor]
  simp only [sub_zero, mul_zero, add_zero]
  rw [hIx0, hIy, hIz, hIx, hIz0, psi1Evolved_apply, vortexFactorRaw_apply, psi0Evolved_apply]
  dsimp only [perpPreFactor]
  set sx := (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ)
  set sy := (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ)
  set sz := (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ)
  set ex := Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2)
  set ey := Complex.exp ((2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2)
  set ez := Complex.exp ((2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2)
  set e0 := Complex.exp (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
    Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2))
  rw [show 1 / (σ : ℂ) ^ 2 * (propNormN m ω σ L hbar t * e0) *
      (-(betaX m ω σ hbar t * alphaX m ω hbar t r * sx * ex * (sy * ey) * (sz * ez)) +
        Complex.I * (sx * ex * (sy * ey) * (betaZ m σ hbar t * alphaZ m hbar t r * sz * ez))) =
    (-(betaX m ω σ hbar t * alphaX m ω hbar t r) +
        Complex.I * betaZ m σ hbar t * alphaZ m hbar t r) * ((σ : ℂ) ^ 2)⁻¹ *
      (propNormN m ω σ L hbar t * e0 * (sx * sy * sz) * (ex * ey * ez)) by ring, exp_mul3]

private theorem cpow_three_halves_pure_imag_ne_real (a : ℝ) (ha : a ≠ 0) (c : ℝ) :
    (((-a : ℝ) : ℂ) * Complex.I) ^ (3 / 2 : ℂ) * (c : ℂ) ≠ 1 := by
  set z : ℂ := ((-a : ℝ) : ℂ) * Complex.I
  have hz0 : z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ha)) Complex.I_ne_zero
  have hsq : z ^ (3 / 2 : ℂ) * z ^ (3 / 2 : ℂ) = z ^ 3 := by
    rw [← Complex.cpow_add _ _ hz0]; norm_num
  intro h; have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at h
  have h1 : (z ^ (3 / 2 : ℂ) * (c : ℂ)) ^ 2 = ((a ^ 3 * c ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [show (z ^ (3 / 2 : ℂ) * (c : ℂ)) ^ 2 = (z ^ (3 / 2 : ℂ) * z ^ (3 / 2 : ℂ)) * (c : ℂ) ^ 2
      by ring, hsq]
    dsimp [z]; push_cast; ring_nf; rw [Complex.I_pow_three]; ring
  rw [h, one_pow] at h1; have him := congrArg Complex.im h1
  simp only [Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero] at him
  exact mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hc0) him.symm

private theorem propNormN_ne_zero {m ω σ L hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hL : 0 < L)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    propNormN m ω σ L hbar t ≠ 0 := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  have hsin_c : Complex.sin (ω / 2 * t : ℂ) ≠ 0 := by
    rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hnorm_pos : 0 < Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2) := by positivity
  rw [propNormN_apply]
  exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_of_ne_zero (by simp [hm.ne', Real.pi_ne_zero,
      hhbar.ne', ht]) (by norm_num)) (div_ne_zero (mul_ne_zero (div_ne_zero
      (Complex.ofReal_ne_zero.mpr hω) two_ne_zero) (Complex.ofReal_ne_zero.mpr ht)) hsin_c))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnorm_pos).ne'))

private theorem propNormN_ne_one {m ω σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (ht : t ≠ 0) : propNormN m ω σ L hbar t ≠ 1 := by
  have ha : m / (2 * Real.pi * hbar * t) ≠ 0 := by positivity
  let c : ℝ := ((ω / 2 * t) / Real.sin (ω / 2 * t)) *
    (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)))⁻¹
  have hbase : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * t) =
      ((-(m / (2 * Real.pi * hbar * t)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hhbar.ne',
      Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [Complex.I_sq]; ring
  have hc : ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ = (c : ℂ) := by
    dsimp [c]
    rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    push_cast; rfl
  rw [propNormN_apply, mul_assoc, hbase, hc]
  exact cpow_three_halves_pure_imag_ne_real (m / (2 * Real.pi * hbar * t)) ha c

private theorem psi0Evolved_ne_zero {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hσ : 0 < σ) (hL : 0 < L)
    (hhbar : 0 < hbar) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    psi0Evolved m ω R σ L hbar t r ≠ 0 := by
  have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [psi0Evolved_apply]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (propNormN_ne_zero hm hσ hL hhbar ht hsin)
    (Complex.exp_ne_zero _)) (mul_ne_zero (mul_ne_zero
      (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (betaX_ne_zero m ω hσ hbar t)) (by norm_num))
      (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (betaY_ne_zero m ω hL hbar t)) (by norm_num)))
    (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (betaZ_ne_zero m hσ hbar t)) (by norm_num))))
    (Complex.exp_ne_zero _)

/-- Erratum for `(3.7)`: multiplying `∫ r', magneticPropagator * psi1Init` by an extra
`propNormN` fails to match `psi1Evolved` at `r = !₂[0, 0, 1]` for all valid parameters. -/
theorem psi1_eq_3_7_stray_N_counterexample {m : ℝ} (hm : 0 < m) (ω R : ℝ) {σ L hbar t : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (ht : t ≠ 0)
    (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    ∃ r : Euclid3,
      propNormN m ω σ L hbar t *
          (∫ r' : Euclid3,
            magneticPropagator m ω hbar r r' t * psi1Init σ L (m * ω * R) hbar r') ≠
        psi1Evolved m ω R σ L hbar t r := by
  refine ⟨!₂[0, 0, 1], ?_⟩; rw [psi1_propagator_integral m ω R hσ hL hhbar ht !₂[0, 0, 1]]
  have hpsi1_ne : psi1Evolved m ω R σ L hbar t !₂[0, 0, 1] ≠ 0 := by
    rw [psi1Evolved_apply, vortexFactorRaw_apply, show alphaX m ω hbar t !₂[0, 0, 1] = 0 by
      simp [alphaX_apply], mul_zero, neg_zero, zero_add]
    have haz : alphaZ m hbar t !₂[0, 0, 1] ≠ 0 := by
      rw [alphaZ_apply]; simp [hm.ne', hhbar.ne', ht]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (betaZ_ne_zero m hσ hbar t)) haz)
      (inv_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne'))))
      (psi0Evolved_ne_zero hm hσ hL hhbar ht hsin _)
  intro h
  have hsub : (propNormN m ω σ L hbar t - 1) * psi1Evolved m ω R σ L hbar t !₂[0, 0, 1] = 0 := by
    linear_combination h
  exact propNormN_ne_one hm hhbar ht
    (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hpsi1_ne))

/-! ### 3. Parallel Propagation and Axial OAM Conservation (`(3.14)`–`(3.16)`) -/

private noncomputable def alphaZParallel (m p hbar t : ℝ) (r : Euclid3) : ℂ :=
  -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) * ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)))

private noncomputable def paraFactor (m ω σ L p hbar t : ℝ) (r : Euclid3) (i : Fin 3)
    (u : ℝ) : ℂ :=
  match i with
  | 0 => Complex.exp
      (-(2 * betaX m ω σ hbar t)⁻¹ * (u : ℂ) ^ 2 + alphaX m ω hbar t r * (u : ℂ))
  | 1 => Complex.exp
      (-(2 * betaX m ω σ hbar t)⁻¹ * (u : ℂ) ^ 2 + alphaY m ω 0 hbar t r * (u : ℂ))
  | 2 => Complex.exp
      (-(2 * betaZParallel m L hbar t)⁻¹ * (u : ℂ) ^ 2 + alphaZParallel m p hbar t r * (u : ℂ))

private theorem paraIntegrand_eq_prod {m : ℝ} (hm : 0 < m) (ω : ℝ) {σ L : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (p : ℝ) {hbar t : ℝ} (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3)
    (v : Fin 3 → ℝ) :
    magneticPropagator m ω hbar r (WithLp.toLp 2 v) t *
        psi0ParallelInit σ L p hbar (WithLp.toLp 2 v) =
      perpPreFactor m ω σ L hbar t r * ∏ i : Fin 3, paraFactor m ω σ L p hbar t r i (v i) := by
  rw [magneticPropagator_apply, psi0ParallelInit_apply, perpPreFactor, Fin.prod_univ_three]
  dsimp only [paraFactor, alphaZParallel]
  have hexp :
      (Complex.I / (2 * (hbar : ℂ))) *
          ((m * (r 2 - v 2) ^ 2 / t +
            (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
              ((r 0 - v 0) ^ 2 + (r 1 - v 1) ^ 2) +
            m * ω * (r 0 * v 1 - r 1 * v 0) : ℝ) : ℂ) +
          (-(((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
            (v 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
            Complex.I / (hbar : ℂ) * (p : ℂ) * (v 2 : ℂ)) =
        (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
          Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
            ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
            ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) +
          (-(2 * betaX m ω σ hbar t)⁻¹ * (v 0 : ℂ) ^ 2 + alphaX m ω hbar t r * (v 0 : ℂ)) +
          (-(2 * betaX m ω σ hbar t)⁻¹ * (v 1 : ℂ) ^ 2 + alphaY m ω 0 hbar t r * (v 1 : ℂ)) +
          (-(2 * betaZParallel m L hbar t)⁻¹ * (v 2 : ℂ) ^ 2 +
            -(Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) *
              ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ))) * (v 2 : ℂ)) := by
    rw [alphaX_apply, alphaY_apply, betaX_apply, betaZParallel_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hσ.ne',
      Complex.ofReal_ne_zero.mpr hL.ne', Complex.ofReal_ne_zero.mpr hhbar.ne',
      Complex.ofReal_ne_zero.mpr ht]
    ring
  set eK := Complex.exp ((Complex.I / (2 * (hbar : ℂ))) *
    ((m * (r 2 - v 2) ^ 2 / t + (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
      ((r 0 - v 0) ^ 2 + (r 1 - v 1) ^ 2) + m * ω * (r 0 * v 1 - r 1 * v 0) : ℝ) : ℂ))
  set eI := Complex.exp (-(((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
    (v 2 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) + Complex.I / (hbar : ℂ) * (p : ℂ) * (v 2 : ℂ))
  rw [show ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) * eK *
        ((Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ * eI) =
      propNormN m ω σ L hbar t * (eK * eI) by rw [propNormN_apply]; ring,
    ← Complex.exp_add, hexp, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc (propNormN m ω σ L hbar t), ← Complex.exp_add]; congr 2; ring

private theorem integrable_paraFactor {m ω σ L p hbar t : ℝ} (hσ : 0 < σ) (hL : 0 < L)
    (r : Euclid3) (i : Fin 3) : Integrable (paraFactor m ω σ L p hbar t r i) := by
  fin_cases i
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaX]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [re_inv_betaX]; positivity) _
  · exact integrable_cexp_inv_beta (by rw [betaZParallel_eq_betaZ, re_inv_betaZ]; positivity) _

/-- Integrability of the magnetic propagator convolution with `psi0ParallelInit` (`(3.14)`). -/
theorem psi0Parallel_propagator_integrable {m : ℝ} (hm : 0 < m) (ω : ℝ) {σ L : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (p : ℝ) {hbar t : ℝ} (hhbar : 0 < hbar) (ht : t ≠ 0) (r : Euclid3) :
    Integrable (fun r' : Euclid3 ↦
      magneticPropagator m ω hbar r r' t * psi0ParallelInit σ L p hbar r') :=
  integrable_euclid3_prod (paraIntegrand_eq_prod hm ω hσ hL p hhbar ht r)
    (integrable_paraFactor hσ hL r)

/-- Exact evaluation of the propagated parallel Gaussian state `psi0ParallelEvolved` (`(3.14)`
repaired with the `1/2` factor and `⁻¹` on `betaZParallel`). -/
theorem psi0Parallel_propagator_integral {m : ℝ} (hm : 0 < m) (ω : ℝ) {σ L : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (p : ℝ) {hbar t : ℝ} (hhbar : 0 < hbar) (ht : t ≠ 0)
    (hsin : Real.sin (ω / 2 * t) ≠ 0) (r : Euclid3) :
    ∫ r' : Euclid3, magneticPropagator m ω hbar r r' t * psi0ParallelInit σ L p hbar r' =
      psi0ParallelEvolved m ω σ L p hbar t r := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [integral_euclid3_prod (paraIntegrand_eq_prod hm ω hσ hL p hhbar ht r), Fin.prod_univ_three]
  dsimp only [paraFactor]
  rw [integral_cexp_inv_beta (by rw [re_inv_betaX]; positivity),
    integral_cexp_inv_beta (by rw [re_inv_betaX]; positivity),
    integral_cexp_inv_beta (by rw [betaZParallel_eq_betaZ, re_inv_betaZ]; positivity),
    psi0ParallelEvolved_apply]
  dsimp only [perpPreFactor]
  have hxy : alphaX m ω hbar t r ^ 2 + alphaY m ω 0 hbar t r ^ 2 =
      -(((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2 *
        ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) := by
    set C : ℂ := (Real.cos (ω / 2 * t) : ℂ); set S : ℂ := (Real.sin (ω / 2 * t) : ℂ)
    have hS0 : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have htrig : C ^ 2 + S ^ 2 = 1 := by
      dsimp [C, S]; exact_mod_cast Real.cos_sq_add_sin_sq (ω / 2 * t)
    set K : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * S)
    have hax : alphaX m ω hbar t r = -K * (C * (r 0 : ℂ) + S * (r 1 : ℂ)) := by
      rw [alphaX_apply]
      change -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (C / S) * (r 0 : ℂ)) -
        Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 1 : ℂ) = _
      dsimp [K]; field_simp [hhbarC, hS0]; ring
    have hay : alphaY m ω 0 hbar t r = -K * (C * (r 1 : ℂ) - S * (r 0 : ℂ)) := by
      rw [alphaY_apply]; simp only [Complex.ofReal_zero, mul_zero, zero_div, add_zero]
      change -(Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (C / S) * (r 1 : ℂ)) +
        Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ)) * (r 0 : ℂ) = _
      dsimp [K]; field_simp [hhbarC, hS0]; ring
    have hK2 : K ^ 2 = -((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * S)) ^ 2 := by
      dsimp [K]; ring_nf; rw [Complex.I_sq]; ring
    rw [hax, hay, show (-K * (C * (r 0 : ℂ) + S * (r 1 : ℂ))) ^ 2 +
        (-K * (C * (r 1 : ℂ) - S * (r 0 : ℂ))) ^ 2 =
      K ^ 2 * ((C ^ 2 + S ^ 2) * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) by ring, htrig, hK2]; ring
  have hz : alphaZParallel m p hbar t r ^ 2 =
      -(((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
        ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2) := by
    dsimp only [alphaZParallel]; field_simp [hmC, hhbarC, htC]; ring_nf; rw [Complex.I_sq]; ring
  have hexp :
      Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
          Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
            ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
            ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) +
          ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
            (2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaY m ω 0 hbar t r ^ 2 +
            (2 : ℂ)⁻¹ * betaZParallel m L hbar t * alphaZParallel m p hbar t r ^ 2) =
        (Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
            ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
          (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
            ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2) *
          ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) -
          (2 : ℂ)⁻¹ * betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
            ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 +
          Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 := by
    rw [show (2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
        (2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaY m ω 0 hbar t r ^ 2 =
        (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
          (alphaX m ω hbar t r ^ 2 + alphaY m ω 0 hbar t r ^ 2) by ring, hxy, hz]; ring
  set sx := (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ)
  set sz := (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ)
  set e0 := Complex.exp (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
    Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2))
  set ex := Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2)
  set ey := Complex.exp ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaY m ω 0 hbar t r ^ 2)
  set ez := Complex.exp ((2 : ℂ)⁻¹ * betaZParallel m L hbar t * alphaZParallel m p hbar t r ^ 2)
  rw [show propNormN m ω σ L hbar t * e0 * (sx * ex * (sx * ey) * (sz * ez)) =
    propNormN m ω σ L hbar t * (sx * sx * sz) * (e0 * (ex * ey * ez)) by ring,
    exp_mul3, ← Complex.exp_add, hexp]

/-- Erratum for `(3.14)`: omitting the `1/2` factor on
`betaZParallel * (m / (hbar * t))^2 * (z - p / m * t)^2` fails to match the propagator integral
at `r = !₂[0, 0, p / m * t + 1]` for all valid parameters. -/
theorem psi0Parallel_eq_3_14_missing_half_counterexample {m : ℝ} (hm : 0 < m) (ω : ℝ) {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (p : ℝ) {hbar t : ℝ} (hhbar : 0 < hbar) (ht : t ≠ 0)
    (hsin : Real.sin (ω / 2 * t) ≠ 0) :
    ∃ r : Euclid3,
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
            betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
              ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 +
            Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2) ≠
        ∫ r' : Euclid3, magneticPropagator m ω hbar r r' t * psi0ParallelInit σ L p hbar r' := by
  let r0 : Euclid3 := !₂[0, 0, p / m * t + 1]; refine ⟨r0, ?_⟩
  rw [psi0Parallel_propagator_integral hm ω hσ hL p hhbar ht hsin r0, psi0ParallelEvolved_apply]
  have hpi2 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpre : propNormN m ω σ L hbar t *
      ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
        (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (propNormN_ne_zero hm hσ hL hhbar ht hsin) (mul_ne_zero (mul_ne_zero
      (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (betaX_ne_zero m ω hσ hbar t)) (by norm_num))
      (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (betaX_ne_zero m ω hσ hbar t)) (by norm_num)))
      (cpow_ne_zero_of_ne_zero (mul_ne_zero hpi2 (by
        rw [betaZParallel_eq_betaZ]; exact betaZ_ne_zero m hL hbar t)) (by norm_num)))
  let W : ℂ := betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
    ((r0 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2
  have hW_pos : 0 < W.re := by
    have hr2 : (r0 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ) = 1 := by
      simp only [r0, Matrix.cons_val]; push_cast; ring
    have hre : W.re = (betaZParallel m L hbar t).re * (m / (hbar * t)) ^ 2 := by
      dsimp [W]
      rw [hr2, one_pow, mul_one, show ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 =
        (((m / (hbar * t)) ^ 2 : ℝ) : ℂ) by push_cast; rfl, mul_comm, Complex.re_ofReal_mul]
      ring
    rw [hre]; exact mul_pos (re_betaZParallel_pos m hL hbar t)
      (sq_pos_iff.mpr (div_ne_zero hm.ne' (mul_ne_zero hhbar.ne' ht)))
  intro hEq; have hexp_eq := mul_left_cancel₀ hpre hEq
  set A0 := (Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
        ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
      (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
        ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2) *
      ((r0 0 : ℂ) ^ 2 + (r0 1 : ℂ) ^ 2)
  set C0 := Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r0 2 : ℂ) ^ 2
  have h1 : Complex.exp (A0 - W + C0) * Complex.exp ((2 : ℂ)⁻¹ * W) =
      Complex.exp (A0 - W + C0) := by
    rw [← Complex.exp_add, show A0 - W + C0 + (2 : ℂ)⁻¹ * W = A0 - (2 : ℂ)⁻¹ * W + C0 by ring,
      show (2 : ℂ)⁻¹ * W = (2 : ℂ)⁻¹ * betaZParallel m L hbar t *
        ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2 *
        ((r0 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 by dsimp [W]; ring]
    dsimp [W]; exact hexp_eq.symm
  have hdiff : Complex.exp ((2 : ℂ)⁻¹ * W) = 1 :=
    mul_left_cancel₀ (Complex.exp_ne_zero (A0 - W + C0)) (by rw [mul_one]; exact h1)
  have hnorm : ‖Complex.exp ((2 : ℂ)⁻¹ * W)‖ = 1 := by rw [hdiff, norm_one]
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at hnorm
  have hre : ((2 : ℂ)⁻¹ * W).re = (1 / 2 : ℝ) * W.re := by
    rw [show (2 : ℂ)⁻¹ * W = ((1 / 2 : ℝ) : ℂ) * W by push_cast; ring, Complex.re_ofReal_mul]
  linarith

private noncomputable def coordC' (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)

private theorem coordC'_apply (i : Fin 3) (r : Euclid3) : coordC' i r = (r i : ℂ) := rfl

private theorem euclid3_single_apply (j i : Fin 3) :
    (EuclideanSpace.single j (1 : ℝ) : Euclid3) i = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> simp

private theorem hasFDerivAt_coordC_sq (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ (y i : ℂ) ^ 2) ((2 * (r i : ℂ)) • coordC' i) r := by
  simpa [coordC'_apply] using (coordC' i).hasFDerivAt (x := r) |>.pow 2

/-- The evolved parallel Gaussian `psi0ParallelEvolved` has zero axial OAM `L_z ψ = 0`. -/
theorem angMomZ_psi0ParallelEvolved (m ω σ L p hbar t : ℝ) (r : Euclid3) :
    angMomZ hbar (psi0ParallelEvolved m ω σ L p hbar t) r = 0 := by
  let A0 : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) -
    (2 : ℂ)⁻¹ * betaX m ω σ hbar t *
      ((m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ) * (Real.sin (ω / 2 * t) : ℂ))) ^ 2
  let Bz : ℂ := -((2 : ℂ)⁻¹ * betaZParallel m L hbar t * ((m : ℂ) / ((hbar : ℂ) * (t : ℂ))) ^ 2)
  let Cz : ℂ := Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ))
  let N0 : ℂ := propNormN m ω σ L hbar t *
    ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
      (2 * Real.pi * betaZParallel m L hbar t) ^ (1 / 2 : ℂ))
  let q : Euclid3 → ℂ := fun y ↦ A0 * ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) +
    Bz * ((y 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2 + Cz * (y 2 : ℂ) ^ 2
  have h2a : HasFDerivAt (fun y : Euclid3 ↦ ((y 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ)) ^ 2)
      ((2 * ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ))) • coordC' 2) r := by
    simpa [coordC'_apply] using ((coordC' 2).hasFDerivAt (x := r) |>.sub_const _).pow 2
  let q' : Euclid3 →L[ℝ] ℂ := A0 • ((2 * (r 0 : ℂ)) • coordC' 0 + (2 * (r 1 : ℂ)) • coordC' 1) +
    Bz • ((2 * ((r 2 : ℂ) - (p : ℂ) / (m : ℂ) * (t : ℂ))) • coordC' 2) +
    Cz • ((2 * (r 2 : ℂ)) • coordC' 2)
  have hq : HasFDerivAt q q' r :=
    ((((hasFDerivAt_coordC_sq 0 r).add (hasFDerivAt_coordC_sq 1 r)).const_mul A0).add
      (h2a.const_mul Bz)).add ((hasFDerivAt_coordC_sq 2 r).const_mul Cz)
  have hpsi : HasFDerivAt (psi0ParallelEvolved m ω σ L p hbar t)
      (N0 • (Complex.exp (q r) • q')) r := by
    refine (((Complex.hasDerivAt_exp (q r)).comp_hasFDerivAt r hq).const_mul
      N0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [psi0ParallelEvolved_apply]; dsimp [N0, q, A0, Bz, Cz]; ring_nf
  rw [angMomZ_apply, hpsi.fderiv]; refine mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  simp only [smul_apply, smul_eq_mul, q', add_apply, coordC'_apply, euclid3_single_apply]
  norm_num; ring

/-- Covariant spatial derivative `(ħ ∂_i - i s e A_i) f r` for a vector potential `A`. -/
noncomputable def covariantDeriv (s e : ℝ) (A : Euclid3 → Euclid3) (hbar : ℝ) (i : Fin 3)
    (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  (hbar : ℂ) * fderiv ℝ f r (EuclideanSpace.single i 1) -
    Complex.I * ((s * e : ℝ) : ℂ) * ((A r i : ℝ) : ℂ) * f r

/-- Unapplied definition of `covariantDeriv`. -/
theorem covariantDeriv_def (s e : ℝ) (A : Euclid3 → Euclid3) (hbar : ℝ) (i : Fin 3) :
    covariantDeriv s e A hbar i = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      (hbar : ℂ) * fderiv ℝ f r (EuclideanSpace.single i 1) -
        Complex.I * ((s * e : ℝ) : ℂ) * ((A r i : ℝ) : ℂ) * f r := (rfl)

/-- Evaluation formula for `covariantDeriv`. -/
@[simp]
theorem covariantDeriv_apply (s e : ℝ) (A : Euclid3 → Euclid3) (hbar : ℝ) (i : Fin 3)
    (f : Euclid3 → ℂ) (r : Euclid3) :
    covariantDeriv s e A hbar i f r =
      (hbar : ℂ) * fderiv ℝ f r (EuclideanSpace.single i 1) -
        Complex.I * ((s * e : ℝ) : ℂ) * ((A r i : ℝ) : ℂ) * f r := (rfl)

/-- Expanded symmetric-gauge magnetic Hamiltonian
`-(ħ²/(2m)) Δ - s (e B / (2m)) L_z + s² (e² B² / (8m)) (x² + y²)`, matching `(P - s e A)² / (2m)`
with `P = -i ħ ∇` and `A = symmGauge3 B`. -/
noncomputable def magneticHamiltonian (s m e B hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  -(hbar ^ 2 / (2 * m) : ℂ) * Δ f r -
    (s * (e * B / (2 * m)) : ℂ) * angMomZ hbar f r +
    (s ^ 2 * (e ^ 2 * B ^ 2 / (8 * m)) * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * f r

/-- Unapplied definition of `magneticHamiltonian`. -/
theorem magneticHamiltonian_def (s m e B hbar : ℝ) :
    magneticHamiltonian s m e B hbar = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      -(hbar ^ 2 / (2 * m) : ℂ) * Δ f r -
        (s * (e * B / (2 * m)) : ℂ) * angMomZ hbar f r +
        (s ^ 2 * (e ^ 2 * B ^ 2 / (8 * m)) * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * f r := (rfl)

/-- Evaluation formula for `magneticHamiltonian`. -/
@[simp]
theorem magneticHamiltonian_apply (s m e B hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) :
    magneticHamiltonian s m e B hbar f r =
      -(hbar ^ 2 / (2 * m) : ℂ) * Δ f r -
        (s * (e * B / (2 * m)) : ℂ) * angMomZ hbar f r +
        (s ^ 2 * (e ^ 2 * B ^ 2 / (8 * m)) * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * f r := (rfl)

private noncomputable def symmGaugeCoordC (B : ℝ) (i : Fin 3) : Euclid3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![-(B / 2) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1,
          (B / 2) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0, 0])))

private theorem symmGaugeCoordC_apply (B : ℝ) (i : Fin 3) (r : Euclid3) :
    symmGaugeCoordC B i r = ((symmGauge3 B r i : ℝ) : ℂ) := by
  fin_cases i <;> simp [symmGaugeCoordC, symmGauge3_apply]

private theorem hasFDerivAt_symmGaugeCoordC (B : ℝ) (i : Fin 3) (r : Euclid3) :
    HasFDerivAt (fun y : Euclid3 ↦ ((symmGauge3 B y i : ℝ) : ℂ)) (symmGaugeCoordC B i) r := by
  simpa only [funext (symmGaugeCoordC_apply B i)] using (symmGaugeCoordC B i).hasFDerivAt

private theorem hasFDerivAt_fderiv_single {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 2 f r) (v : Euclid3) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) r).flip v) r :=
  (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp r
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

private theorem contDiffAt_fderiv_single {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 3 f r) (v : Euclid3) :
    ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ f y v) r := by
  change ContDiffAt ℝ 2 ((ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ f) r
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp r
    (hf.fderiv_right (m := 2) (by norm_num))

/-- Identity between `magneticHamiltonian` and the symmetric-gauge covariant-momentum square
`-(1 / (2m)) ∑ᵢ (ħ ∂_i - i s e A_i)²` for `C²` wavefunctions. -/
theorem magneticHamiltonian_eq_covariantMomentumSq {s m e B hbar : ℝ} (hm : m ≠ 0)
    {f : Euclid3 → ℂ} {r : Euclid3} (hf : ContDiffAt ℝ 2 f r) :
    -(1 / (2 * m) : ℂ) * ∑ i : Fin 3,
        covariantDeriv s e (symmGauge3 B) hbar i
          (covariantDeriv s e (symmGauge3 B) hbar i f) r =
      magneticHamiltonian s m e B hbar f r := by
  have hf_diff : DifferentiableAt ℝ f r := hf.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) r :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcov2 : ∀ i : Fin 3,
      covariantDeriv s e (symmGauge3 B) hbar i
          (covariantDeriv s e (symmGauge3 B) hbar i f) r =
        (hbar : ℂ) ^ 2 * fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) r
            (EuclideanSpace.single i 1) -
          Complex.I * (hbar : ℂ) * ((s * e : ℝ) : ℂ) *
            (symmGaugeCoordC B i (EuclideanSpace.single i 1) * f r +
              2 * ((symmGauge3 B r i : ℝ) : ℂ) * fderiv ℝ f r (EuclideanSpace.single i 1)) -
          ((s * e : ℝ) : ℂ) ^ 2 * ((symmGauge3 B r i : ℝ) : ℂ) ^ 2 * f r := by
    intro i
    have hD := (hasFDerivAt_fderiv_single hf (EuclideanSpace.single i 1)).const_mul (hbar : ℂ)
    have hA := ((hasFDerivAt_symmGaugeCoordC B i r).fun_mul hf_diff.hasFDerivAt).const_mul
      (Complex.I * ((s * e : ℝ) : ℂ))
    have htot : HasFDerivAt (covariantDeriv s e (symmGauge3 B) hbar i f)
        ((hbar : ℂ) • (fderiv ℝ (fderiv ℝ f) r).flip (EuclideanSpace.single i 1) -
          (Complex.I * ((s * e : ℝ) : ℂ)) •
            (((symmGauge3 B r i : ℝ) : ℂ) • fderiv ℝ f r + f r • symmGaugeCoordC B i)) r :=
      (hD.sub hA).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp only [Pi.sub_apply, covariantDeriv_apply]; ring)
    rw [covariantDeriv_apply, covariantDeriv_apply, htot.fderiv,
      (hasFDerivAt_fderiv_single hf (EuclideanSpace.single i 1)).fderiv]
    simp only [sub_apply, smul_apply, add_apply, symmGaugeCoordC_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  have hs : ∀ i : Fin 3, symmGaugeCoordC B i (EuclideanSpace.single i 1) = 0 := fun i ↦ by
    fin_cases i <;> simp [symmGaugeCoordC_apply, symmGauge3_apply]
  rw [Fin.sum_univ_three, hcov2 0, hcov2 1, hcov2 2, hs 0, hs 1, hs 2, symmGauge3_apply,
    magneticHamiltonian_apply, show Δ f r = ∑ i : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ f y
      (EuclideanSpace.single i 1)) r (EuclideanSpace.single i 1) by
      simpa [EuclideanSpace.basisFun_apply] using
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hf'_diff,
    Fin.sum_univ_three, angMomZ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm]; ring

/-- At `s = -1` and `e * B = m * ω`, `magneticHamiltonian` equals the symmetric-gauge Schrödinger
operator satisfied by `magneticPropagator` in `MagneticPropagator.lean`. -/
theorem magneticHamiltonian_neg_one_eq_schrodinger {m e B ω : ℝ} (hm : m ≠ 0)
    (hω : e * B = m * ω) (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) :
    magneticHamiltonian (-1) m e B hbar f r =
      -(hbar ^ 2 / (2 * m) : ℂ) * Δ f r +
        (ω / 2 : ℂ) * angMomZ hbar f r +
        (1 / 8 * m * ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * f r := by
  have hωC : (e : ℂ) * B = m * ω := by exact_mod_cast hω
  have heB2 : (e : ℂ) ^ 2 * B ^ 2 = m ^ 2 * ω ^ 2 := by
    linear_combination ((e : ℂ) * B + m * ω) * hωC
  rw [magneticHamiltonian_apply]; push_cast; rw [hωC, heB2]
  field_simp [Complex.ofReal_ne_zero.mpr hm]; ring

private noncomputable def traceStd3 : (Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ∑ i : Fin 3,
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).comp
      (ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℂ) (EuclideanSpace.single i 1))

private theorem laplacian_eq_traceStd3 (f : Euclid3 → ℂ) (r : Euclid3) :
    Δ f r = traceStd3 (fderiv ℝ (fderiv ℝ f) r) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [traceStd3, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem fderiv_laplacian_apply {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 3 f r) (v : Euclid3) :
    fderiv ℝ (Δ f) r v = Δ (fun y ↦ fderiv ℝ f y v) r := by
  have hf_ev2 : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 f y :=
    (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) r := hf.fderiv_right (m := 2) (by norm_num)
  have hH_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) r :=
    (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let evalJ (j : Fin 3) : (Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℂ) (EuclideanSpace.single j 1))
  have hDj (j : Fin 3) := (evalJ j).hasFDerivAt.comp r hH_diff.hasFDerivAt
  have hΔ_deriv : fderiv ℝ (Δ f) r v = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r v
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    rw [((((hDj 0).add (hDj 1)).add (hDj 2)).congr_of_eventuallyEq
      (show Δ f =ᶠ[𝓝 r] _ from Filter.Eventually.of_forall fun y ↦ by
        simp [laplacian_eq_traceStd3, traceStd3, evalJ, Fin.sum_univ_three, add_assoc])).fderiv]
    simp [evalJ, Fin.sum_univ_three, add_assoc]
  let g : Euclid3 → ℂ := fun y ↦ fderiv ℝ f y v
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) r := ((contDiffAt_fderiv_single hf v).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hΔ_deriv, show Δ g r = ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ g y
        (EuclideanSpace.single j 1)) r (EuclideanSpace.single j 1) by
    simpa [EuclideanSpace.basisFun_apply] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hg'_diff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let evalJV : (Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℝ ℂ v).comp
      (ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℂ) (EuclideanSpace.single j 1))
  let evalVJ : (Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (Euclid3 →L[ℝ] ℂ) v)
  have hev_term : (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) =ᶠ[𝓝 r]
      evalJV ∘ fderiv ℝ (fderiv ℝ f) := hf_ev2.mono fun y hy ↦ by
    have hy1 := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ v) ∘ fderiv ℝ f) y)
      (EuclideanSpace.single j 1) = _
    rw [((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp y hy1.hasFDerivAt).fderiv]; rfl
  have hg_term : fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) r
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) v := by
    rw [((evalJV.hasFDerivAt.comp r hH_diff.hasFDerivAt).congr_of_eventuallyEq hev_term).fderiv]
    simp [evalJV]
  have hsymm1 :
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r v (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r (EuclideanSpace.single j 1) v
          (EuclideanSpace.single j 1) :=
    congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
      ((hf1.isSymmSndFDerivAt (by simp)).eq v (EuclideanSpace.single j 1))
  have hev_sym : (evalVJ ∘ fderiv ℝ (fderiv ℝ f)) =ᶠ[𝓝 r] (evalJV ∘ fderiv ℝ (fderiv ℝ f)) :=
    hf_ev2.mono fun _ hy ↦ (hy.isSymmSndFDerivAt (by simp)).eq v (EuclideanSpace.single j 1)
  have hsymm2 :
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r (EuclideanSpace.single j 1) v
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) r (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) v := by
    simpa [evalVJ, evalJV] using
      congrArg (fun M : Euclid3 →L[ℝ] ℂ ↦ M (EuclideanSpace.single j 1))
        ((evalVJ.hasFDerivAt.comp r hH_diff.hasFDerivAt).unique
          ((evalJV.hasFDerivAt.comp r hH_diff.hasFDerivAt).congr_of_eventuallyEq hev_sym))
  rw [hg_term, hsymm1, hsymm2]

private theorem laplacian_coordC_mul {g : Euclid3 → ℂ} {r : Euclid3} (hg : ContDiffAt ℝ 2 g r)
    (i : Fin 3) :
    Δ (fun y ↦ (y i : ℂ) * g y) r =
      (r i : ℂ) * Δ g r + 2 * fderiv ℝ g r (EuclideanSpace.single i 1) := by
  have hg_ev1 : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ g y :=
    ((hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt one_ne_zero
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) r :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp'_diff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (y i : ℂ) * g y)) r :=
    (((coordC' i).contDiff.contDiffAt.mul hg).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hp'_diff,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hg'_diff]
  simp only [EuclideanSpace.basisFun_apply]
  have hterm : ∀ j : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (z i : ℂ) * g z) y (EuclideanSpace.single j 1)) r
          (EuclideanSpace.single j 1) =
        (r i : ℂ) * fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j 1)) r
            (EuclideanSpace.single j 1) +
          2 * coordC' i (EuclideanSpace.single j 1) *
            fderiv ℝ g r (EuclideanSpace.single j 1) := by
    intro j
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ (z i : ℂ) * g z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 r]
        fun y ↦ (y i : ℂ) * fderiv ℝ g y (EuclideanSpace.single j 1) +
          coordC' i (EuclideanSpace.single j 1) * g y := by
      filter_upwards [hg_ev1] with y hy
      have hprod_y : HasFDerivAt (fun z : Euclid3 ↦ (z i : ℂ) * g z)
          ((y i : ℂ) • fderiv ℝ g y + g y • coordC' i) y :=
        ((coordC' i).hasFDerivAt (x := y) |>.fun_mul hy.hasFDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hprod_y.fderiv]; simp [coordC'_apply, smul_eq_mul]; ring
    have hD1 := ((coordC' i).hasFDerivAt (x := r)).fun_mul
      (hasFDerivAt_fderiv_single hg (EuclideanSpace.single j 1))
    have hD2 := (hg.differentiableAt (by norm_num)).hasFDerivAt.const_mul
      (coordC' i (EuclideanSpace.single j 1))
    rw [((hD1.add hD2).congr_of_eventuallyEq hev).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, coordC'_apply, ContinuousLinearMap.flip_apply]
    rw [(hasFDerivAt_fderiv_single hg (EuclideanSpace.single j 1)).fderiv,
      ContinuousLinearMap.flip_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ j : Fin 3, 2 * coordC' i (EuclideanSpace.single j 1) *
      fderiv ℝ g r (EuclideanSpace.single j 1) = 2 * fderiv ℝ g r (EuclideanSpace.single i 1) by
    rw [Fin.sum_univ_three]; fin_cases i <;> simp [coordC'_apply]]

private theorem angMomZ_linear_comb (hbar : ℝ) {f1 f2 f3 : Euclid3 → ℂ} (c1 c2 c3 : ℂ)
    {r : Euclid3} (h1 : DifferentiableAt ℝ f1 r) (h2 : DifferentiableAt ℝ f2 r)
    (h3 : DifferentiableAt ℝ f3 r) :
    angMomZ hbar (fun y ↦ c1 * f1 y + c2 * f2 y + c3 * f3 y) r =
      c1 * angMomZ hbar f1 r + c2 * angMomZ hbar f2 r + c3 * angMomZ hbar f3 r := by
  have hD : HasFDerivAt (fun y ↦ c1 * f1 y + c2 * f2 y + c3 * f3 y)
      (c1 • fderiv ℝ f1 r + c2 • fderiv ℝ f2 r + c3 • fderiv ℝ f3 r) r :=
    (((h1.hasFDerivAt.const_mul c1).add (h2.hasFDerivAt.const_mul c2)).add
      (h3.hasFDerivAt.const_mul c3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [angMomZ_apply, angMomZ_apply, angMomZ_apply, angMomZ_apply, hD.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private theorem commutator_angMomZ_laplacian (hbar : ℝ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 3 f r) : angMomZ hbar (Δ f) r - Δ (angMomZ hbar f) r = 0 := by
  have hg0 := contDiffAt_fderiv_single hf (EuclideanSpace.single 0 1)
  have hg1 := contDiffAt_fderiv_single hf (EuclideanSpace.single 1 1)
  let t1 : Euclid3 → ℂ := fun y ↦ (y 0 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 1 1)
  let t2 : Euclid3 → ℂ := fun y ↦ (y 1 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 0 1)
  have ht1 : ContDiffAt ℝ 2 t1 r := (coordC' 0).contDiff.contDiffAt.mul hg1
  have ht2 : ContDiffAt ℝ 2 t2 r := (coordC' 1).contDiff.contDiffAt.mul hg0
  have hLap_lin : Δ (angMomZ hbar f) r = (-Complex.I * hbar) * (Δ t1 r - Δ t2 r) := by
    rw [show angMomZ hbar f = (-Complex.I * (hbar : ℂ)) • (fun y ↦ t1 y - t2 y) from by
        ext y; simp [angMomZ_apply, t1, t2, smul_eq_mul],
      InnerProductSpace.laplacian_smul (-Complex.I * (hbar : ℂ)) (ht1.sub ht2),
      show (fun x ↦ t1 x - t2 x) = t1 - t2 from rfl, ht1.laplacian_sub ht2, smul_eq_mul]
  have hsymm : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) r
        (EuclideanSpace.single 0 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) r
        (EuclideanSpace.single 1 1) := by
    have hs := ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)).eq
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [(hasFDerivAt_fderiv_single (hf.of_le (by norm_num)) (EuclideanSpace.single 1 1)).fderiv,
      (hasFDerivAt_fderiv_single (hf.of_le (by norm_num)) (EuclideanSpace.single 0 1)).fderiv]
    simpa using hs
  rw [angMomZ_apply, fderiv_laplacian_apply hf, fderiv_laplacian_apply hf, hLap_lin,
    show Δ t1 r = _ from laplacian_coordC_mul hg1 0,
    show Δ t2 r = _ from laplacian_coordC_mul hg0 1, hsymm]; ring

private theorem commutator_angMomZ_radSq (hbar : ℝ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) :
    angMomZ hbar (fun y ↦ ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) * f y) r -
      ((r 0 ^ 2 + r 1 ^ 2 : ℝ) : ℂ) * angMomZ hbar f r = 0 := by
  have hrad : HasFDerivAt (fun y : Euclid3 ↦ ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ))
      ((2 * (r 0 : ℂ)) • coordC' 0 + (2 * (r 1 : ℂ)) • coordC' 1) r :=
    ((hasFDerivAt_coordC_sq 0 r).add (hasFDerivAt_coordC_sq 1 r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  rw [angMomZ_apply, angMomZ_apply, (hrad.fun_mul hf.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, coordC'_apply, smul_eq_mul, euclid3_single_apply]
  norm_num; ring

/-- Axial OAM conservation `[L_z, H] ψ = 0` (`(3.16)`) for `C³` wavefunctions `ψ` under
`magneticHamiltonian`. -/
theorem commutator_angMomZ_magneticHamiltonian (s m e B hbar : ℝ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : ContDiffAt ℝ 3 f r) :
    angMomZ hbar (magneticHamiltonian s m e B hbar f) r -
      magneticHamiltonian s m e B hbar (angMomZ hbar f) r = 0 := by
  have hΔ_diff : DifferentiableAt ℝ (Δ f) r := by
    rw [show Δ f = traceStd3 ∘ fderiv ℝ (fderiv ℝ f) from funext (laplacian_eq_traceStd3 f)]
    exact (traceStd3.contDiff.contDiffAt.comp r ((hf.fderiv_right (m := 2)
      (by norm_num)).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hang_diff : DifferentiableAt ℝ (angMomZ hbar f) r := by
    rw [show angMomZ hbar f = fun y ↦ (-Complex.I * hbar) *
        ((y 0 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 1 1) -
          (y 1 : ℂ) * fderiv ℝ f y (EuclideanSpace.single 0 1)) from by ext y; simp]
    exact (contDiffAt_const.mul (((coordC' 0).contDiff.contDiffAt.mul
      (contDiffAt_fderiv_single hf (EuclideanSpace.single 1 1))).sub
        ((coordC' 1).contDiff.contDiffAt.mul
          (contDiffAt_fderiv_single hf (EuclideanSpace.single 0 1))))).differentiableAt
      (by norm_num)
  have hrad_diff : DifferentiableAt ℝ (fun y ↦ ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) * f y) r := by
    rw [show (fun y : Euclid3 ↦ ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) * f y) =
        fun y ↦ (coordC' 0 y ^ 2 + coordC' 1 y ^ 2) * f y from by ext y; simp [coordC'_apply]]
    exact ((((coordC' 0).contDiff.contDiffAt.pow 2).add
      ((coordC' 1).contDiff.contDiffAt.pow 2)).differentiableAt one_ne_zero).mul
        (hf.differentiableAt (by norm_num))
  have hH_eq : magneticHamiltonian s m e B hbar f = fun y ↦
      -(hbar ^ 2 / (2 * m) : ℂ) * Δ f y + (-(s * (e * B / (2 * m)) : ℂ)) * angMomZ hbar f y +
        (s ^ 2 * (e ^ 2 * B ^ 2 / (8 * m)) : ℂ) * (((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) * f y) := by
    ext y; rw [magneticHamiltonian_apply]; push_cast; ring
  rw [hH_eq, angMomZ_linear_comb hbar _ _ _ hΔ_diff hang_diff hrad_diff,
    magneticHamiltonian_apply]
  have hc1 := commutator_angMomZ_laplacian hbar hf
  have hc3 := commutator_angMomZ_radSq hbar (hf.differentiableAt (by norm_num))
  push_cast at hc1 hc3 ⊢
  linear_combination -(hbar : ℂ) ^ 2 / (2 * (m : ℂ)) * hc1 +
    (s : ℂ) ^ 2 * ((e : ℂ) ^ 2 * (B : ℂ) ^ 2 / (8 * (m : ℂ))) * hc3

/-- Erratum for line 759 (`ElectronOAM-arXiv.tex:759`): the expanded Hamiltonian with
`e² B² / (2m)` instead of `e² B² / (8m)` fails to match the exact covariant-momentum square
`-(1/(2m)) ∑ᵢ (ħ ∂_i - i e A_i)²` on the smooth constant function `ψ = 1` at `r = !₂[1, 0, 0]`. -/
theorem hamiltonian_line759_coeff_counterexample {m e B : ℝ} (hm : m ≠ 0) (heB : e * B ≠ 0)
    (hbar : ℝ) :
    ∃ f : Euclid3 → ℂ, ∃ r : Euclid3,
      ContDiff ℝ ⊤ f ∧
        -(1 / (2 * m) : ℂ) * ∑ i : Fin 3,
            covariantDeriv 1 e (symmGauge3 B) hbar i
              (covariantDeriv 1 e (symmGauge3 B) hbar i f) r ≠
          -(hbar ^ 2 / (2 * m) : ℂ) * Δ f r -
            (e * B / (2 * m) : ℂ) * angMomZ hbar f r +
            (e ^ 2 * B ^ 2 / (2 * m) * (r 0 ^ 2 + r 1 ^ 2) : ℂ) * f r := by
  refine ⟨fun _ ↦ 1, !₂[1, 0, 0], contDiff_const, ?_⟩
  rw [magneticHamiltonian_eq_covariantMomentumSq hm contDiff_const.contDiffAt,
    magneticHamiltonian_apply, show Δ (fun _ : Euclid3 ↦ (1 : ℂ)) !₂[1, 0, 0] = 0 by
      simp [InnerProductSpace.laplacian_const],
    show angMomZ hbar (fun _ : Euclid3 ↦ (1 : ℂ)) !₂[1, 0, 0] = 0 by simp [angMomZ_apply]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, Complex.ofReal_zero,
    one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, sub_zero, mul_one, zero_add,
    one_mul]
  intro h; have hsub : ((3 / 8 : ℝ) : ℂ) * ((e * B : ℝ) : ℂ) ^ 2 / (m : ℂ) = 0 := by
    push_cast; linear_combination -h
  exact (by norm_num : ((3 / 8 : ℝ) : ℂ) ≠ 0) ((mul_eq_zero.mp ((div_eq_zero_iff.mp
    hsub).resolve_right (Complex.ofReal_ne_zero.mpr hm))).resolve_right
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr heB)))

end Papers.arxiv_1202_5462

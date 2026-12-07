module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v2), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Papers.arxiv_1209_1449.ConstrainedMin
public import Papers.arxiv_1209_1449.Defocusing
public import Papers.arxiv_1209_1449.MountainPass

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiffZPow
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Two-Dimensional Nonlinear Schrödinger Equation, Angular Momentum, and Instantiations

Reduction of the normalized two-dimensional nonlinear Schrödinger equation `(1.1)` via the
$n$-vortex ansatz `(1.2)` to the radial equation `(1.3)`, the planar elliptic equation `(4.8)` away
from the origin, the angular momentum identity $L_z = n P(u)$ `(4.7)`, and concrete non-vacuity
instantiations for the focusing, mountain-pass, and defocusing Bessel-lattice theorems.

## Main declarations

- `vortexProfile`, `vortexWave`: planar profile $\phi(w) = u(\|w\|)(w / \|w\|)^n$ (Section 4) and
  propagating vortex wave $\psi(w, z) = \phi(w) e^{i\beta z}$ `(1.2)`.
- `laplacian_vortexProfile_eq`: planar Laplacian identity in radial coordinates on $0 < \|w\| < R$.
- `isVortexSolution_implies_elliptic_pde`, `elliptic_pde_iff_isVortexSolution`: equivalence
  between the radial BVP `(1.3)` and the planar elliptic PDE `(4.8)` on the punctured disk.
- `isVortexSolution_implies_nls`, `nls_iff_isVortexSolution`: equivalence between the radial
  BVP `(1.3)` and the normalized 2D nonlinear Schrödinger equation `(1.1)` on the punctured disk.
- `vortexAngularMomentum`, `vortexAngularMomentum_eq_mul_beamPower`,
  `vortexAngularMomentum_disk_eq_mul_beamPower`: angular momentum $L_z = n P(u)$ `(4.7)`.
- `nonvacuity_theorem1_focusing`, `nonvacuity_theorem1_part_iv`, `nonvacuity_theorem2_mountainPass`,
  `nonvacuity_defocusing_besselLattice`: concrete non-degenerate joint-satisfiability witnesses.

## Source correspondence

Formalizes Section 1 (`(1.1)`--`(1.3)`) and Section 4 (`(4.7)` and `(4.8)`) of
`arXiv:1209.1449v2` (`main.tex`), proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Interval Real

namespace Papers.arxiv_1209_1449

/-! ### Planar vortex profile (Section 4) and wave ansatz `(1.2)` -/

/-- Planar $n$-vortex profile $\phi(w) = u(\|w\|) (w / \|w\|)^n$ on $\mathbb{C}$ (representing
$u(r) e^{i n \theta}$ in polar coordinates away from the origin). -/
def vortexProfile (u : ℝ → ℝ) (n : ℤ) (w : ℂ) : ℂ :=
  (u ‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ n

/-- Definitional unfolding of `vortexProfile`. -/
theorem vortexProfile_def (u : ℝ → ℝ) (n : ℤ) (w : ℂ) :
    vortexProfile u n w = (u ‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ n := by
  unfold vortexProfile; rfl

/-- Pointwise evaluation of `vortexProfile`. -/
@[simp]
theorem vortexProfile_apply (u : ℝ → ℝ) (n : ℤ) (w : ℂ) :
    vortexProfile u n w = (u ‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ n := by
  unfold vortexProfile; rfl

/-- Squared modulus identity $|\phi(w)|^2 = u(\|w\|)^2$ for $w \neq 0$. -/
theorem vortexProfile_norm_sq (u : ℝ → ℝ) (n : ℤ) {w : ℂ} (hw : w ≠ 0) :
    ‖vortexProfile u n w‖ ^ 2 = (u ‖w‖) ^ 2 := by
  have hunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
      div_self (norm_ne_zero_iff.mpr hw)]
  rw [vortexProfile_apply, norm_mul, norm_zpow, hunit, one_zpow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Polar-coordinate expression $\phi(r e^{i\theta}) = u(r) e^{i n \theta}$ for $r > 0$. -/
theorem vortexProfile_circleMap (u : ℝ → ℝ) (n : ℤ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    vortexProfile u n (circleMap 0 r θ) =
      (u r : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ))) := by
  have hnorm : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have hdiv : circleMap 0 r θ / (r : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [circleMap_zero, mul_comm (r : ℂ),
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [vortexProfile_apply, hnorm, hdiv, ← Complex.exp_int_mul]
  congr 2; ring

/-- Stationarily propagating $n$-vortex wave ansatz `(1.2)`:
$\psi(w, z) = u(\|w\|) (w / \|w\|)^n e^{i \beta z} = u(r) e^{i(n\theta + \beta z)}$. -/
def vortexWave (u : ℝ → ℝ) (n : ℤ) (β : ℝ) (w : ℂ) (z : ℝ) : ℂ :=
  vortexProfile u n w * Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))

/-- Definitional unfolding of `vortexWave`. -/
theorem vortexWave_def (u : ℝ → ℝ) (n : ℤ) (β : ℝ) (w : ℂ) (z : ℝ) :
    vortexWave u n β w z = vortexProfile u n w * Complex.exp (Complex.I * ((β * z : ℝ) : ℂ)) := by
  unfold vortexWave; rfl

/-- Pointwise evaluation of `vortexWave`. -/
@[simp]
theorem vortexWave_apply (u : ℝ → ℝ) (n : ℤ) (β : ℝ) (w : ℂ) (z : ℝ) :
    vortexWave u n β w z = vortexProfile u n w * Complex.exp (Complex.I * ((β * z : ℝ) : ℂ)) := by
  unfold vortexWave; rfl

/-- Squared modulus identity $|\psi(w, z)|^2 = u(\|w\|)^2$ for $w \neq 0$. -/
theorem vortexWave_norm_sq (u : ℝ → ℝ) (n : ℤ) (β : ℝ) {w : ℂ} (hw : w ≠ 0) (z : ℝ) :
    ‖vortexWave u n β w z‖ ^ 2 = (u ‖w‖) ^ 2 := by
  have hexp : ‖Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))‖ = 1 := by
    simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (β * z)
  rw [vortexWave_apply, norm_mul, hexp, mul_one, vortexProfile_norm_sq u n hw]

/-- Polar-coordinate expression $\psi(r e^{i\theta}, z) = u(r) e^{i(n\theta + \beta z)}$
for $r > 0$. -/
theorem vortexWave_circleMap (u : ℝ → ℝ) (n : ℤ) (β : ℝ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    vortexWave u n β (circleMap 0 r θ) z =
      (u r : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * (θ : ℂ) + (β : ℂ) * (z : ℂ))) := by
  rw [vortexWave_apply, vortexProfile_circleMap u n hr θ, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Longitudinal $z$-derivative of `vortexWave`: $\partial_z \psi = i \beta \psi$. -/
theorem hasDerivAt_vortexWave_z (u : ℝ → ℝ) (n : ℤ) (β : ℝ) (w : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ vortexWave u n β w t)
      (Complex.I * (β : ℂ) * vortexWave u n β w z) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((β : ℂ) * (t : ℂ)))
      (Complex.I * (β : ℂ)) z := by
    have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    simpa using (ht.const_mul (β : ℂ)).const_mul Complex.I
  have hexp := hlin.cexp
  have heq : (fun t : ℝ ↦ vortexWave u n β w t) =
      fun t : ℝ ↦ vortexProfile u n w * Complex.exp (Complex.I * ((β : ℂ) * (t : ℂ))) := by
    ext t; simp [vortexWave_apply]
  rw [heq]
  exact (hexp.const_mul (vortexProfile u n w)).congr_deriv
    (by simp only [vortexWave_apply, Complex.ofReal_mul]; ring)

/-- Value of $i \partial_z \psi = -\beta \psi$. -/
theorem I_mul_deriv_vortexWave_z (u : ℝ → ℝ) (n : ℤ) (β : ℝ) (w : ℂ) (z : ℝ) :
    Complex.I * deriv (fun t : ℝ ↦ vortexWave u n β w t) z = -(β : ℂ) * vortexWave u n β w z := by
  rw [(hasDerivAt_vortexWave_z u n β w z).deriv]
  calc Complex.I * (Complex.I * (β : ℂ) * vortexWave u n β w z)
      = (Complex.I * Complex.I) * (β : ℂ) * vortexWave u n β w z := by ring
    _ = -(β : ℂ) * vortexWave u n β w z := by rw [Complex.I_mul_I]; ring

/-! ### Planar Laplacian of `vortexProfile` and equivalence with `(1.1)` and `(740)` -/

private lemma laplacian_eq_zero_of_contDiffAt_complex {F : ℂ → ℂ} {w : ℂ}
    (hF : ContDiffAt ℂ 2 F w) : Δ F w = 0 := by
  have hF_real : ContDiffAt ℝ 2 F w := hF.restrict_scalars ℝ
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF_real.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf_diff]
  have hev_cd : ∀ᶠ ζ in 𝓝 w, ContDiffAt ℂ 1 F ζ :=
    (hF.eventually (by simp)).mono fun _ h ↦ h.of_le (by norm_num)
  have hev_diff : ∀ᶠ ζ in 𝓝 w, DifferentiableAt ℂ F ζ :=
    hev_cd.mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hfd_eq : ∀ᶠ ζ in 𝓝 w, fderiv ℝ F ζ = (fderiv ℂ F ζ).restrictScalars ℝ :=
    hev_diff.mono fun ζ hζ ↦ ((hζ.hasFDerivAt).restrictScalars ℝ).fderiv
  have hfd1 : (fun ζ ↦ fderiv ℝ F ζ 1) =ᶠ[𝓝 w] fun ζ ↦ deriv F ζ :=
    hfd_eq.mono fun ζ hζ ↦ by
      change fderiv ℝ F ζ 1 = deriv F ζ
      rw [hζ, ContinuousLinearMap.coe_restrictScalars']
      exact fderiv_apply_one_eq_deriv
  have hfdI : (fun ζ ↦ fderiv ℝ F ζ Complex.I) =ᶠ[𝓝 w] fun ζ ↦ Complex.I * deriv F ζ :=
    hfd_eq.mono fun ζ hζ ↦ by
      change fderiv ℝ F ζ Complex.I = Complex.I * deriv F ζ
      rw [hζ, ContinuousLinearMap.coe_restrictScalars']
      have hms := (fderiv ℂ F ζ).map_smul Complex.I (1 : ℂ)
      simp only [smul_eq_mul, mul_one, fderiv_apply_one_eq_deriv] at hms
      exact hms
  have hderiv_c : DifferentiableAt ℂ (deriv F) w := by
    have h1 := hF.fderiv_right (m := 1) (by norm_num)
    have h2 : deriv F = fun ζ ↦ fderiv ℂ F ζ 1 := by
      ext ζ; rw [fderiv_apply_one_eq_deriv]
    rw [h2]
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).differentiableAt.comp w
      (h1.differentiableAt (by norm_num)))
  have h1 : fderiv ℝ (fun ζ ↦ fderiv ℝ F ζ 1) w 1 = deriv (deriv F) w := by
    rw [hfd1.fderiv_eq, (hderiv_c.hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.coe_restrictScalars']
    exact fderiv_apply_one_eq_deriv
  have hI : fderiv ℝ (fun ζ ↦ fderiv ℝ F ζ Complex.I) w Complex.I = -deriv (deriv F) w := by
    have hIc : HasDerivAt (fun ζ ↦ Complex.I * deriv F ζ) (Complex.I * deriv (deriv F) w) w :=
      hderiv_c.hasDerivAt.const_mul Complex.I
    rw [hfdI.fderiv_eq, (hIc.hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [h1, hI, add_neg_cancel]

private lemma radial_zpow_contDiffAt {u : ℝ → ℝ} {n : ℤ} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffAt ℝ 2 u r) : ContDiffAt ℝ 2 (fun t : ℝ ↦ u t * t ^ (-n)) r :=
  hu.mul (contDiffAt_id.zpow (m := -n) (Or.inl hr.ne'))

private lemma radial_zpow_derivs {u : ℝ → ℝ} {n : ℤ} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffAt ℝ 2 u r) :
    let q : ℝ → ℝ := fun t ↦ u t * t ^ (-n)
    deriv q r = (deriv u r - (n : ℝ) * u r / r) * r ^ (-n) ∧
      deriv (deriv q) r + (2 * (n : ℝ) + 1) * deriv q r / r =
        r⁻¹ * (deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r) * r ^ (-n) := by
  intro q
  have hne : r ≠ 0 := hr.ne'
  have hu1 : ContDiffAt ℝ 1 u r := hu.of_le (by norm_num)
  have hev_u : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 1 u t :=
    (hu.eventually (by simp)).mono fun _ h ↦ h.of_le (by norm_num)
  have hdu_diff : DifferentiableAt ℝ (deriv u) r := by
    have h1 := hu.fderiv_right (m := 1) (by norm_num)
    have h2 : deriv u = fun t ↦ fderiv ℝ u t 1 := by
      ext t; rw [fderiv_apply_one_eq_deriv]
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r
      (h1.differentiableAt (by norm_num))
  have hq_ev : deriv q =ᶠ[𝓝 r]
      fun t ↦ deriv u t * t ^ (-n) - (n : ℝ) * u t * t ^ (-n - 1) := by
    filter_upwards [hev_u, (isOpen_Ioi.mem_nhds hr : Ioi (0 : ℝ) ∈ 𝓝 r)] with t ht1 ht0
    have h1 := (ht1.differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (-n)) ((-n : ℝ) * t ^ (-n - 1)) t := by
      simpa using hasDerivAt_zpow (-n) t (Or.inl ht0.ne')
    have hmul_q : q = u * fun s : ℝ ↦ s ^ (-n) := rfl
    rw [hmul_q, (h1.mul h2).deriv]
    ring
  have hdq_val : deriv q r = (deriv u r - (n : ℝ) * u r / r) * r ^ (-n) := by
    rw [hq_ev.eq_of_nhds, show (-n - 1 : ℤ) = -n - 1 from rfl,
      zpow_sub₀ hne (-n) 1, zpow_one]
    field_simp [hne]
  have hu_diff : DifferentiableAt ℝ u r := hu1.differentiableAt (by norm_num)
  have hRHS_deriv : HasDerivAt (fun t : ℝ ↦ deriv u t * t ^ (-n) - (n : ℝ) * u t * t ^ (-n - 1))
      (deriv (deriv u) r * r ^ (-n) + deriv u r * ((-n : ℝ) * r ^ (-n - 1)) -
        ((n : ℝ) * deriv u r * r ^ (-n - 1) +
          (n : ℝ) * u r * (((-n - 1 : ℤ) : ℝ) * r ^ (-n - 1 - 1)))) r := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ deriv u t * t ^ (-n))
        (deriv (deriv u) r * r ^ (-n) + deriv u r * ((-n : ℝ) * r ^ (-n - 1))) r :=
      hdu_diff.hasDerivAt.mul (by simpa using hasDerivAt_zpow (-n) r (Or.inl hne))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * u t * t ^ (-n - 1))
        ((n : ℝ) * deriv u r * r ^ (-n - 1) +
          (n : ℝ) * u r * (((-n - 1 : ℤ) : ℝ) * r ^ (-n - 1 - 1))) r :=
      (hu_diff.hasDerivAt.const_mul (n : ℝ)).mul (hasDerivAt_zpow (-n - 1) r (Or.inl hne))
    exact hd1.sub hd2
  have hddq : deriv (deriv q) r =
      deriv (deriv u) r * r ^ (-n) + deriv u r * ((-n : ℝ) * r ^ (-n - 1)) -
        ((n : ℝ) * deriv u r * r ^ (-n - 1) +
          (n : ℝ) * u r * (((-n - 1 : ℤ) : ℝ) * r ^ (-n - 1 - 1))) := by
    rw [hq_ev.deriv_eq, hRHS_deriv.deriv]
  have htdu : deriv (fun t ↦ t * deriv u t) r = r * deriv (deriv u) r + deriv u r := by
    have hmul : (fun t ↦ t * deriv u t) = (id * deriv u) := rfl
    rw [hmul, ((hasDerivAt_id r).mul hdu_diff.hasDerivAt).deriv, id_eq]
    ring
  refine ⟨hdq_val, ?_⟩
  rw [hddq, hdq_val, htdu]
  have hzm1 : r ^ (-n - 1) = r ^ (-n) / r := by rw [zpow_sub₀ hne (-n) 1, zpow_one]
  have hzm2 : r ^ (-n - 1 - 1) = r ^ (-n) / r ^ 2 := by
    rw [show (-n - 1 - 1 : ℤ) = -n - 2 from by ring, zpow_sub₀ hne (-n) 2, zpow_two, ← sq]
  rw [hzm1, hzm2]
  push_cast
  field_simp [hne]
  rw [sq]; ring

private lemma gradient_comp_norm_of_ne {q : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0)
    (hq : DifferentiableAt ℝ q ‖w‖) :
    ∇ (fun ζ : ℂ ↦ q ‖ζ‖) w = (deriv q ‖w‖ / ‖w‖) • w := by
  have hcomp := hq.hasDerivAt.comp_hasFDerivAt w (TauCeti.hasFDerivAt_norm_of_ne (E := ℂ) hw)
  have hgrad : HasGradientAt (fun ζ : ℂ ↦ q ‖ζ‖) ((deriv q ‖w‖ / ‖w‖) • w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    rw [map_smul, show InnerProductSpace.toDual ℝ ℂ w = innerSL ℝ w from rfl]
    rw [div_eq_mul_inv, mul_smul, smul_comm]
  exact hgrad.gradient

/-- Planar Laplacian of `vortexProfile u n` on the punctured disk $0 < \|w\| < R$ in terms of the
radial differential operator $(r u_r)_r - \frac{n^2}{r} u$. -/
theorem laplacian_vortexProfile_eq {R : ℝ} {u : ℝ → ℝ} (n : ℤ) {w : ℂ}
    (hw0 : 0 < ‖w‖) (hwR : ‖w‖ < R) (hu : ContDiffOn ℝ 2 u (Ioo 0 R)) :
    Δ (vortexProfile u n) w =
      (((‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ - ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖)) : ℂ) *
        (w / (‖w‖ : ℂ)) ^ n := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  have hmem : ‖w‖ ∈ Ioo 0 R := ⟨hw0, hwR⟩
  have hu_at : ContDiffAt ℝ 2 u ‖w‖ := hu.contDiffAt (isOpen_Ioo.mem_nhds hmem)
  let q : ℝ → ℝ := fun t ↦ u t * t ^ (-n)
  have hq_at : ContDiffAt ℝ 2 q ‖w‖ := radial_zpow_contDiffAt hw0 hu_at
  have hev : vortexProfile u n =ᶠ[𝓝 w] fun ζ : ℂ ↦ q ‖ζ‖ • (ζ ^ n) := by
    filter_upwards [isOpen_ne.mem_nhds hw_ne] with ζ _
    dsimp only [q]
    rw [vortexProfile_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc, div_zpow,
      div_eq_inv_mul, ← zpow_neg, Complex.ofReal_zpow]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  have hf_at : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ q ‖ζ‖) w :=
    hq_at.comp w (contDiffAt_norm (𝕜 := ℝ) hw_ne)
  have hg_cd : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ ζ ^ n) w :=
    (contDiffAt_id (𝕜 := ℂ)).zpow (m := n) (Or.inl hw_ne)
  have hg_at : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ ζ ^ n) w := hg_cd.restrict_scalars ℝ
  rw [hf_at.laplacian_fun_smul hg_at]
  have hlap_g : Δ (fun ζ : ℂ ↦ ζ ^ n) w = 0 := laplacian_eq_zero_of_contDiffAt_complex hg_cd
  have hlap_f : Δ (fun ζ : ℂ ↦ q ‖ζ‖) w = deriv (deriv q) ‖w‖ + deriv q ‖w‖ / ‖w‖ := by
    have h1 := hq_at.laplacian_comp_norm hw_ne
    have hfin : Module.finrank ℝ ℂ = 2 := by
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    simpa only [hfin, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 from by ring, one_mul] using h1
  have hgrad_f : ∇ (fun ζ : ℂ ↦ q ‖ζ‖) w = (deriv q ‖w‖ / ‖w‖) • w :=
    gradient_comp_norm_of_ne hw_ne
      ((hq_at.of_le (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hDg : fderiv ℝ (fun ζ : ℂ ↦ ζ ^ n) w (∇ (fun ζ : ℂ ↦ q ‖ζ‖) w) =
      ((deriv q ‖w‖ / ‖w‖) * (n : ℝ) : ℂ) * (w ^ n) := by
    have hpow_d : HasDerivAt (fun ζ : ℂ ↦ ζ ^ n) ((n : ℂ) * w ^ (n - 1)) w :=
      hasDerivAt_zpow n w (Or.inl hw_ne)
    have hfd_w : fderiv ℝ (fun ζ : ℂ ↦ ζ ^ n) w w = (n : ℂ) * w ^ n := by
      rw [(hpow_d.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm w _,
        mul_assoc, ← zpow_add_one₀ hw_ne]
      ring_nf
    rw [hgrad_f, map_smul, hfd_w, Complex.real_smul]
    push_cast; ring
  have hrad := radial_zpow_derivs (n := n) hw0 hu_at
  have hw_div_zpow : (w / (‖w‖ : ℂ)) ^ n = ((‖w‖ ^ (-n) : ℝ) : ℂ) * w ^ n := by
    rw [div_zpow, div_eq_inv_mul, ← zpow_neg, Complex.ofReal_zpow]
  rw [hlap_g, smul_zero, zero_add, hDg, hlap_f, Complex.real_smul, Complex.real_smul, hw_div_zpow]
  have hsum : ((2 : ℝ) : ℂ) * (((deriv q ‖w‖ / ‖w‖ * (n : ℝ)) : ℂ) * w ^ n) +
      ((deriv (deriv q) ‖w‖ + deriv q ‖w‖ / ‖w‖ : ℝ) : ℂ) * w ^ n =
      ((deriv (deriv q) ‖w‖ + (2 * (n : ℝ) + 1) * deriv q ‖w‖ / ‖w‖ : ℝ) : ℂ) * w ^ n := by
    push_cast; ring
  rw [hsum, hrad.2]
  push_cast; ring

/-- Any classical vortex solution `IsVortexSolution R n V s β u` gives a planar solution
$\phi(w) = u(\|w\|)(w/\|w\|)^n$ of the 2D elliptic PDE `(4.8)` on $0 < \|w\| < R$. -/
theorem isVortexSolution_implies_elliptic_pde {R : ℝ} (_hR : 0 < R) {n : ℤ} {V : ℝ → ℝ}
    {s β : ℝ} {u : ℝ → ℝ} (hu : IsVortexSolution R n V s β u) {w : ℂ}
    (hw0 : 0 < ‖w‖) (hwR : ‖w‖ < R) :
    Δ (vortexProfile u n) w +
        ((V ‖w‖ : ℂ) + (s : ℂ) * (‖vortexProfile u n w‖ ^ 2 : ℂ)) * vortexProfile u n w =
      (β : ℂ) * vortexProfile u n w := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  rcases isVortexSolution_iff.mp hu with ⟨_, hu_c2, _, _, hode⟩
  have hnsq : (‖vortexProfile u n w‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexProfile_norm_sq u n hw_ne
  rw [laplacian_vortexProfile_eq n hw0 hwR hu_c2, hnsq, vortexProfile_apply]
  have hode_r := hode ‖w‖ ⟨hw0, hwR⟩
  have hfactor : (((‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ -
      ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖)) : ℂ) +
      ((V ‖w‖ : ℂ) + (s : ℂ) * ((u ‖w‖) ^ 2 : ℂ)) * (u ‖w‖ : ℂ) =
      (β : ℂ) * (u ‖w‖ : ℂ) := by
    have hreal : (‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ -
        ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖) + (V ‖w‖ + s * (u ‖w‖) ^ 2) * u ‖w‖ =
        β * u ‖w‖ := by
      have hr : ‖w‖ ≠ 0 := hw0.ne'
      calc (‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ - ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖) +
            (V ‖w‖ + s * (u ‖w‖) ^ 2) * u ‖w‖
          = (‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ - ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖ +
              ‖w‖ * (V ‖w‖ + s * (u ‖w‖) ^ 2) * u ‖w‖) := by field_simp [hr]
        _ = (‖w‖)⁻¹ * (β * ‖w‖ * u ‖w‖) := by rw [hode_r]
        _ = β * u ‖w‖ := by field_simp [hr]
    exact_mod_cast hreal
  calc (((‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ - ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖)) : ℂ) *
        (w / (‖w‖ : ℂ)) ^ n +
        ((V ‖w‖ : ℂ) + (s : ℂ) * ((u ‖w‖) ^ 2 : ℂ)) * ((u ‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ n)
      = ((((‖w‖)⁻¹ * (deriv (fun t ↦ t * deriv u t) ‖w‖ -
          ((n : ℝ) ^ 2 / ‖w‖) * u ‖w‖)) : ℂ) +
          ((V ‖w‖ : ℂ) + (s : ℂ) * ((u ‖w‖) ^ 2 : ℂ)) * (u ‖w‖ : ℂ)) *
          (w / (‖w‖ : ℂ)) ^ n := by ring
    _ = ((β : ℂ) * (u ‖w‖ : ℂ)) * (w / (‖w‖ : ℂ)) ^ n := by rw [hfactor]
    _ = (β : ℂ) * ((u ‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) ^ n) := by ring

/-- Equivalence `(1.3)` ↔ `(4.8)` on the punctured disk $0 < \|w\| < R$ for radial functions
$u \in C([0, R]) \cap C^2((0, R))$ vanishing at $0$ and $R$. -/
theorem elliptic_pde_iff_isVortexSolution {R : ℝ} (_hR : 0 < R) {n : ℤ} {V : ℝ → ℝ}
    {s β : ℝ} {u : ℝ → ℝ} (hcont : ContinuousOn u (Icc 0 R)) (hc2 : ContDiffOn ℝ 2 u (Ioo 0 R))
    (hu0 : u 0 = 0) (huR : u R = 0) :
    IsVortexSolution R n V s β u ↔
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < R →
        Δ (vortexProfile u n) w +
            ((V ‖w‖ : ℂ) + (s : ℂ) * (‖vortexProfile u n w‖ ^ 2 : ℂ)) * vortexProfile u n w =
          (β : ℂ) * vortexProfile u n w := by
  refine ⟨fun hu w hw0 hwR ↦ isVortexSolution_implies_elliptic_pde _hR hu hw0 hwR, fun hpde ↦ ?_⟩
  refine isVortexSolution_iff.mpr ⟨hcont, hc2, hu0, huR, fun r hr ↦ ?_⟩
  let w : ℂ := (r : ℂ)
  have hw_norm : ‖w‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have hw_ne : w ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hw_eq1 : (w / (‖w‖ : ℂ)) ^ n = 1 := by
    rw [hw_norm, div_self (Complex.ofReal_ne_zero.mpr hr.1.ne'), one_zpow]
  have hp := hpde w (hw_norm ▸ hr.1) (hw_norm ▸ hr.2)
  have hnsq : (‖vortexProfile u n w‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexProfile_norm_sq u n hw_ne
  rw [laplacian_vortexProfile_eq n (hw_norm ▸ hr.1) (hw_norm ▸ hr.2) hc2, hnsq,
    vortexProfile_apply, hw_eq1, hw_norm, mul_one, mul_one] at hp
  have hreal : (r⁻¹ * (deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r)) +
      (V r + s * (u r) ^ 2) * u r = β * u r := by
    exact_mod_cast congrArg Complex.re hp
  have hr_ne : r ≠ 0 := hr.1.ne'
  calc deriv (fun t ↦ t * deriv u t) r - (n : ℝ) ^ 2 / r * u r + r * (V r + s * (u r) ^ 2) * u r
      = r * (r⁻¹ * (deriv (fun t ↦ t * deriv u t) r - ((n : ℝ) ^ 2 / r) * u r) +
          (V r + s * (u r) ^ 2) * u r) := by field_simp [hr_ne]
    _ = r * (β * u r) := by rw [hreal]
    _ = β * r * u r := by ring

/-- Any classical vortex solution `IsVortexSolution R n V s β u` yields via `(1.2)` a solution
$\psi(w, z) = u(\|w\|)(w / \|w\|)^n e^{i\beta z}$ of the normalized 2D nonlinear Schrödinger
equation `(1.1)` away from the vortex core $w = 0$. -/
theorem isVortexSolution_implies_nls {R : ℝ} (hR : 0 < R) {n : ℤ} {V : ℝ → ℝ}
    {s β : ℝ} {u : ℝ → ℝ} (hu : IsVortexSolution R n V s β u) {w : ℂ}
    (hw0 : 0 < ‖w‖) (hwR : ‖w‖ < R) (z : ℝ) :
    Complex.I * deriv (fun t : ℝ ↦ vortexWave u n β w t) z +
        Δ (fun x : ℂ ↦ vortexWave u n β x z) w +
        ((V ‖w‖ : ℂ) + (s : ℂ) * (‖vortexWave u n β w z‖ ^ 2 : ℂ)) * vortexWave u n β w z = 0 := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  let c : ℂ := Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))
  have hlap : Δ (fun x : ℂ ↦ vortexWave u n β x z) w = c * Δ (vortexProfile u n) w := by
    have hfn : (fun x : ℂ ↦ vortexWave u n β x z) =
        (LinearMap.mul ℝ ℂ c).toContinuousLinearMap ∘ vortexProfile u n := by
      ext x; simp [vortexWave_apply, c, mul_comm]
    rcases isVortexSolution_iff.mp hu with ⟨_, hu_c2, _, _, _⟩
    have hu_at : ContDiffAt ℝ 2 u ‖w‖ := hu_c2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hw0, hwR⟩)
    have hev : vortexProfile u n =ᶠ[𝓝 w] fun ζ : ℂ ↦ (u ‖ζ‖ * ‖ζ‖ ^ (-n)) • (ζ ^ n) := by
      filter_upwards [isOpen_ne.mem_nhds hw_ne] with ζ hζ
      have hζ_norm : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)
      rw [vortexProfile_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc, div_zpow,
        div_eq_inv_mul, ← zpow_neg, Complex.ofReal_zpow]
    have hprof_cd : ContDiffAt ℝ 2 (vortexProfile u n) w := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact ((radial_zpow_contDiffAt hw0 hu_at).comp w (contDiffAt_norm (𝕜 := ℝ) hw_ne)).smul
        (((contDiffAt_id (𝕜 := ℂ)).zpow (m := n) (Or.inl hw_ne)).restrict_scalars ℝ)
    rw [hfn, hprof_cd.laplacian_CLM_comp_left]
    rfl
  have hpde := isVortexSolution_implies_elliptic_pde hR hu hw0 hwR
  have hnsq_w : (‖vortexWave u n β w z‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexWave_norm_sq u n β hw_ne z
  have hnsq_p : (‖vortexProfile u n w‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexProfile_norm_sq u n hw_ne
  rw [I_mul_deriv_vortexWave_z, hlap, hnsq_w]
  rw [hnsq_p] at hpde
  have hpde_mul := congrArg (c * ·) hpde
  rw [vortexWave_apply]
  linear_combination hpde_mul

/-- Full equivalence `(1.1)` ↔ `(1.3)` on the punctured disk $0 < \|w\| < R$ for the $n$-vortex
ansatz `(1.2)`. -/
theorem nls_iff_isVortexSolution {R : ℝ} (hR : 0 < R) {n : ℤ} {V : ℝ → ℝ}
    {s β : ℝ} {u : ℝ → ℝ} (hcont : ContinuousOn u (Icc 0 R)) (hc2 : ContDiffOn ℝ 2 u (Ioo 0 R))
    (hu0 : u 0 = 0) (huR : u R = 0) (z : ℝ) :
    IsVortexSolution R n V s β u ↔
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < R →
        Complex.I * deriv (fun t : ℝ ↦ vortexWave u n β w t) z +
            Δ (fun x : ℂ ↦ vortexWave u n β x z) w +
            ((V ‖w‖ : ℂ) + (s : ℂ) * (‖vortexWave u n β w z‖ ^ 2 : ℂ)) *
              vortexWave u n β w z = 0 := by
  refine ⟨fun hu w hw0 hwR ↦ isVortexSolution_implies_nls hR hu hw0 hwR z, fun hnls ↦ ?_⟩
  rw [elliptic_pde_iff_isVortexSolution hR hcont hc2 hu0 huR]
  intro w hw0 hwR
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  let c : ℂ := Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hlap : Δ (fun x : ℂ ↦ vortexWave u n β x z) w = c * Δ (vortexProfile u n) w := by
    have hfn : (fun x : ℂ ↦ vortexWave u n β x z) =
        (LinearMap.mul ℝ ℂ c).toContinuousLinearMap ∘ vortexProfile u n := by
      ext x; simp [vortexWave_apply, c, mul_comm]
    have hu_at : ContDiffAt ℝ 2 u ‖w‖ := hc2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hw0, hwR⟩)
    have hev : vortexProfile u n =ᶠ[𝓝 w] fun ζ : ℂ ↦ (u ‖ζ‖ * ‖ζ‖ ^ (-n)) • (ζ ^ n) := by
      filter_upwards [isOpen_ne.mem_nhds hw_ne] with ζ hζ
      rw [vortexProfile_apply, Complex.real_smul, Complex.ofReal_mul, mul_assoc, div_zpow,
        div_eq_inv_mul, ← zpow_neg, Complex.ofReal_zpow]
    have hprof_cd : ContDiffAt ℝ 2 (vortexProfile u n) w := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact ((radial_zpow_contDiffAt hw0 hu_at).comp w (contDiffAt_norm (𝕜 := ℝ) hw_ne)).smul
        (((contDiffAt_id (𝕜 := ℂ)).zpow (m := n) (Or.inl hw_ne)).restrict_scalars ℝ)
    rw [hfn, hprof_cd.laplacian_CLM_comp_left]
    rfl
  have h0 := hnls w hw0 hwR
  have hnsq_w : (‖vortexWave u n β w z‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexWave_norm_sq u n β hw_ne z
  have hnsq_p : (‖vortexProfile u n w‖ ^ 2 : ℂ) = ((u ‖w‖) ^ 2 : ℂ) := by
    exact_mod_cast vortexProfile_norm_sq u n hw_ne
  rw [I_mul_deriv_vortexWave_z, hlap, hnsq_w, vortexWave_apply] at h0
  rw [hnsq_p]
  have hmul : c * (Δ (vortexProfile u n) w +
      ((V ‖w‖ : ℂ) + (s : ℂ) * ((u ‖w‖) ^ 2 : ℂ)) * vortexProfile u n w -
      (β : ℂ) * vortexProfile u n w) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc_ne)

/-! ### Angular momentum `L_z = n P(u)` `(4.7)` -/

/-- Polar-coordinate $z$-direction angular momentum `(4.7)`:
$L_z = \mathrm{Im} \int_0^R r \int_{-\pi}^\pi \psi^* \partial_\theta \psi\,d\theta\,dr$.
-/
def vortexAngularMomentum (R : ℝ) (u : ℝ → ℝ) (n : ℤ) (β z : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, r • ∫ θ in (-Real.pi)..Real.pi,
    star (vortexWave u n β (circleMap 0 r θ) z) *
      deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ).im

/-- Definitional unfolding of `vortexAngularMomentum`. -/
theorem vortexAngularMomentum_def (R : ℝ) (u : ℝ → ℝ) (n : ℤ) (β z : ℝ) :
    vortexAngularMomentum R u n β z =
      (∫ r in (0 : ℝ)..R, r • ∫ θ in (-Real.pi)..Real.pi,
        star (vortexWave u n β (circleMap 0 r θ) z) *
          deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ).im := by
  unfold vortexAngularMomentum; rfl

private lemma deriv_vortexWave_circleMap {u : ℝ → ℝ} {n : ℤ} {β r θ z : ℝ} (hr : 0 < r) :
    deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ =
      Complex.I * (n : ℂ) * vortexWave u n β (circleMap 0 r θ) z := by
  have hev : (fun ϑ : ℝ ↦ vortexWave u n β (circleMap 0 r ϑ) z) =
      fun ϑ : ℝ ↦
        (u r : ℂ) * Complex.exp (Complex.I * ((n : ℂ) * (ϑ : ℂ) + (β : ℂ) * (z : ℂ))) := by
    ext ϑ; exact vortexWave_circleMap u n β hr ϑ z
  have hlin : HasDerivAt (fun ϑ : ℝ ↦ Complex.I * ((n : ℂ) * (ϑ : ℂ) + (β : ℂ) * (z : ℂ)))
      (Complex.I * (n : ℂ)) θ := by
    have ht : HasDerivAt (fun ϑ : ℝ ↦ (ϑ : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    simpa using (((ht.const_mul (n : ℂ)).add_const ((β : ℂ) * (z : ℂ))).const_mul Complex.I)
  have hderiv := (hlin.cexp.const_mul (u r : ℂ)).deriv
  rw [hev, hderiv, vortexWave_circleMap u n β hr θ z]
  ring

/-- Angular momentum identity `(4.7)` in polar coordinates: $L_z = n P(u)$ whenever $0 \le R$
and $u$ is continuous on $[0, R]$. -/
theorem vortexAngularMomentum_eq_mul_beamPower {R : ℝ} (hR : 0 ≤ R) {u : ℝ → ℝ}
    (_hcont : ContinuousOn u (Icc 0 R)) (n : ℤ) (β z : ℝ) :
    vortexAngularMomentum R u n β z = (n : ℝ) * beamPower R u := by
  rw [vortexAngularMomentum_def, beamPower_def]
  have hint : ∫ r in (0 : ℝ)..R, r • ∫ θ in (-Real.pi)..Real.pi,
      star (vortexWave u n β (circleMap 0 r θ) z) *
        deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ =
      ∫ r in (0 : ℝ)..R, (Complex.I * (2 * Real.pi * (n : ℂ))) * ((r * (u r) ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun r hrI ↦ ?_
    rw [uIoc_of_le hR] at hrI
    have hr : 0 < r := hrI.1
    have hcm_ne : circleMap 0 r 0 ≠ 0 := by
      rw [← norm_pos_iff, norm_circleMap_zero, abs_of_pos hr]; exact hr
    have _ := hcm_ne
    have hθ : ∫ θ in (-Real.pi)..Real.pi,
        star (vortexWave u n β (circleMap 0 r θ) z) *
          deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ =
        (2 * Real.pi : ℂ) * (Complex.I * (n : ℂ) * ((u r) ^ 2 : ℂ)) := by
      have hcongr : ∀ θ : ℝ,
          star (vortexWave u n β (circleMap 0 r θ) z) *
            deriv (fun ϑ ↦ vortexWave u n β (circleMap 0 r ϑ) z) θ =
          Complex.I * (n : ℂ) * ((u r) ^ 2 : ℂ) := fun θ ↦ by
        rw [deriv_vortexWave_circleMap hr]
        have hne_c : circleMap 0 r θ ≠ 0 := by
          rw [← norm_pos_iff, norm_circleMap_zero, abs_of_pos hr]; exact hr
        have hc : star (vortexWave u n β (circleMap 0 r θ) z) *
            vortexWave u n β (circleMap 0 r θ) z = ((u r) ^ 2 : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            vortexWave_norm_sq u n β hne_c z, norm_circleMap_zero, abs_of_pos hr,
            Complex.ofReal_pow]
        calc star (vortexWave u n β (circleMap 0 r θ) z) *
              (Complex.I * (n : ℂ) * vortexWave u n β (circleMap 0 r θ) z)
            = Complex.I * (n : ℂ) *
                (star (vortexWave u n β (circleMap 0 r θ) z) *
                  vortexWave u n β (circleMap 0 r θ) z) := by ring
          _ = Complex.I * (n : ℂ) * ((u r) ^ 2 : ℂ) := by rw [hc]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    rw [hθ, Complex.real_smul]
    push_cast; ring
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma fderiv_vortexWave_angular {u : ℝ → ℝ} {n : ℤ} {β z : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hu : DifferentiableAt ℝ u ‖w‖) :
    fderiv ℝ (fun ζ : ℂ ↦ vortexWave u n β ζ z) w (Complex.I * w) =
      Complex.I * (n : ℂ) * vortexWave u n β w z := by
  let c : ℂ := Complex.exp (Complex.I * ((β * z : ℝ) : ℂ))
  have hnorm_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ ‖ζ‖) w :=
    (TauCeti.hasFDerivAt_norm_of_ne (E := ℂ) hw).differentiableAt
  have hu_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ (u ‖ζ‖ : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w (hu.comp w hnorm_d)
  have hnorm_c : DifferentiableAt ℝ (fun ζ : ℂ ↦ (‖ζ‖ : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w hnorm_d
  have hne_c : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hdiv_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ ζ / (‖ζ‖ : ℂ)) w := by
    have hdiv_eq : (fun ζ : ℂ ↦ ζ / (‖ζ‖ : ℂ)) = fun ζ : ℂ ↦ ζ * (‖ζ‖ : ℂ)⁻¹ :=
      funext fun _ ↦ div_eq_mul_inv _ _
    rw [hdiv_eq]
    exact (differentiableAt_fun_id (𝕜 := ℝ) (E := ℂ) (x := w)).mul (hnorm_c.inv hne_c)
  have hpow_c : DifferentiableAt ℂ (fun ξ : ℂ ↦ ξ ^ n) (w / (‖w‖ : ℂ)) :=
    differentiableAt_zpow.mpr (Or.inl (div_ne_zero hw hne_c))
  have hpow_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ (ζ / (‖ζ‖ : ℂ)) ^ n) w := by
    change DifferentiableAt ℝ ((fun ξ : ℂ ↦ ξ ^ n) ∘ fun ζ : ℂ ↦ ζ / (‖ζ‖ : ℂ)) w
    exact (hpow_c.restrictScalars ℝ).comp w hdiv_d
  have hwave_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ vortexWave u n β ζ z) w := by
    have heq : (fun ζ : ℂ ↦ vortexWave u n β ζ z) =
        fun ζ ↦ ((u ‖ζ‖ : ℂ) * (ζ / (‖ζ‖ : ℂ)) ^ n) * c := by
      ext ζ; simp [vortexWave_apply, vortexProfile_apply, c]
    rw [heq]
    exact (hu_d.mul hpow_d).mul_const c
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * w
  have hγ : HasDerivAt γ (Complex.I * w) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [γ] using hlin.cexp.mul_const w
  have hγ0 : γ 0 = w := by simp [γ]
  have hcomp := (hγ0.symm ▸ hwave_d.hasFDerivAt).comp_hasDerivAt 0 hγ
  rw [hγ0] at hcomp
  have hval : (fun t : ℝ ↦ vortexWave u n β (γ t) z) =
      fun t : ℝ ↦ vortexWave u n β w z * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
    ext t
    have hnorm_t : ‖γ t‖ = ‖w‖ := by
      simp [γ, Complex.norm_exp_ofReal_mul_I]
    have hdiv_t : γ t / (‖γ t‖ : ℂ) = Complex.exp ((t : ℂ) * Complex.I) * (w / (‖w‖ : ℂ)) := by
      rw [hnorm_t]; simp [γ, mul_div_assoc]
    have hzpow_t : (γ t / (‖γ t‖ : ℂ)) ^ n =
        Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) * (w / (‖w‖ : ℂ)) ^ n := by
      rw [hdiv_t, mul_zpow, ← Complex.exp_int_mul]
      congr 2; ring
    rw [vortexWave_apply, vortexProfile_apply, hzpow_t, hnorm_t, vortexWave_apply,
      vortexProfile_apply]
    ring
  have hexp_d : HasDerivAt
      (fun t : ℝ ↦ vortexWave u n β w z * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
      (Complex.I * (n : ℂ) * vortexWave u n β w z) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℂ) * (t : ℂ) * Complex.I)
        ((n : ℂ) * Complex.I) 0 := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (n : ℂ)
      simpa using h1.mul_const Complex.I
    simpa [mul_comm, mul_assoc, mul_left_comm] using hlin.cexp.const_mul (vortexWave u n β w z)
  rw [show (fun ζ ↦ vortexWave u n β ζ z) ∘ γ = fun t ↦ vortexWave u n β (γ t) z from rfl,
    hval] at hcomp
  exact hcomp.unique hexp_d

/-- Area-integral form of `(4.7)` over the disk $\overline{B}(0, R) \subset \mathbb{C}$:
$\mathrm{Im} \int_{\overline{B}(0, R)} \psi^* (D\psi)(i w) \, dw = n P(u)$. -/
theorem vortexAngularMomentum_disk_eq_mul_beamPower {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc 0 R)) (hc2 : ContDiffOn ℝ 2 u (Ioo 0 R))
    (n : ℤ) (β z : ℝ) :
    (∫ w in closedBall (0 : ℂ) R,
      star (vortexWave u n β w z) * fderiv ℝ (fun ζ ↦ vortexWave u n β ζ z) w (Complex.I * w)).im =
      (n : ℝ) * beamPower R u := by
  let g : ℂ → ℂ := fun w ↦ Complex.I * (n : ℂ) * ((u ‖w‖) ^ 2 : ℂ)
  have hae_set : (ball (0 : ℂ) R \ ({0} : Set ℂ)) =ᵐ[volume] closedBall (0 : ℂ) R := by
    refine (sdiff_null_ae_eq_self (measure_singleton (0 : ℂ))).trans ?_
    rw [← Metric.closedBall_sdiff_sphere]
    exact sdiff_null_ae_eq_self (MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) R)
  have heq_on : ∀ w ∈ ball (0 : ℂ) R \ ({0} : Set ℂ),
      star (vortexWave u n β w z) * fderiv ℝ (fun ζ ↦ vortexWave u n β ζ z) w (Complex.I * w) =
        g w := by
    intro w ⟨hw_ball, hw0⟩
    have hw_ne : w ≠ 0 := hw0
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_norm_lt : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    have hu_diff : DifferentiableAt ℝ u ‖w‖ :=
      (hc2.contDiffAt (isOpen_Ioo.mem_nhds ⟨hw_norm_pos, hw_norm_lt⟩)).differentiableAt
        (by norm_num)
    rw [fderiv_vortexWave_angular hw_ne hu_diff]
    have hstar : star (vortexWave u n β w z) * vortexWave u n β w z = ((u ‖w‖) ^ 2 : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        vortexWave_norm_sq u n β hw_ne z, Complex.ofReal_pow]
    calc star (vortexWave u n β w z) * (Complex.I * (n : ℂ) * vortexWave u n β w z)
        = Complex.I * (n : ℂ) * (star (vortexWave u n β w z) * vortexWave u n β w z) := by ring
      _ = g w := by rw [hstar]
  have hcongr : ∫ w in closedBall (0 : ℂ) R,
      star (vortexWave u n β w z) * fderiv ℝ (fun ζ ↦ vortexWave u n β ζ z) w (Complex.I * w) =
      ∫ w in closedBall (0 : ℂ) R, g w := by
    rw [← MeasureTheory.setIntegral_congr_set hae_set,
      ← MeasureTheory.setIntegral_congr_set hae_set (f := g)]
    exact MeasureTheory.setIntegral_congr_fun
      (measurableSet_ball.diff (measurableSet_singleton 0)) heq_on
  have hg_cont : ContinuousOn g {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ R} := by
    have hnorm_mem : ∀ w ∈ ({w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ R} : Set ℂ), ‖w‖ ∈ Icc 0 R :=
      fun w hw ↦ ⟨norm_nonneg w, by simpa [sub_zero] using hw.2⟩
    have hu_comp : ContinuousOn (fun w : ℂ ↦ u ‖w‖) {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ R} :=
      hcont.comp continuous_norm.continuousOn hnorm_mem
    exact continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hu_comp).pow 2)
  have hcb_eq : closedBall (0 : ℂ) R = {w : ℂ | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ R} := by
    ext w; simp [Metric.mem_closedBall, dist_eq_norm, norm_nonneg]
  rw [hcongr, hcb_eq, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR.le hg_cont]
  have hpolar : ∫ r in (0 : ℝ)..R, r • ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
      (Complex.I * (2 * Real.pi * (n : ℂ))) * ∫ r in (0 : ℝ)..R, ((r * (u r) ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ r ∈ uIcc 0 R,
        r • ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
          (Complex.I * (2 * Real.pi * (n : ℂ))) * ((r * (u r) ^ 2 : ℝ) : ℂ) := by
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      have hθ : ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) =
          (2 * Real.pi : ℂ) * (Complex.I * (n : ℂ) * ((u r) ^ 2 : ℂ)) := by
        have hconst : ∀ θ : ℝ, g (circleMap 0 r θ) =
            Complex.I * (n : ℂ) * ((u r) ^ 2 : ℂ) := fun θ ↦ by
          dsimp only [g]
          rw [norm_circleMap_zero, abs_of_nonneg hr.1]
        simp_rw [hconst]
        rw [intervalIntegral.integral_const, Complex.real_smul]
        push_cast; ring
      rw [hθ, Complex.real_smul]
      push_cast; ring
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul]
  rw [hpolar, intervalIntegral.integral_ofReal, beamPower_def]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im]
  ring

/-! ### Non-vacuity and joint-satisfiability instantiations -/

/-- Joint non-vacuity for **Theorem 2.1(i)--(iii)** together with `(1.1)`, `(4.8)`, and `(4.7)`:
with $R = 1$, $P_0 = 1$, $n = 1$, and $V \equiv 0$, all hypotheses hold simultaneously, producing
a strictly positive classical vortex solution `(u, β)` satisfying `(2.9)`, $\beta < 0$ from
`(2.10)`, the 2D NLS `(1.1)`, the planar elliptic PDE `(4.8)`, and angular momentum $L_z = P(u)$.
-/
theorem nonvacuity_theorem1_focusing :
    ∃ (u : ℝ → ℝ) (β : ℝ),
      IsConstrainedMinimizer 1 1 (0 : ℝ → ℝ) 1 1 u ∧
      IsVortexSolution 1 1 (0 : ℝ → ℝ) 1 β u ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r) ∧
      7 / (5 * Real.pi) - 12 * (1 + (2 * Real.log 2 - 1)) ≤ β ∧
      β < 0 ∧
      vortexAngularMomentum 1 u 1 β 0 = 1 ∧
      ∀ (w : ℂ) (z : ℝ), 0 < ‖w‖ → ‖w‖ < 1 →
        Complex.I * deriv (fun t : ℝ ↦ vortexWave u 1 β w t) z +
            Δ (fun x : ℂ ↦ vortexWave u 1 β x z) w +
            ((‖vortexWave u 1 β w z‖ ^ 2 : ℂ)) * vortexWave u 1 β w z = 0 := by
  have hR : (0 : ℝ) < 1 := one_pos
  have hP0 : (0 : ℝ) < 1 := one_pos
  have hn : (1 : ℤ) ≠ 0 := one_ne_zero
  have hV : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  have hP0_lt : (1 : ℝ) < 4 * Real.pi * |((1 : ℤ) : ℝ)| := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    norm_num; linarith
  obtain ⟨u, β, hmin, hsol, hpos, _⟩ := theorem1_part_i hR hP0 hn hP0_lt hV
  have hP_eq : beamPower 1 u = 1 := (isConstrainedMinimizer_iff.mp hmin).2.1
  have hii := theorem1_part_ii hR hP0 hn hV hmin hsol
  have hv0 : potNegMax (0 : ℝ → ℝ) 1 = 0 := by
    apply le_antisymm
    · rw [potNegMax_def]
      refine csSup_le ⟨potNeg (0 : ℝ → ℝ) 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ ?_
      rintro _ ⟨r, _, rfl⟩
      simp [potNeg_def]
    · exact potNegMax_nonneg hR.le hV
  simp only [hv0, one_pow, div_one, sub_zero, Int.cast_one, one_pow, one_mul, mul_one] at hii
  have hw0 : weightedPotPosMax (0 : ℝ → ℝ) 1 = 0 :=
    weightedPotPosMax_eq_zero_of_nonpos hR.le hV fun _ _ ↦ le_rfl
  have hcond : Real.sqrt ((1 : ℝ) ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax (0 : ℝ → ℝ) 1) <
      |((1 : ℤ) : ℝ)| := by
    rw [hw0, add_zero, one_pow, show 1 / (4 * Real.pi ^ 2) = (1 / (2 * Real.pi)) ^ 2 by ring,
      Real.sqrt_sq (by positivity), abs_of_pos (by positivity : (0 : ℝ) < ((1 : ℤ) : ℝ)),
      Int.cast_one, div_lt_one (by positivity)]
    linarith [Real.two_le_pi]
  have hβ_neg : β < 0 := theorem1_part_iii_sqrt hR hP0 hV hn hsol hP_eq hcond
  have hLz : vortexAngularMomentum 1 u 1 β 0 = 1 := by
    rw [vortexAngularMomentum_eq_mul_beamPower hR.le (isVortexSolution_iff.mp hsol).1, hP_eq]
    norm_num
  refine ⟨u, β, hmin, hsol, hpos, hii, hβ_neg, hLz, fun w z hw0_c hw1_c ↦ ?_⟩
  have hnls := isVortexSolution_implies_nls hR hsol hw0_c hw1_c z
  simpa using hnls

/-- Joint non-vacuity for **Theorem 2.1(iv)** (small-power nonexistence): with $R = 1$, $n = 1$,
$V \equiv 0$, $\beta = 0$, the zero solution satisfies all hypotheses and any solution with
$P(u) \le 1/2$ vanishes identically. -/
theorem nonvacuity_theorem1_part_iv :
    (∀ r ∈ Icc (0 : ℝ) 1, r ^ 2 * (potPos (fun _ ↦ (0 : ℝ)) r - 0) < ((1 : ℤ) : ℝ) ^ 2) ∧
    (∀ u : ℝ → ℝ, IsVortexSolution 1 1 (fun _ ↦ (0 : ℝ)) 1 0 u → beamPower 1 u ≤ 1 / 2 →
      ∀ r ∈ Icc (0 : ℝ) 1, u r = 0) :=
  ⟨fun r _ ↦ by
      rw [potPos_def, max_self, sub_self, mul_zero]
      positivity,
    fun _ hsol hP ↦ theorem1_part_iv one_pos continuousOn_const hsol hP fun r _ ↦ by
      rw [potPos_def, max_self, sub_self, mul_zero]
      positivity⟩

/-- Joint non-vacuity for **Theorem 3.4** (saddle-point mountain-pass vortex) together with
`(1.1)`, `(4.8)`, and `(4.7)`: with $R = 1$, $n = 1$, $V \equiv 0$, and prescribed $\beta = 1$,
there is a nontrivial classical solution satisfying `(1.1)` and $L_z = P(u) > 0$. -/
theorem nonvacuity_theorem2_mountainPass :
    ∃ u : ℝ → ℝ,
      IsVortexSolution 1 1 (0 : ℝ → ℝ) 1 1 u ∧
      IsAdmissible 1 u ∧
      (∃ r ∈ Ioo (0 : ℝ) 1, u r ≠ 0) ∧
      (1 / 8 : ℝ) ≤ saddleAction 1 1 (0 : ℝ → ℝ) 1 u ∧
      vortexAngularMomentum 1 u 1 1 0 = beamPower 1 u ∧
      ∀ (w : ℂ) (z : ℝ), 0 < ‖w‖ → ‖w‖ < 1 →
        Complex.I * deriv (fun t : ℝ ↦ vortexWave u 1 1 w t) z +
            Δ (fun x : ℂ ↦ vortexWave u 1 1 x z) w +
            ((‖vortexWave u 1 1 w z‖ ^ 2 : ℂ)) * vortexWave u 1 1 w z = 0 := by
  have hR : (0 : ℝ) < 1 := one_pos
  have hn : (1 : ℤ) ≠ 0 := one_ne_zero
  have hV : ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) := continuousOn_const
  obtain ⟨u, hsol, hadm, hex, hact⟩ :=
    theorem2_of_pot_nonpos hR hn hV (fun _ _ ↦ le_rfl) (zero_le_one' ℝ)
  have hLz : vortexAngularMomentum 1 u 1 1 0 = beamPower 1 u := by
    rw [vortexAngularMomentum_eq_mul_beamPower hR.le (isVortexSolution_iff.mp hsol).1]
    norm_num
  refine ⟨u, hsol, hadm, hex, ?_, hLz, fun w z hw0 hw1 ↦ ?_⟩
  · simpa using hact
  · simpa using isVortexSolution_implies_nls hR hsol hw0 hw1 z

/-- Joint non-vacuity for **Section 4** (defocusing Bessel optical lattice $V(r) = J_1(r)^2$,
negative winding number $n = -2$, $R = 1$, $P_0 = 1$): produces a strictly positive defocusing
solution `(u, β)` satisfying the Bessel--Poincaré bound `(4.6)`, the 2D NLS `(1.1)`, and
$L_z = -2 P(u) = -2$. -/
theorem nonvacuity_defocusing_besselLattice :
    let V : ℝ → ℝ := fun r ↦ (Real.besselJ 1 r) ^ 2
    ∃ (u : ℝ → ℝ) (β : ℝ),
      IsConstrainedMinimizer 1 (-2) V (-1) 1 u ∧
      IsVortexSolution 1 (-2) V (-1) β u ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r) ∧
      β < -((Real.besselJZero 1) ^ 2 + 4 - potPosMax V 1) ∧
      vortexAngularMomentum 1 u (-2) β 0 = -2 ∧
      ∀ (w : ℂ) (z : ℝ), 0 < ‖w‖ → ‖w‖ < 1 →
        Complex.I * deriv (fun t : ℝ ↦ vortexWave u (-2) β w t) z +
            Δ (fun x : ℂ ↦ vortexWave u (-2) β x z) w +
            ((V ‖w‖ : ℂ) - (‖vortexWave u (-2) β w z‖ ^ 2 : ℂ)) * vortexWave u (-2) β w z = 0 := by
  intro V
  have hR : (0 : ℝ) < 1 := one_pos
  have hP0 : (0 : ℝ) < 1 := one_pos
  have hn : (-2 : ℤ) ≠ 0 := by decide
  have hV_ex := defocusing_bessel_lattice_example (zero_le_one' ℝ) 1
  have hV : ContinuousOn V (Icc 0 1) := by
    have heq : V = fun r ↦ (1 : ℝ) * (Real.besselJ 1 (1 * r)) ^ 2 := by
      ext r; simp [V]
    rw [heq]
    exact hV_ex.1.continuousOn
  obtain ⟨u, β, hmin, hsol, hpos⟩ := exists_vortexSolution_defocusing hR hP0 hn hV
  have hP_eq : beamPower 1 u = 1 := (isConstrainedMinimizer_iff.mp hmin).2.1
  have hlt := defocusing_beta_lt_bessel_bound hR hn hV hsol (hP_eq.symm ▸ hP0)
  have hLz : vortexAngularMomentum 1 u (-2) β 0 = -2 := by
    rw [vortexAngularMomentum_eq_mul_beamPower hR.le (isVortexSolution_iff.mp hsol).1, hP_eq]
    norm_num
  refine ⟨u, β, hmin, hsol, hpos, ?_, hLz, fun w z hw0 hw1 ↦ ?_⟩
  · convert hlt using 2; norm_num
  · have hnls := isVortexSolution_implies_nls hR hsol hw0 hw1 z
    simpa [sub_eq_add_neg] using hnls

end Papers.arxiv_1209_1449

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1201_4406.HyperboloidGeometry
public import Papers.arxiv_1201_4406.RadialIntegral
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import PaperLib.Analysis.Wave.HyperbolicMean
import PaperLib.Geometry.Riemannian.DomainPoisson
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Fundamental Solution of the Laplacian on the Hyperboloid Model

Section 3.2 of Howard S. Cohl and Ernie G. Kalnins, *"Fundamental solution of the Laplacian in the
hyperboloid model of hyperbolic geometry"* (`arXiv:1201.4406v1`), establishing the Euclidean
fundamental solution for all dimensions $d \ge 1$, the radial ansatz and local singularity
matching determining the normalization constant $c_0$, and the distributional fundamental solution
of the Laplace–Beltrami operator on $H_R^d$ for all $d \ge 2$ and $R > 0$. All declarations in this
module are proved under standard Lean axioms.

## Main declarations

* `EuclideanOffDiag`, `euclideanGreenRadial`, `euclideanGreenKernel`, `euclideanGreenAt`,
  `IsEuclideanFundamentalSolutionAt`, `contDiffAt_euclideanGreenAt`,
  `laplacian_euclideanGreenAt_eq_zero`, `isEuclideanFundamentalSolutionAt_euclideanGreenAt`:
  Euclidean fundamental solution $\mathcal{G}^d(x, x')$ of $-\Delta$ on $\mathbb{R}^d$ for all
  $1 \le d$.
* `greenNormConst`, `greenNormConst_pos`, `greenNormConst_two`,
  `greenNormConst_mul_toSphere_real_univ`: normalization constant
  $c_0 = \Gamma(d/2) / (2\pi^{d/2})$ and its pairing with the unit sphere area.
* `contMDiffAt_radialAnsatz`, `laplaceBeltrami_radialAnsatz_eq_zero`,
  `tendsto_radialAnsatz_atTop_iff`, `tendsto_radialAnsatz_div_euclideanGreenRadial_iff`:
  off-diagonal smoothness and harmonicity of $c_0 \mathcal{I}_d(d(x, x') / R) + c_1$, vanishing
  at infinity iff $c_1 = 0$, and local singularity matching iff $c_0 = \mathrm{greenNormConst}\ d$.
* `hyperboloidGreenKernel`, `hyperboloidGreenKernel_eq_hyperboloidDist`,
  `hyperboloidGreenKernel_symm`, `hyperboloidGreenKernel_pos`,
  `contMDiffOn_extendByZeroDiagProd_hyperboloidGreenKernel`,
  `laplaceBeltrami_extendByZeroDiag_hyperboloidGreenKernel_eq_zero`,
  `tendsto_hyperboloidGreenKernel_atTop`,
  `locallyIntegrable_extendByZeroDiag_hyperboloidGreenKernel`,
  `isFundamentalSolutionAt_hyperboloidGreenKernel`,
  `isSmoothFundamentalSolution_hyperboloidGreenKernel`:
  Green's kernel $\mathcal{H}_R^d$ on $H_R^d$, positivity, symmetry, decay at infinity, and the
  hyperbolic fundamental solution theorem for all $2 \le d$ and $0 < R$.

## Source correspondence

* `arXiv:1201.4406v1` Section 3.2 (`\label{FunSolLapHd}`):
  * `\label{thmg1n}`: `euclideanGreenRadial`, `euclideanGreenAt`,
    `IsEuclideanFundamentalSolutionAt`, `isEuclideanFundamentalSolutionAt_euclideanGreenAt`.
  * `\label{dfdr}`, `\label{Hdid01}`, `\label{In}`, `\label{Hdid}`: `contMDiffAt_radialAnsatz`,
    `laplaceBeltrami_radialAnsatz_eq_zero`, `tendsto_radialAnsatz_atTop_iff`.
  * `\label{c0gamma}`: `greenNormConst`, `tendsto_radialAnsatz_div_euclideanGreenRadial_iff`.
  * `\label{thmh1d}`: `hyperboloidGreenKernel`, `isFundamentalSolutionAt_hyperboloidGreenKernel`,
    `isSmoothFundamentalSolution_hyperboloidGreenKernel`.
-/

public section

open Filter InnerProductSpace Manifold MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ContDiff InnerProductSpace Laplacian Manifold Real

noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Sph(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "μHyp(" m ")" => riemannianVolume (𝓡 (m + 1)) (HypSpace m)

/-! ### Part 1: Euclidean Fundamental Solution for All `1 ≤ d` -/

/-- Off-diagonal domain `(ℝᵈ × ℝᵈ) \ {(x, x) : x ∈ ℝᵈ}` for the Euclidean Green's function. -/
abbrev EuclideanOffDiag (d : ℕ) := {p : Euc(d) × Euc(d) // p.1 ≠ p.2}

/-- Radial profile of the Euclidean Green's function for `-Δ` on `ℝᵈ`. -/
def euclideanGreenRadial (d : ℕ) (r : ℝ) : ℝ :=
  if d = 2 then (2 * Real.pi)⁻¹ * Real.log r⁻¹
  else Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * ((d : ℝ) - 2)) *
    r ^ (2 - (d : ℝ))

/-- Definitional unfolding of `euclideanGreenRadial`. -/
theorem euclideanGreenRadial_def (d : ℕ) (r : ℝ) :
    euclideanGreenRadial d r = if d = 2 then (2 * Real.pi)⁻¹ * Real.log r⁻¹
      else Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * ((d : ℝ) - 2)) *
        r ^ (2 - (d : ℝ)) := (rfl)

/-- Two-dimensional logarithmic profile `euclideanGreenRadial 2 r = (2π)⁻¹ log r⁻¹`. -/
@[simp] theorem euclideanGreenRadial_two (r : ℝ) :
    euclideanGreenRadial 2 r = (2 * Real.pi)⁻¹ * Real.log r⁻¹ := by
  simp [euclideanGreenRadial_def]

/-- Radial profile formula for `euclideanGreenRadial` when `d ≠ 2`. -/
theorem euclideanGreenRadial_of_ne_two {d : ℕ} (hd : d ≠ 2) (r : ℝ) :
    euclideanGreenRadial d r =
      Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2) * ((d : ℝ) - 2)) *
        r ^ (2 - (d : ℝ)) := by
  simp [euclideanGreenRadial_def, hd]

/-- One-dimensional affine profile `euclideanGreenRadial 1 r = -(1 / 2) * r`. -/
@[simp] theorem euclideanGreenRadial_one (r : ℝ) :
    euclideanGreenRadial 1 r = -(1 / 2 : ℝ) * r := by
  rw [euclideanGreenRadial_of_ne_two (by omega)]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) = √Real.pi := by rw [← Real.sqrt_eq_rpow]
  have hsq : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [Nat.cast_one, Real.Gamma_one_half_eq, hpi, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  field_simp [hsq]; ring

/-- Off-diagonal Euclidean Green's kernel `𝒢^d(x, x')` on `ℝᵈ`. -/
def euclideanGreenKernel (d : ℕ) (p : EuclideanOffDiag d) : ℝ :=
  euclideanGreenRadial d ‖p.1.1 - p.1.2‖

/-- Definitional unfolding of `euclideanGreenKernel`. -/
theorem euclideanGreenKernel_def (d : ℕ) (p : EuclideanOffDiag d) :
    euclideanGreenKernel d p = euclideanGreenRadial d ‖p.1.1 - p.1.2‖ := (rfl)

/-- Symmetry `𝒢^d(x', x) = 𝒢^d(x, x')` of the Euclidean Green's kernel. -/
theorem euclideanGreenKernel_symm (d : ℕ) (p : EuclideanOffDiag d) :
    euclideanGreenKernel d ⟨(p.1.2, p.1.1), p.2.symm⟩ = euclideanGreenKernel d p := by
  simp only [euclideanGreenKernel_def, norm_sub_rev]

/-- Zero-extended slice `x ↦ 𝒢^d(x, x')` of the Euclidean Green's kernel on `ℝᵈ`. -/
def euclideanGreenAt (d : ℕ) (x' x : Euc(d)) : ℝ :=
  if hx : x ≠ x' then euclideanGreenKernel d ⟨(x, x'), hx⟩ else 0

/-- Definitional unfolding of `euclideanGreenAt`. -/
theorem euclideanGreenAt_def (d : ℕ) (x' x : Euc(d)) :
    euclideanGreenAt d x' x = if hx : x ≠ x' then euclideanGreenKernel d ⟨(x, x'), hx⟩ else 0 :=
  (rfl)

/-- Diagonal value of `euclideanGreenAt` vanishes. -/
@[simp] theorem euclideanGreenAt_self (d : ℕ) (x' : Euc(d)) :
    euclideanGreenAt d x' x' = 0 := by
  simp [euclideanGreenAt_def]

/-- Off-diagonal evaluation of `euclideanGreenAt`. -/
theorem euclideanGreenAt_of_ne (d : ℕ) {x' x : Euc(d)} (hx : x ≠ x') :
    euclideanGreenAt d x' x = euclideanGreenKernel d ⟨(x, x'), hx⟩ := by
  simp [euclideanGreenAt_def, hx]

/-- `u : ℝᵈ → ℝ` is a distributional fundamental solution of `-Δ` centered at `x' ∈ ℝᵈ`. -/
def IsEuclideanFundamentalSolutionAt (d : ℕ) (x' : Euc(d)) (u : Euc(d) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
    ∀ φ : Euc(d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, (-Δ φ x) * u x = φ x'

/-- Characterization of `IsEuclideanFundamentalSolutionAt`. -/
@[simp] theorem isEuclideanFundamentalSolutionAt_iff (d : ℕ) (x' : Euc(d)) (u : Euc(d) → ℝ) :
    IsEuclideanFundamentalSolutionAt d x' u ↔ LocallyIntegrable u volume ∧
      ∀ φ : Euc(d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, (-Δ φ x) * u x = φ x' :=
  Iff.rfl

private lemma volume_real_unitBall_eq (d : ℕ) (hd : 1 ≤ d) :
    volume.real (Metric.ball (0 : Euc(d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1; ring

/-- For `3 ≤ d`, `euclideanGreenAt d x' x` coincides everywhere with
`newtonianKernel d (x - x')`. -/
theorem euclideanGreenAt_eq_newtonianKernel {d : ℕ} (hd : 3 ≤ d) (x' x : Euc(d)) :
    euclideanGreenAt d x' x = newtonianKernel d (x - x') := by
  by_cases hx : x = x'
  · subst hx; simp [newtonianKernel_zero]
  · rw [euclideanGreenAt_of_ne d hx, euclideanGreenKernel_def,
      euclideanGreenRadial_of_ne_two (by omega), newtonianKernel_def,
      volume_real_unitBall_eq d (by omega),
      Real.Gamma_add_one (show (d : ℝ) / 2 ≠ 0 by positivity)]
    have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hgam : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd3_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    congr 1; field_simp [hpi, hgam, hd0, hd2]

/-- Canonical linear isometry equivalence `ℝ² ≃ₗᵢ[ℝ] ℂ`. -/
def euclideanTwoEquivComplex : Euc(2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Explicit coordinate formula for `euclideanTwoEquivComplex`. -/
@[simp] theorem euclideanTwoEquivComplex_apply (x : Euc(2)) :
    euclideanTwoEquivComplex x = x 0 + x 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- For `d = 2`, `euclideanGreenAt 2 x' x` coincides everywhere with
`planarNewtonianKernel (euclideanTwoEquivComplex x - euclideanTwoEquivComplex x')`. -/
theorem euclideanGreenAt_two_eq_planarNewtonianKernel (x' x : Euc(2)) :
    euclideanGreenAt 2 x' x =
      planarNewtonianKernel (euclideanTwoEquivComplex x - euclideanTwoEquivComplex x') := by
  by_cases hx : x = x'
  · subst hx; simp [planarNewtonianKernel_zero]
  · rw [euclideanGreenAt_of_ne 2 hx, euclideanGreenKernel_def, euclideanGreenRadial_two,
      planarNewtonianKernel_def, ← map_sub, euclideanTwoEquivComplex.norm_map, Real.log_inv]
    ring

/-- For `d = 1`, `euclideanGreenAt 1 x' x = -(1 / 2) * ‖x - x'‖` everywhere. -/
theorem euclideanGreenAt_one_eq (x' x : Euc(1)) :
    euclideanGreenAt 1 x' x = -(1 / 2 : ℝ) * ‖x - x'‖ := by
  by_cases hx : x = x'
  · subst hx; simp
  · rw [euclideanGreenAt_of_ne 1 hx, euclideanGreenKernel_def, euclideanGreenRadial_one]

/-- Off-diagonal `C^∞` smoothness of `euclideanGreenAt d x'` for every `d : ℕ`. -/
theorem contDiffAt_euclideanGreenAt {d : ℕ} {x' x : Euc(d)} (hx : x ≠ x') :
    ContDiffAt ℝ ∞ (euclideanGreenAt d x') x := by
  have hnorm_sq : ContDiffAt ℝ ∞ (fun y : Euc(d) ↦ ‖y - x'‖ ^ 2) x :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hpos : 0 < ‖x - x'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hnorm : ContDiffAt ℝ ∞ (fun y : Euc(d) ↦ ‖y - x'‖) x :=
    (hnorm_sq.sqrt hpos.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
  have hrad : ContDiffAt ℝ ∞ (euclideanGreenRadial d) ‖x - x'‖ := by
    have hr : ‖x - x'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    by_cases hd2 : d = 2
    · subst hd2
      exact (contDiffAt_const.mul
        ((contDiffAt_id.inv hr).log (inv_ne_zero hr))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall euclideanGreenRadial_two)
    · exact (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (euclideanGreenRadial_of_ne_two hd2))
  refine (hrad.comp x hnorm).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp only [Function.comp_apply, euclideanGreenAt_of_ne d hy, euclideanGreenKernel_def]

private def finOneEquivReal : Euc(1) ≃ₗᵢ[ℝ] ℝ :=
  LinearEquiv.isometryOfInner
    { toFun := fun x ↦ x 0
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      left_inv := fun x ↦ by ext i; obtain rfl := Subsingleton.elim i 0; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun x y ↦ by simp [PiLp.inner_apply]; rfl

/-- Classical harmonicity `Δ (𝒢^d(·, x')) x = 0` off the diagonal (`1 ≤ d`, `x ≠ x'`). -/
theorem laplacian_euclideanGreenAt_eq_zero {d : ℕ} (hd : 1 ≤ d) {x' x : Euc(d)} (hx : x ≠ x') :
    Δ (euclideanGreenAt d x') x = 0 := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd3
  · obtain rfl : d = 1 := by omega
    let e := finOneEquivReal
    have hcomp : euclideanGreenAt 1 x' = (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) ∘ e := by
      ext y
      rw [Function.comp_apply, euclideanGreenAt_one_eq, ← e.norm_map (y - x'), map_sub,
        Real.norm_eq_abs]
    have hne : e x ≠ e x' := e.injective.ne hx
    have hΔ : Δ (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) (e x) = 0 := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) =ᶠ[𝓝 (e x)]
            fun t ↦ -(1 / 2 : ℝ) * (e x' - t) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with t (ht : t < e x')
          rw [abs_of_neg (sub_neg.mpr ht), neg_sub]
        have hd1 : deriv (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) =ᶠ[𝓝 (e x)]
            fun _ ↦ (1 / 2 : ℝ) := by
          filter_upwards [hev.deriv] with t ht
          have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (e x' - s)) (1 / 2 : ℝ) t := by
            simpa using (((hasDerivAt_id t).const_sub (e x')).const_mul (-(1 / 2 : ℝ))).congr_deriv
              (by ring)
          rw [ht, hlin.deriv]
        rw [hd1.deriv_eq, deriv_const]
      · have hev : (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) =ᶠ[𝓝 (e x)]
            fun t ↦ -(1 / 2 : ℝ) * (t - e x') := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with t (ht : e x' < t)
          rw [abs_of_pos (sub_pos.mpr ht)]
        have hd1 : deriv (fun t : ℝ ↦ -(1 / 2 : ℝ) * |t - e x'|) =ᶠ[𝓝 (e x)]
            fun _ ↦ -(1 / 2 : ℝ) := by
          filter_upwards [hev.deriv] with t ht
          have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (s - e x')) (-(1 / 2 : ℝ)) t := by
            simpa using (((hasDerivAt_id t).sub_const (e x')).const_mul (-(1 / 2 : ℝ))).congr_deriv
              (by ring)
          rw [ht, hlin.deriv]
        rw [hd1.deriv_eq, deriv_const]
    rw [hcomp, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, hΔ]
  · have hcomp : euclideanGreenAt 2 x' =
        (fun z : ℂ ↦ planarNewtonianKernel (z - euclideanTwoEquivComplex x')) ∘
          euclideanTwoEquivComplex := funext (euclideanGreenAt_two_eq_planarNewtonianKernel x')
    rw [hcomp, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
    exact laplacian_planarNewtonianKernel_sub
  · rw [show euclideanGreenAt d x' = fun y ↦ newtonianKernel d (y - x') from
        funext (euclideanGreenAt_eq_newtonianKernel (by omega) x')]
    exact laplacian_newtonianKernel_sub d hx

private lemma isEuclideanFundamentalSolutionAt_one (x' : Euc(1)) :
    IsEuclideanFundamentalSolutionAt 1 x' (euclideanGreenAt 1 x') := by
  let e := finOneEquivReal
  refine ⟨?_, fun φ hφ hφc ↦ ?_⟩
  · rw [show euclideanGreenAt 1 x' = fun x ↦ -(1 / 2 : ℝ) * ‖x - x'‖ from
        funext (euclideanGreenAt_one_eq x')]
    exact (continuous_const.mul (continuous_id.sub continuous_const).norm).locallyIntegrable
  · let g : ℝ → ℝ := φ ∘ e.symm
    let a : ℝ := e x'
    have hg : ContDiff ℝ ∞ g := hφ.comp e.symm.contDiff
    have hgc : HasCompactSupport g := hφc.comp_homeomorph e.symm.toHomeomorph
    have hpt : ∀ x : Euc(1), (-Δ φ x) * euclideanGreenAt 1 x' x =
        (-Δ g (e x)) * (-(1 / 2 : ℝ) * |e x - a|) := fun x ↦ by
      have hφ_eq : φ = g ∘ e := by ext y; simp [g]
      rw [euclideanGreenAt_one_eq, ← e.norm_map (x - x'), map_sub, Real.norm_eq_abs]
      conv_lhs => rw [hφ_eq, laplacian_comp_linearIsometryEquiv_right]
      rfl
    have hint_eq : ∫ x : Euc(1), (-Δ φ x) * euclideanGreenAt 1 x' x =
        ∫ t : ℝ, (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|) := by
      simp_rw [hpt]
      exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
        (fun t : ℝ ↦ (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|))
    rw [hint_eq]
    obtain ⟨R₀, hR₀⟩ := hgc.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R₀ (|a| + 1) + 1
    have hM_nn : 0 ≤ M := by positivity
    have hMa_neg : -M < a := by linarith [le_max_right R₀ (|a| + 1), neg_abs_le a]
    have hMa_pos : a < M := by linarith [le_max_right R₀ (|a| + 1), le_abs_self a]
    have hg_zero : ∀ {t : ℝ}, R₀ < |t| → g t = 0 := fun {t} ht ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have hle : |t| ≤ R₀ := by simpa [Real.dist_0_eq_abs] using mem_closedBall.mp (hR₀ hmem)
        linarith
    have hg_nhds : ∀ {t : ℝ}, M ≤ |t| → g =ᶠ[𝓝 t] 0 := fun {t} ht ↦ by
      have hlt : R₀ + 1 / 2 < |t| := by linarith [le_max_left R₀ (|a| + 1)]
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with s
        (hs : R₀ + 1 / 2 < |s|)
      exact hg_zero (by linarith)
    have hd_zero : ∀ {t : ℝ}, M ≤ |t| → g t = 0 ∧ deriv g t = 0 ∧ deriv (deriv g) t = 0 :=
      fun {t} ht ↦ ⟨hg_zero (by linarith [le_max_left R₀ (|a| + 1)]),
        by rw [(hg_nhds ht).deriv_eq]; simp,
        by rw [(hg_nhds ht).deriv.deriv_eq]; simp⟩
    have hΔ_eq : ∀ t : ℝ, Δ g t = deriv (deriv g) t := fun t ↦ by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    have hdg_c1 : ContDiff ℝ 1 (deriv g) :=
      (contDiff_infty_iff_deriv.mp hg).2.of_le (by simp)
    have hd2_cont : Continuous (deriv (deriv g)) := hdg_c1.continuous_deriv (by norm_num)
    have hIoc_eq : ∫ t : ℝ, (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|) =
        ∫ t in (-M)..M, (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hMt : M ≤ |t| := by
        rcases ht with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · exact le_trans hgt.le (le_abs_self t)
      rw [hΔ_eq, (hd_zero hMt).2.2, neg_zero, zero_mul]
    have hcont_Δ : Continuous (fun t : ℝ ↦ (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|)) :=
      ((hd2_cont.congr fun t ↦ (hΔ_eq t).symm).neg).mul
        (continuous_const.mul (continuous_id.sub continuous_const).abs)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_Δ.intervalIntegrable (μ := volume) (-M) a)
      (hcont_Δ.intervalIntegrable (μ := volume) a M)
    have hderiv_g : ∀ t : ℝ, HasDerivAt g (deriv g t) t :=
      fun t ↦ (hg.differentiable (by simp) t).hasDerivAt
    have hderiv_dg : ∀ t : ℝ, HasDerivAt (deriv g) (deriv (deriv g) t) t :=
      fun t ↦ (hdg_c1.differentiable one_ne_zero t).hasDerivAt
    have hint_L : ∫ t in (-M)..a, (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|) = (1 / 2 : ℝ) * g a := by
      let F₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ((a - t) * deriv g t + g t)
      have hdF₁ : ∀ t ∈ Set.uIcc (-M) a,
          HasDerivAt F₁ ((1 / 2 : ℝ) * ((a - t) * deriv (deriv g) t)) t := fun t _ ↦
        ((((((hasDerivAt_id' t).const_sub a).mul (hderiv_dg t)).add (hderiv_g t)).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring))
      have hcongr : Set.EqOn (fun t ↦ (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|))
          (fun t ↦ (1 / 2 : ℝ) * ((a - t) * deriv (deriv g) t)) (Set.Ioc (-M) a) := fun t ht ↦ by
        dsimp only; rw [hΔ_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]; ring
      have hci : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * ((a - t) * deriv (deriv g) t)) :=
        continuous_const.mul ((continuous_const.sub continuous_id).mul hd2_cont)
      rw [intervalIntegral.integral_of_le hMa_neg.le,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hMa_neg.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
          hdF₁ (hci.intervalIntegrable (μ := volume) (-M) a)]
      have hmM := hd_zero (show M ≤ |-M| by rw [abs_neg, abs_of_nonneg hM_nn])
      simp [F₁, hmM.1, hmM.2.1]
    have hint_R : ∫ t in a..M, (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|) = (1 / 2 : ℝ) * g a := by
      let F₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ((t - a) * deriv g t - g t)
      have hdF₂ : ∀ t ∈ Set.uIcc a M,
          HasDerivAt F₂ ((1 / 2 : ℝ) * ((t - a) * deriv (deriv g) t)) t := fun t _ ↦
        ((((((hasDerivAt_id' t).sub_const a).mul (hderiv_dg t)).sub (hderiv_g t)).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring))
      have hcongr : Set.EqOn (fun t ↦ (-Δ g t) * (-(1 / 2 : ℝ) * |t - a|))
          (fun t ↦ (1 / 2 : ℝ) * ((t - a) * deriv (deriv g) t)) (Set.Ioc a M) := fun t ht ↦ by
        dsimp only; rw [hΔ_eq, abs_of_pos (sub_pos.mpr ht.1)]; ring
      have hci : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * ((t - a) * deriv (deriv g) t)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).mul hd2_cont)
      rw [intervalIntegral.integral_of_le hMa_pos.le,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hMa_pos.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
          hdF₂ (hci.intervalIntegrable (μ := volume) a M)]
      have hpM := hd_zero (le_abs_self M)
      simp [F₂, hpM.1, hpM.2.1]
    rw [hIoc_eq, ← hsplit, hint_L, hint_R]
    have hga : g a = φ x' := by simp [g, a]
    linarith

/-- Euclidean fundamental solution theorem for `-Δ` on `ℝᵈ` for all `1 ≤ d`. -/
theorem isEuclideanFundamentalSolutionAt_euclideanGreenAt {d : ℕ} (hd : 1 ≤ d)
    (x' : Euc(d)) : IsEuclideanFundamentalSolutionAt d x' (euclideanGreenAt d x') := by
  rcases lt_trichotomy d 2 with hd1 | rfl | hd3
  · obtain rfl : d = 1 := by omega
    exact isEuclideanFundamentalSolutionAt_one x'
  · let e₂ := euclideanTwoEquivComplex
    have hcomp : euclideanGreenAt 2 x' =
        (fun z : ℂ ↦ planarNewtonianKernel (z - e₂ x')) ∘ e₂ :=
      funext (euclideanGreenAt_two_eq_planarNewtonianKernel x')
    have hloc_c : LocallyIntegrable (fun z : ℂ ↦ planarNewtonianKernel (z - e₂ x')) volume := by
      let t : ℂ ≃ₜ ℂ := Homeomorph.addRight (-e₂ x')
      have hmap_t : Measure.map t (volume : Measure ℂ) = volume := by
        simpa [t] using (measurePreserving_add_right (volume : Measure ℂ) (-e₂ x')).map_eq
      have h1 : LocallyIntegrable planarNewtonianKernel (Measure.map t volume) := by
        rw [hmap_t]; exact locallyIntegrable_planarNewtonianKernel
      simpa [t, Function.comp_def, sub_eq_add_neg] using (locallyIntegrable_map_homeomorph t).mp h1
    have hloc : LocallyIntegrable (euclideanGreenAt 2 x') volume := by
      rw [hcomp]
      have h1 : LocallyIntegrable (fun z : ℂ ↦ planarNewtonianKernel (z - e₂ x'))
          (Measure.map e₂.toHomeomorph volume) := by
        rw [show Measure.map e₂.toHomeomorph (volume : Measure (Euc(2))) = volume from
          e₂.measurePreserving.map_eq]
        exact hloc_c
      exact (locallyIntegrable_map_homeomorph e₂.toHomeomorph).mp h1
    refine ⟨hloc, fun φ hφ hφc ↦ ?_⟩
    let g : ℂ → ℝ := φ ∘ e₂.symm
    have hg : ContDiff ℝ 2 g := (hφ.of_le (by simp)).comp e₂.symm.contDiff
    have hgc : HasCompactSupport g := hφc.comp_homeomorph e₂.symm.toHomeomorph
    have hpt : ∀ x : Euc(2), (-Δ φ x) * euclideanGreenAt 2 x' x =
        (-Δ g (e₂ x)) * planarNewtonianKernel (e₂ x - e₂ x') := fun x ↦ by
      have hφ_eq : φ = g ∘ e₂ := by ext y; simp [g]
      rw [euclideanGreenAt_two_eq_planarNewtonianKernel]
      conv_lhs => rw [hφ_eq, laplacian_comp_linearIsometryEquiv_right]
      rfl
    have hint_eq : ∫ x : Euc(2), (-Δ φ x) * euclideanGreenAt 2 x' x =
        ∫ z : ℂ, (-Δ g z) * planarNewtonianKernel (z - e₂ x') := by
      simp_rw [hpt]
      exact e₂.measurePreserving.integral_comp e₂.toHomeomorph.measurableEmbedding
        (fun z : ℂ ↦ (-Δ g z) * planarNewtonianKernel (z - e₂ x'))
    rw [hint_eq]
    simp_rw [neg_mul, integral_neg, integral_laplacian_mul_planarNewtonianKernel_sub hg hgc (e₂ x')]
    simp [g]
  · have heq : euclideanGreenAt d x' = fun x ↦ newtonianKernel d (x - x') :=
      funext (euclideanGreenAt_eq_newtonianKernel hd3 x')
    have hloc : LocallyIntegrable (euclideanGreenAt d x') volume := by
      rw [heq]
      let t : Euc(d) ≃ₜ Euc(d) := Homeomorph.addRight (-x')
      have hmap_t : Measure.map t (volume : Measure (Euc(d))) = volume := by
        simpa [t] using (measurePreserving_add_right (volume : Measure (Euc(d))) (-x')).map_eq
      have h1 : LocallyIntegrable (newtonianKernel d) (Measure.map t volume) := by
        rw [hmap_t]; exact locallyIntegrable_newtonianKernel d
      simpa [t, Function.comp_def, sub_eq_add_neg] using (locallyIntegrable_map_homeomorph t).mp h1
    refine ⟨hloc, fun φ hφ hφc ↦ ?_⟩
    rw [heq]
    simp_rw [neg_mul, integral_neg,
      integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega)
        (hφ.of_le (by simp)) hφc x', neg_neg]

/-! ### Part 2: Normalization Constant `c₀` and Local Singularity Matching -/

/-- Normalization constant `c₀ = Γ(d/2) / (2π^{d/2})` for the Green's function on `H_R^d`. -/
def greenNormConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))

/-- Definitional unfolding of `greenNormConst`. -/
theorem greenNormConst_def (d : ℕ) :
    greenNormConst d = Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2)) := (rfl)

/-- Strict positivity of `greenNormConst d` for all `1 ≤ d`. -/
theorem greenNormConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < greenNormConst d := by
  rw [greenNormConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))

/-- Two-dimensional normalization constant `greenNormConst 2 = (2π)⁻¹`. -/
@[simp] theorem greenNormConst_two : greenNormConst 2 = (2 * Real.pi)⁻¹ := by
  rw [greenNormConst_def]; norm_num [Real.Gamma_one, Real.rpow_one]

/-- Exact reciprocity `c₀ * |S^{d-1}| = 1` with the unit hypersphere measure. -/
theorem greenNormConst_mul_toSphere_real_univ {d : ℕ} (hd : 1 ≤ d) :
    greenNormConst d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ = 1 := by
  have hvol := TauCeti.toSphere_volume_apply_univ (E := Euc(d))
  rw [finrank_euclideanSpace_fin] at hvol
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), greenNormConst_def]
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hgam : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hpi, hgam]

private lemma euclideanGreenRadial_eq_greenNormConst_div {d : ℕ} (hd2 : d ≠ 2) (r : ℝ) :
    euclideanGreenRadial d r = greenNormConst d / ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) := by
  rw [euclideanGreenRadial_of_ne_two hd2, greenNormConst_def, div_div]

/-- Off-diagonal `C^∞` smoothness of the radial ansatz `c₀ * ℐ_d(d(x, x') / R) + c₁` on `H_R^d`. -/
theorem contMDiffAt_radialAnsatz {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (c₀ c₁ : ℝ)
    {x' x : HyperboloidModel d R hR} (hx : x ≠ x') :
    ContMDiffAt (𝓡 d) 𝓘(ℝ) ∞
      (fun z ↦ c₀ * radialIntegral d (hyperboloidDist hR z x' / R) + c₁) x := by
  have hpos : hyperboloidDist hR x' x / R ∈ Set.Ioi (0 : ℝ) :=
    div_pos ((hyperboloidDist_pos_iff hR).mpr hx.symm) hR
  have hI : ContDiffAt ℝ ∞ (radialIntegral d) (hyperboloidDist hR x' x / R) :=
    (contDiffOn_radialIntegral hd).contDiffAt (isOpen_Ioi.mem_nhds hpos)
  have hdist : ContMDiffAt (𝓡 d) 𝓘(ℝ) ∞ (fun z ↦ hyperboloidDist hR x' z / R) x :=
    (contMDiffAt_hyperboloidDist_right hR hx).div_const R
  have hg : ContDiffAt ℝ ∞ (fun t ↦ c₀ * radialIntegral d t + c₁)
      (hyperboloidDist hR x' x / R) :=
    (contDiffAt_const.mul hI).add contDiffAt_const
  exact (hg.contMDiffAt.comp x hdist).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp [hyperboloidDist_comm])

/-- Off-diagonal harmonicity of the radial ansatz `c₀ * ℐ_d(d(x, x') / R) + c₁` on `H_R^d`. -/
theorem laplaceBeltrami_radialAnsatz_eq_zero {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (c₀ c₁ : ℝ) {x' x : HyperboloidModel d R hR} (hx : x ≠ x') :
    laplaceBeltrami (𝓡 d)
      (fun z ↦ c₀ * radialIntegral d (hyperboloidDist hR z x' / R) + c₁) x = 0 := by
  let g : ℝ → ℝ := fun t ↦ c₀ * radialIntegral d t + c₁
  let r : ℝ := hyperboloidDist hR x' x / R
  have hr : 0 < r := div_pos ((hyperboloidDist_pos_iff hR).mpr hx.symm) hR
  have hI : ContDiffAt ℝ ∞ (radialIntegral d) r :=
    (contDiffOn_radialIntegral hd).contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hg : ContDiffAt ℝ 2 g r := ((contDiffAt_const.mul hI).add contDiffAt_const).of_le (by simp)
  have heq_fn : (fun z ↦ c₀ * radialIntegral d (hyperboloidDist hR z x' / R) + c₁) =
      fun z ↦ g (hyperboloidDist hR x' z / R) := by
    ext z; simp [g, hyperboloidDist_comm]
  rw [heq_fn, laplaceBeltrami_radial_hyperboloidModel hR x' hx hg]
  have hdg : deriv g =ᶠ[𝓝 r] fun t ↦ c₀ * deriv (radialIntegral d) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    have hdiff := (hasDerivAt_radialIntegral hd ht).differentiableAt
    exact ((hdiff.hasDerivAt.const_mul c₀).add_const c₁).deriv
  have hI2 : ContDiffAt ℝ 2 (radialIntegral d) r := hI.of_le (by simp)
  have hdI : DifferentiableAt ℝ (deriv (radialIntegral d)) r :=
    (hI2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2 : deriv (deriv g) r = c₀ * deriv (deriv (radialIntegral d)) r := by
    rw [hdg.deriv_eq, deriv_const_mul _ hdI]
  rw [hdg.eq_of_nhds, hd2, ← Real.coth_def r]
  linear_combination (R⁻¹ ^ 2 * c₀) * radialHarmonicODE_radialIntegral hd hr

/-- Vanishing at infinity of the radial ansatz iff the additive constant `c₁` is zero. -/
theorem tendsto_radialAnsatz_atTop_iff {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (c₀ c₁ : ℝ) :
    Tendsto (fun ρ ↦ c₀ * radialIntegral d (ρ / R) + c₁) atTop (𝓝 0) ↔ c₁ = 0 := by
  have ht : Tendsto (fun ρ ↦ c₀ * radialIntegral d (ρ / R) + c₁) atTop (𝓝 c₁) := by
    simpa using ((tendsto_radialIntegral_atTop hd).comp
      (tendsto_id.atTop_div_const hR)).const_mul c₀ |>.add_const c₁
  exact ⟨fun h ↦ tendsto_nhds_unique ht h, fun hc₁ ↦ by simpa [hc₁] using ht⟩

/-- Exact local Euclidean singularity matching at `x = x'` uniquely determines
`c₀ = greenNormConst d` for all `2 ≤ d` and `0 < R`. -/
theorem tendsto_radialAnsatz_div_euclideanGreenRadial_iff {d : ℕ} (hd : 2 ≤ d) {R : ℝ}
    (hR : 0 < R) (c₀ : ℝ) :
    Tendsto (fun r ↦ (c₀ / R ^ (d - 2) * radialIntegral d (r / R)) / euclideanGreenRadial d r)
      (𝓝[>] 0) (𝓝 1) ↔ c₀ = greenNormConst d := by
  have hdiv_zero : Tendsto (fun r : ℝ ↦ r / R) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_div] using
      ((continuous_id.div_const R).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun r : ℝ ↦ r / R) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hdiv_zero, Filter.eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ div_pos hr hR⟩
  have hnorm_pos : 0 < greenNormConst d := greenNormConst_pos (by omega)
  suffices htot : Tendsto
      (fun r ↦ (c₀ / R ^ (d - 2) * radialIntegral d (r / R)) / euclideanGreenRadial d r)
      (𝓝[>] 0) (𝓝 (c₀ / greenNormConst d)) by
    exact ⟨fun h ↦ (div_eq_one_iff_eq hnorm_pos.ne').mp (tendsto_nhds_unique htot h),
      fun h ↦ by subst h; simpa [div_self hnorm_pos.ne'] using htot⟩
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hlog_ratio : Tendsto (fun r : ℝ ↦ (-Real.log (r / R)) / (-Real.log r))
        (𝓝[>] 0) (𝓝 1) := by
      have hinv : Tendsto (fun r : ℝ ↦ (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
      have hsub : Tendsto (fun r : ℝ ↦ 1 - Real.log R * (Real.log r)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa using (hinv.const_mul (Real.log R)).const_sub (1 : ℝ)
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      have hlog_ne : Real.log r ≠ 0 := (Real.log_neg hr.1 hr.2).ne
      rw [Real.log_div hr.1.ne' hR.ne']; field_simp [hlog_ne]
    have hprod := ((tendsto_radialIntegral_two_div_neg_log.comp hdiv).mul hlog_ratio).const_mul
      (c₀ / greenNormConst 2)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hR)] with r hr
    have hlog_ne : Real.log r ≠ 0 := (Real.log_neg hr.1 (hr.2.trans_le (min_le_left _ _))).ne
    have hlog_div_ne : Real.log (r / R) ≠ 0 :=
      (Real.log_neg (div_pos hr.1 hR) ((div_lt_one hR).mpr (hr.2.trans_le (min_le_right _ _)))).ne
    dsimp only [Function.comp_apply]
    rw [Nat.sub_self, pow_zero, div_one, euclideanGreenRadial_two, greenNormConst_two,
      Real.log_inv]
    field_simp [Real.pi_ne_zero, hlog_ne, hlog_div_ne]
  · have hprod := ((tendsto_mul_pow_radialIntegral hd3).comp hdiv).const_mul
      (c₀ / greenNormConst d)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd3_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
    have hd_sub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
    have hr_pow : r ^ (2 - (d : ℝ)) = (r ^ (d - 2))⁻¹ := by
      rw [show (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) by linarith [hd_sub],
        Real.rpow_neg hr.le, Real.rpow_natCast]
    dsimp only [Function.comp_apply]
    rw [euclideanGreenRadial_eq_greenNormConst_div (by omega), hr_pow, div_pow, hd_sub]
    field_simp [hnorm_pos.ne', hd2_ne, (pow_pos hR (d - 2)).ne', (pow_pos hr (d - 2)).ne']

/-! ### Part 3: Hyperbolic Green's Function `ℋ_R^d` and Theorem 3.1 -/

/-- The canonical hyperbolic Green's function `ℋ_R^d(x, x')` on `HyperboloidOffDiag d R hR`. -/
def hyperboloidGreenKernel (d : ℕ) {R : ℝ} (hR : 0 < R) (p : HyperboloidOffDiag d R hR) : ℝ :=
  greenNormConst d / R ^ (d - 2) *
    radialIntegral d (unitGeodesicDist (hyperboloidToUnit hR p.1.1) (hyperboloidToUnit hR p.1.2))

/-- Definitional unfolding of `hyperboloidGreenKernel`. -/
theorem hyperboloidGreenKernel_def (d : ℕ) {R : ℝ} (hR : 0 < R)
    (p : HyperboloidOffDiag d R hR) :
    hyperboloidGreenKernel d hR p = greenNormConst d / R ^ (d - 2) *
      radialIntegral d
        (unitGeodesicDist (hyperboloidToUnit hR p.1.1) (hyperboloidToUnit hR p.1.2)) := (rfl)

/-- Geodesic-distance formula `ℋ_R^d(x, x') = c₀ / R^{d-2} * ℐ_d(d(x, x') / R)`. -/
theorem hyperboloidGreenKernel_eq_hyperboloidDist (d : ℕ) {R : ℝ} (hR : 0 < R)
    (p : HyperboloidOffDiag d R hR) :
    hyperboloidGreenKernel d hR p =
      greenNormConst d / R ^ (d - 2) * radialIntegral d (hyperboloidDist hR p.1.1 p.1.2 / R) := by
  rw [hyperboloidGreenKernel_def, unitGeodesicDist_toUnit]

/-- Symmetry `ℋ_R^d(x', x) = ℋ_R^d(x, x')` of the hyperbolic Green's kernel. -/
theorem hyperboloidGreenKernel_symm (d : ℕ) {R : ℝ} (hR : 0 < R)
    (p : HyperboloidOffDiag d R hR) :
    hyperboloidGreenKernel d hR ⟨(p.1.2, p.1.1), p.2.symm⟩ = hyperboloidGreenKernel d hR p := by
  simp only [hyperboloidGreenKernel_eq_hyperboloidDist, hyperboloidDist_comm]

/-- Strict positivity `0 < ℋ_R^d(x, x')` on `HyperboloidOffDiag d R hR` for `2 ≤ d`. -/
theorem hyperboloidGreenKernel_pos {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (p : HyperboloidOffDiag d R hR) : 0 < hyperboloidGreenKernel d hR p := by
  rw [hyperboloidGreenKernel_eq_hyperboloidDist]
  exact mul_pos (div_pos (greenNormConst_pos (by omega)) (pow_pos hR _))
    (radialIntegral_pos hd (div_pos ((hyperboloidDist_pos_iff hR).mpr p.2) hR))

/-- Off-diagonal joint `C^∞` smoothness of `extendByZeroDiagProd (hyperboloidGreenKernel d hR)`. -/
theorem contMDiffOn_extendByZeroDiagProd_hyperboloidGreenKernel {d : ℕ} (hd : 2 ≤ d) {R : ℝ}
    (hR : 0 < R) :
    ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞
      (extendByZeroDiagProd (hyperboloidGreenKernel d hR)) {p | p.1 ≠ p.2} := by
  let H_ext : HyperboloidModel d R hR × HyperboloidModel d R hR → ℝ :=
    fun p ↦ greenNormConst d / R ^ (d - 2) * radialIntegral d (hyperboloidDist hR p.1 p.2 / R)
  refine (contMDiffOn_extendByZeroDiagProd_iff _).mpr ⟨H_ext, ?_, fun p ↦ ?_⟩
  · refine contMDiffOn_const.mul ?_
    have hdist : ContMDiffOn ((𝓡 d).prod (𝓡 d)) 𝓘(ℝ) ∞
        (fun p : HyperboloidModel d R hR × HyperboloidModel d R hR ↦ hyperboloidDist hR p.1 p.2 / R)
        {p | p.1 ≠ p.2} :=
      (contMDiffOn_hyperboloidDist_offDiag hR).div_const R
    exact ContMDiffOn.comp (g := radialIntegral d) (contDiffOn_radialIntegral hd).contMDiffOn
      hdist fun p hp ↦ div_pos ((hyperboloidDist_pos_iff hR).mpr hp) hR
  · exact hyperboloidGreenKernel_eq_hyperboloidDist d hR p

/-- Off-diagonal harmonicity `Δ (ℋ_R^d(·, x')) x = 0` for `x ≠ x'` (`2 ≤ d`, `0 < R`). -/
theorem laplaceBeltrami_extendByZeroDiag_hyperboloidGreenKernel_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR : 0 < R) {x' x : HyperboloidModel d R hR} (hx : x ≠ x') :
    laplaceBeltrami (𝓡 d) (extendByZeroDiag (hyperboloidGreenKernel d hR) x') x = 0 := by
  let u : HyperboloidModel d R hR → ℝ :=
    fun z ↦ greenNormConst d / R ^ (d - 2) * radialIntegral d (hyperboloidDist hR z x' / R) + 0
  have hev : extendByZeroDiag (hyperboloidGreenKernel d hR) x' =ᶠ[𝓝 x] u := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    rw [extendByZeroDiag_of_ne _ hz, hyperboloidGreenKernel_eq_hyperboloidDist]
    simp [u]
  have hu_sm : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 u x :=
    (contMDiffAt_radialAnsatz hd hR (greenNormConst d / R ^ (d - 2)) 0 hx).of_le (by simp)
  have hu_ext_sm : ContMDiffAt (𝓡 d) 𝓘(ℝ) 2
      (extendByZeroDiag (hyperboloidGreenKernel d hR) x') x :=
    hu_sm.congr_of_eventuallyEq hev
  rw [laplaceBeltrami_congr_of_eventuallyEq hev hu_ext_sm hu_sm,
    laplaceBeltrami_radialAnsatz_eq_zero hd hR _ 0 hx]

/-- Decay at infinity `lim_{d(x, x') → ∞} ℋ_R^d(x, x') = 0` for `2 ≤ d` and `0 < R`. -/
theorem tendsto_hyperboloidGreenKernel_atTop {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (x' : HyperboloidModel d R hR) :
    Tendsto (extendByZeroDiag (hyperboloidGreenKernel d hR) x')
      (Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop) (𝓝 0) := by
  have htc : Tendsto (fun x : HyperboloidModel d R hR ↦ hyperboloidDist hR x x')
      (Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun x : HyperboloidModel d R hR ↦
      greenNormConst d / R ^ (d - 2) * radialIntegral d (hyperboloidDist hR x x' / R))
      (Filter.comap (fun x ↦ hyperboloidDist hR x x') atTop) (𝓝 0) := by
    simpa using ((tendsto_radialIntegral_atTop hd).comp
      (htc.atTop_div_const hR)).const_mul (greenNormConst d / R ^ (d - 2))
  refine hlim.congr' ?_
  filter_upwards [htc.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [extendByZeroDiag_of_ne _ ((hyperboloidDist_pos_iff hR).mp hx),
    hyperboloidGreenKernel_eq_hyperboloidDist]

private noncomputable def unitRadial (m : ℕ) (y₀ y : HypSpace m) : ℝ :=
  ({y₀}ᶜ : Set (HypSpace m)).indicator (fun z ↦ radialIntegral (m + 1) (hypDist y₀ z)) y

private lemma unitRadial_of_ne {m : ℕ} {y₀ y : HypSpace m} (hy : y ≠ y₀) :
    unitRadial m y₀ y = radialIntegral (m + 1) (hypDist y₀ y) :=
  indicator_of_mem hy _

private lemma unitRadial_self {m : ℕ} (y₀ : HypSpace m) : unitRadial m y₀ y₀ = 0 :=
  indicator_of_notMem (not_not.mpr rfl) _

private lemma locallyIntegrable_unitRadial {m : ℕ} (hm : 1 ≤ m) (y₀ : HypSpace m) :
    LocallyIntegrable (unitRadial m y₀) μHyp(m) := by
  have hu₀_cont : ContinuousOn (unitRadial m y₀) ({y₀}ᶜ : Set (HypSpace m)) := by
    refine ContinuousOn.congr (f := fun z ↦ radialIntegral (m + 1) (hypDist y₀ z))
      (fun y hy ↦ ?_) (fun y hy ↦ unitRadial_of_ne hy)
    have hI := ((contDiffOn_radialIntegral (by omega : 2 ≤ m + 1)).contDiffAt
      (isOpen_Ioi.mem_nhds (hypDist_pos_iff.mpr (Ne.symm hy)))).continuousAt
    exact (hI.comp (continuous_hypDist_right y₀).continuousAt).continuousWithinAt
  have hu₀_meas : Measurable (unitRadial m y₀) :=
    hu₀_cont.measurable_of_countable_compl
      (by simpa only [compl_compl] using countable_singleton y₀)
  intro x
  let B : ℝ := hypDist y₀ x + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (hypDist_nonneg y₀ x) zero_lt_one
  have hx_mem : hypBall y₀ (ENNReal.ofReal B) ∈ 𝓝 x :=
    (isOpen_hypBall y₀ _).mem_nhds
      ((mem_hypBall_iff y₀ x _).mpr ((ENNReal.ofReal_lt_ofReal_iff hB).mpr (by linarith)))
  refine ⟨hypBall y₀ (ENNReal.ofReal B), hx_mem, ?_⟩
  rw [← integrable_indicator_iff (isOpen_hypBall y₀ (ENNReal.ofReal B)).measurableSet]
  let f := (hypBall y₀ (ENNReal.ofReal B)).indicator (unitRadial m y₀)
  have hf_meas : Measurable f := hu₀_meas.indicator (isOpen_hypBall y₀ _).measurableSet
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ by
    dsimp only [f]
    by_cases hy : y ∈ hypBall y₀ (ENNReal.ofReal B)
    · rw [indicator_of_mem hy]
      by_cases hne : y = y₀
      · simp [hne, unitRadial_self]
      · rw [unitRadial_of_ne hne]
        exact (radialIntegral_pos (by omega) (hypDist_pos_iff.mpr (Ne.symm hne))).le
    · rw [indicator_of_notMem hy]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : (fun y ↦ ‖f y‖ₑ) = fun y ↦ ENNReal.ofReal (f y) := by
    ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn y)]
  rw [hnorm_eq, lintegral_hypSpace_eq_polar y₀ (F := fun y ↦ ENNReal.ofReal (f y))
    (ENNReal.continuous_ofReal.measurable.comp hf_meas)]
  let S := Sph(m + 1)
  have hinner : Set.EqOn
      (fun r ↦ (∫⁻ θ : S, ENNReal.ofReal (f (hypPolarAt y₀ r θ)) ∂volume.toSphere) *
        ENNReal.ofReal (Real.sinh r ^ m))
      (fun r ↦ (volume : Measure (Euc(m + 1))).toSphere Set.univ *
        (Set.Ioo 0 B).indicator
          (fun t ↦ ENNReal.ofReal (Real.sinh t ^ m * radialIntegral (m + 1) t)) r)
      (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    have hne : ∀ θ : S, hypPolarAt y₀ r θ ≠ y₀ := fun θ h ↦ by
      have hd0 := congrArg (hypDist y₀) h
      rw [hypDist_hypPolarAt hr.le, hypDist_self] at hd0; linarith
    by_cases hrB : r < B
    · have hmem : ∀ θ : S, hypPolarAt y₀ r θ ∈ hypBall y₀ (ENNReal.ofReal B) := fun θ ↦
        (hypPolarAt_mem_hypBall_iff hr.le θ _).mpr ((ENNReal.ofReal_lt_ofReal_iff hB).mpr hrB)
      have hval : ∀ θ : S, ENNReal.ofReal (f (hypPolarAt y₀ r θ)) =
          ENNReal.ofReal (radialIntegral (m + 1) r) := fun θ ↦ by
        simp [f, indicator_of_mem (hmem θ), unitRadial_of_ne (hne θ), hypDist_hypPolarAt hr.le]
      dsimp only
      have hθ_eq : ∫⁻ θ : S, ENNReal.ofReal (f (hypPolarAt y₀ r θ)) ∂volume.toSphere =
          ENNReal.ofReal (radialIntegral (m + 1) r) *
            (volume : Measure (Euc(m + 1))).toSphere Set.univ := by
        simp_rw [hval]; exact lintegral_const _
      rw [hθ_eq, indicator_of_mem (show r ∈ Set.Ioo 0 B from ⟨hr, hrB⟩),
        ENNReal.ofReal_mul (pow_nonneg (Real.sinh_pos_iff.mpr hr).le m)]
      ring
    · have hnot : ∀ θ : S, hypPolarAt y₀ r θ ∉ hypBall y₀ (ENNReal.ofReal B) := fun θ h ↦
        hrB ((ENNReal.ofReal_lt_ofReal_iff hB).mp ((hypPolarAt_mem_hypBall_iff hr.le θ _).mp h))
      have hval : ∀ θ : S, ENNReal.ofReal (f (hypPolarAt y₀ r θ)) = 0 := fun θ ↦ by
        simp [f, indicator_of_notMem (hnot θ)]
      have hIoo_not : r ∉ Set.Ioo 0 B := fun h ↦ hrB h.2
      dsimp only
      have hθ_eq : ∫⁻ θ : S, ENNReal.ofReal (f (hypPolarAt y₀ r θ)) ∂volume.toSphere = 0 := by
        simp_rw [hval]; exact lintegral_zero
      rw [hθ_eq, zero_mul, indicator_of_notMem hIoo_not, mul_zero]
  have hsph_lt : (volume : Measure (Euc(m + 1))).toSphere Set.univ < ⊤ := by
    rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_const_mul' _ _ hsph_lt.ne]
  have hint_Ioc := integrableOn_sinh_pow_mul_radialIntegral_Ioc (by omega : 2 ≤ m + 1) B
  have hfin_Ioc : ∫⁻ r in Set.Ioc 0 B, ENNReal.ofReal (Real.sinh r ^ m * radialIntegral (m + 1) r) <
      ⊤ := by
    have hcongr : Set.EqOn
        (fun r ↦ ENNReal.ofReal (Real.sinh r ^ m * radialIntegral (m + 1) r))
        (fun r ↦ ‖Real.sinh r ^ m * radialIntegral (m + 1) r‖ₑ) (Set.Ioc 0 B) := fun r hr ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
        (pow_nonneg (Real.sinh_pos_iff.mpr hr.1).le m) (radialIntegral_pos (by omega) hr.1).le)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    exact hint_Ioc.2
  have hfin_Ioo : ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioo 0 B).indicator
      (fun t ↦ ENNReal.ofReal (Real.sinh t ^ m * radialIntegral (m + 1) t)) r < ⊤ := by
    rw [setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact lt_of_le_of_lt (lintegral_mono_set Set.Ioo_subset_Ioc_self) hfin_Ioc
  exact ENNReal.mul_lt_top hsph_lt hfin_Ioo

private lemma extendByZeroDiag_comp_toHypSpace_symm {m₀ : ℕ} (hd1 : 1 ≤ m₀ + 2) {R : ℝ}
    (hR : 0 < R) (x' : HyperboloidModel (m₀ + 2) R hR) :
    (fun y : HypSpace ((m₀ + 2) - 1) ↦
      extendByZeroDiag (hyperboloidGreenKernel (m₀ + 2) hR) x' ((toHypSpace hd1 hR).symm y)) =
      (greenNormConst (m₀ + 2) / R ^ m₀) • unitRadial ((m₀ + 2) - 1) (toHypSpace hd1 hR x') := by
  let y₀ : HypSpace ((m₀ + 2) - 1) := toHypSpace hd1 hR x'
  ext y; by_cases hy : y = y₀
  · subst hy; simp [y₀, unitRadial_self]
  · have hne : (toHypSpace hd1 hR).symm y ≠ x' := fun h ↦ hy (by
      simpa [y₀] using congrArg (toHypSpace hd1 hR) h)
    rw [extendByZeroDiag_of_ne _ hne, hyperboloidGreenKernel_eq_hyperboloidDist]
    dsimp only
    rw [hyperboloidDist_eq_mul_hypDist hR hd1, (toHypSpace hd1 hR).apply_symm_apply,
      mul_div_cancel_left₀ _ hR.ne', hypDist_comm, Pi.smul_apply, smul_eq_mul,
      unitRadial_of_ne hy, show m₀ + 2 - 2 = m₀ by omega]
    have hr : radialIntegral (m₀ + 2) (hypDist y₀ y) =
        radialIntegral ((m₀ + 2 - 1) + 1) (hypDist y₀ y) :=
      congrArg (fun k ↦ radialIntegral k (hypDist y₀ y)) (by omega)
    change greenNormConst (m₀ + 2) / R ^ m₀ * radialIntegral (m₀ + 2) (hypDist y₀ y) =
      greenNormConst (m₀ + 2) / R ^ m₀ * radialIntegral ((m₀ + 2 - 1) + 1) (hypDist y₀ y)
    rw [hr]

/-- Local integrability of `extendByZeroDiag (hyperboloidGreenKernel d hR) x'` on `H_R^d`
(`2 ≤ d`, `0 < R`). -/
theorem locallyIntegrable_extendByZeroDiag_hyperboloidGreenKernel {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR : 0 < R) (x' : HyperboloidModel d R hR) :
    LocallyIntegrable (extendByZeroDiag (hyperboloidGreenKernel d hR) x')
      (riemannianVolume (𝓡 d) (HyperboloidModel d R hR)) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hd1 : 1 ≤ m₀ + 2 := by omega
  rw [locallyIntegrable_hyperboloidModel_iff_hypSpace hd1 hR]
  rw [extendByZeroDiag_comp_toHypSpace_symm hd1 hR x']
  exact (locallyIntegrable_unitRadial (by omega : 1 ≤ (m₀ + 2) - 1) _).smul _

private lemma isUnitFundamentalSolution_radialIntegral {m : ℕ} (hm : 1 ≤ m) (y₀ : HypSpace m)
    {ψ : HypSpace m → ℝ} (hψ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    greenNormConst (m + 1) * ∫ y, (-laplaceBeltrami (𝓡 (m + 1)) ψ y) *
      unitRadial m y₀ y ∂μHyp(m) = ψ y₀ := by
  let Δψ : HypSpace m → ℝ := laplaceBeltrami (𝓡 (m + 1)) ψ
  have hψ1 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 1 ψ := hψ.of_le (by simp)
  have hψ2 : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) 2 ψ := hψ.of_le (by simp)
  have hΔ_cont : Continuous Δψ := continuous_laplaceBeltrami hψ2
  have hf_int : Integrable (fun y ↦ (-Δψ y) * unitRadial m y₀ y) μHyp(m) :=
    (locallyIntegrable_unitRadial hm y₀).integrable_smul_left_of_hasCompactSupport
      hΔ_cont.neg (hψc.laplaceBeltrami (𝓡 (m + 1))).neg
  let μS : Measure (Sph(m + 1)) := (volume : Measure (Euc(m + 1))).toSphere
  let sphArea : ℝ := μS.real Set.univ
  have hrec : greenNormConst (m + 1) * sphArea = 1 :=
    greenNormConst_mul_toSphere_real_univ (by omega)
  let M : ℝ → ℝ := fun r ↦ hypSphericalMean ψ r y₀
  let MΔ : ℝ → ℝ := fun r ↦ hypSphericalMean Δψ r y₀
  let g : ℝ → ℝ := fun r ↦ Real.sinh r ^ m * MΔ r * radialIntegral (m + 1) r
  have hinner : Set.EqOn
      (fun r ↦ (∫ θ : Sph(m + 1), (-Δψ (hypPolarAt y₀ r θ)) * unitRadial m y₀ (hypPolarAt y₀ r θ)
        ∂volume.toSphere) * Real.sinh r ^ m)
      (fun r ↦ -sphArea * g r) (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    have hne : ∀ θ : Sph(m + 1), hypPolarAt y₀ r θ ≠ y₀ := fun θ h ↦ by
      have hd0 := congrArg (hypDist y₀) h
      rw [hypDist_hypPolarAt hr.le, hypDist_self] at hd0; linarith
    have hu : ∀ θ : Sph(m + 1), unitRadial m y₀ (hypPolarAt y₀ r θ) = radialIntegral (m + 1) r :=
      fun θ ↦ by rw [unitRadial_of_ne (hne θ), hypDist_hypPolarAt hr.le]
    have hθ_int : ∫ θ : Sph(m + 1), (-Δψ (hypPolarAt y₀ r θ)) *
          unitRadial m y₀ (hypPolarAt y₀ r θ) ∂volume.toSphere =
        -radialIntegral (m + 1) r * ∫ θ : Sph(m + 1), Δψ (hypPolarAt y₀ r θ) ∂volume.toSphere := by
      simp_rw [hu, neg_mul, integral_neg, integral_mul_const]; ring
    have hmean : ∫ θ : Sph(m + 1), Δψ (hypPolarAt y₀ r θ) ∂volume.toSphere = sphArea * MΔ r := by
      have hω_ne : sphArea ≠ 0 := by intro h0; rw [h0, mul_zero] at hrec; norm_num at hrec
      have hMΔ_eq : MΔ r = sphArea⁻¹ * ∫ θ : Sph(m + 1), Δψ (hypPolarAt y₀ r θ) ∂volume.toSphere :=
        by simp only [MΔ, hypSphericalMean_def, average_eq, smul_eq_mul, sphArea, μS,
          hypPolarAt_def, hypPolarOrigin_def]
      rw [hMΔ_eq]; field_simp [hω_ne]
    dsimp only; rw [hθ_int, hmean]; dsimp only [g]; ring
  rw [integral_hypSpace_eq_polar y₀ hf_int, setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_const_mul]
  let K := tsupport ψ
  have hKc : IsCompact K := hψc.isCompact
  have hK0 : ∀ z, z ∉ K → ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  obtain ⟨B', hB'⟩ := hKc.bddAbove_image (continuous_hypDist_right y₀).continuousOn
  let B : ℝ := max B' 0 + 2
  have hB : 0 < B := by positivity
  have hψ_vanish : ∀ y : HypSpace m, B - 1 < hypDist y₀ y → ψ =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    filter_upwards [(isOpen_lt continuous_const (continuous_hypDist_right y₀)).mem_nhds hy]
      with z hz
    exact hK0 z fun hzK ↦ by linarith [le_trans (hB' ⟨z, hzK, rfl⟩) (le_max_left B' 0)]
  have hM_vanish : ∀ {r : ℝ}, B - 1 < r → M r = 0 ∧ MΔ r = 0 := fun {r} hr ↦ by
    have hr0 : 0 ≤ r := by dsimp only [B] at hr; linarith [le_max_right B' 0]
    have hpt1 : ∀ θ : Sph(m + 1), ψ (hypPolarAt y₀ r θ) = 0 := fun θ ↦
      (hψ_vanish (hypPolarAt y₀ r θ) (by rw [hypDist_hypPolarAt hr0]; exact hr)).eq_of_nhds
    have hpt2 : ∀ θ : Sph(m + 1), Δψ (hypPolarAt y₀ r θ) = 0 := fun θ ↦ by
      have hev := hψ_vanish (hypPolarAt y₀ r θ) (by rw [hypDist_hypPolarAt hr0]; exact hr)
      change laplaceBeltrami (𝓡 (m + 1)) ψ (hypPolarAt y₀ r θ) = 0
      rw [laplaceBeltrami_congr_of_eventuallyEq hev hψ2.contMDiffAt contMDiffAt_const,
        laplaceBeltrami_zero]
    simp only [M, MΔ, hypSphericalMean_def, ← hypPolarOrigin_def, ← hypPolarAt_def]
    exact ⟨by simp [hpt1], by simp [hpt2]⟩
  have hMΔ_cont : Continuous MΔ :=
    (contMDiff_hypSphericalMean (contMDiff_zero_iff.mpr hΔ_cont)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hg_Ioc : IntegrableOn g (Set.Ioc 0 B) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hMΔ_cont.abs.continuousOn
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 B)) := by
      have hcont_on : ContinuousOn g (Set.Ioi 0) :=
        ((Real.continuous_sinh.pow m).continuousOn.mul hMΔ_cont.continuousOn).mul
          (ContDiffOn.continuousOn (contDiffOn_radialIntegral (by omega : 2 ≤ m + 1)))
      exact (hcont_on.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    have hint_rad := integrableOn_sinh_pow_mul_radialIntegral_Ioc (by omega : 2 ≤ m + 1) B
    rw [Nat.add_sub_cancel] at hint_rad
    refine Integrable.mono' (hint_rad.const_mul C) hg_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    have hsh_nn : 0 ≤ Real.sinh r ^ m := pow_nonneg (Real.sinh_pos_iff.mpr hr.1).le m
    have hI_nn : 0 ≤ radialIntegral (m + 1) r := (radialIntegral_pos (by omega) hr.1).le
    have hC_r : |MΔ r| ≤ C := hC ⟨r, Set.Ioc_subset_Icc_self hr, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsh_nn, abs_of_nonneg hI_nn]
    nlinarith [mul_nonneg hsh_nn hI_nn]
  have hg_Ioi_B : Set.EqOn g 0 (Set.Ioi B) := fun r (hr : B < r) ↦ by
    simp [g, (hM_vanish (by linarith)).2]
  have hg_int_eq : ∫ r in Set.Ioi (0 : ℝ), g r = ∫ r in (0 : ℝ)..B, g r := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hg_Ioc (integrableOn_zero.congr_fun hg_Ioi_B.symm measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioi hg_Ioi_B, intervalIntegral.integral_of_le hB.le]
    simp
  let A : ℝ → ℝ := fun r ↦ Real.sinh r ^ m * deriv M r * radialIntegral (m + 1) r + M r
  have hA_deriv : ∀ r ∈ Set.Ioo 0 B, HasDerivAt A (g r) r := fun r hr ↦ by
    have hd1 := hasDerivAt_sinh_pow_mul_deriv_hypSphericalMean hψ2 y₀ r
    have hd2 := hasDerivAt_radialIntegral (by omega : 2 ≤ m + 1) hr.1
    have hd3 := hasDerivAt_hypSphericalMean hψ1 r y₀
    rw [← deriv_hypSphericalMean hψ1 r y₀] at hd3
    refine ((hd1.mul hd2).add hd3).congr_deriv ?_
    have hsh_ne : Real.sinh r ^ m ≠ 0 := pow_ne_zero m (Real.sinh_pos_iff.mpr hr.1).ne'
    dsimp only [g, MΔ, M]
    rw [show (m + 1) - 1 = m by omega]
    field_simp [hsh_ne]; ring
  have hM_c2 : ContDiff ℝ 2 M := by
    have hc := (contDiff_hypSphericalMean_coords (k := 2) hψ2).comp
      (contDiff_id.prodMk (contDiff_const (c := y₀.ofWithMetric)))
    change ContDiff ℝ 2 (fun s ↦ hypSphericalMean ψ s y₀)
    exact_mod_cast (by simpa only [Function.comp_def, id_eq,
        WithMetric.toWithMetric_ofWithMetric] using hc :
      ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (fun s ↦ hypSphericalMean ψ s y₀))
  have hA_zero : Tendsto A (𝓝[>] 0) (𝓝 (ψ y₀)) := by
    have h1 := tendsto_sinh_pow_mul_radialIntegral_nhdsGT_zero (by omega : 2 ≤ m + 1)
    rw [show (m + 1) - 1 = m by omega] at h1
    have h2 : Tendsto (deriv M) (𝓝[>] 0) (𝓝 (deriv M 0)) :=
      (hM_c2.continuous_deriv (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hM0 : M 0 = ψ y₀ := hypSphericalMean_zero_radius ψ y₀
    have h3 : Tendsto M (𝓝[>] 0) (𝓝 (ψ y₀)) := by
      rw [← hM0]
      exact hM_c2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun r ↦ Real.sinh r ^ m * radialIntegral (m + 1) r * deriv M r + M r)
        (𝓝[>] 0) (𝓝 (ψ y₀)) := by simpa only [zero_mul, zero_add] using (h1.mul h2).add h3
    exact hprod.congr fun r ↦ by dsimp only [A]; ring
  have hA_B : Tendsto A (𝓝[<] B) (𝓝 0) := by
    have hev_M : M =ᶠ[𝓝 B] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : B - 1 < B)] with r hr
      exact (hM_vanish hr).1
    have hev_A : A =ᶠ[𝓝 B] 0 := by
      filter_upwards [hev_M, hev_M.deriv] with r hr1 hr2
      simp [A, hr1, hr2]
    exact (tendsto_const_nhds.congr' hev_A.symm).mono_left nhdsWithin_le_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hB hA_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr hg_Ioc) hA_zero hA_B
  rw [hg_int_eq, hFTC, zero_sub]
  calc
    greenNormConst (m + 1) * (-sphArea * -ψ y₀) = (greenNormConst (m + 1) * sphArea) * ψ y₀ := by
      ring
    _ = ψ y₀ := by rw [hrec, one_mul]

/-- Distributional fundamental solution theorem on `H_R^d` at any pole `x'` (`2 ≤ d`, `0 < R`). -/
theorem isFundamentalSolutionAt_hyperboloidGreenKernel {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    (x' : HyperboloidModel d R hR) :
    IsFundamentalSolutionAt hR x' (extendByZeroDiag (hyperboloidGreenKernel d hR) x') := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hd1 : 1 ≤ m₀ + 2 := by omega
  have hm1 : 1 ≤ (m₀ + 2) - 1 := by omega
  rw [isFundamentalSolutionAt_iff_hypSpace hd1 hR]
  have heq := extendByZeroDiag_comp_toHypSpace_symm hd1 hR x'
  refine ⟨by rw [heq]; exact (locallyIntegrable_unitRadial hm1 _).smul _, fun ψ hψ hψc ↦ ?_⟩
  let y₀ : HypSpace ((m₀ + 2) - 1) := toHypSpace hd1 hR x'
  have heq_pt : ∀ y, extendByZeroDiag (hyperboloidGreenKernel (m₀ + 2) hR) x'
      ((toHypSpace hd1 hR).symm y) =
      (greenNormConst (m₀ + 2) / R ^ m₀) * unitRadial ((m₀ + 2) - 1) y₀ y := fun y ↦ by
    simpa [y₀, Pi.smul_apply, smul_eq_mul] using congrFun heq y
  simp_rw [heq_pt]
  have hpull : (fun y : HypSpace ((m₀ + 2) - 1) ↦
      (-laplaceBeltrami (𝓡 ((m₀ + 2 - 1) + 1)) ψ y) *
        (greenNormConst (m₀ + 2) / R ^ m₀ * unitRadial ((m₀ + 2) - 1) y₀ y)) =
      fun y ↦ (greenNormConst (m₀ + 2) / R ^ m₀) *
        ((-laplaceBeltrami (𝓡 ((m₀ + 2 - 1) + 1)) ψ y) * unitRadial ((m₀ + 2) - 1) y₀ y) :=
    funext fun _ ↦ by ring
  rw [hpull, integral_const_mul]
  have hpow : R ^ (m₀ + 2) * R⁻¹ ^ 2 * (greenNormConst (m₀ + 2) / R ^ m₀) =
      greenNormConst (m₀ + 2) := by
    rw [pow_add]; field_simp [hR.ne']
  rw [← mul_assoc, hpow]
  have h_unit := isUnitFundamentalSolution_radialIntegral hm1 y₀
    (by simpa only [show ((m₀ + 2 - 1) + 1 : ℕ) = m₀ + 2 by omega] using hψ) hψc
  simpa only [show ((m₀ + 2 - 1) + 1 : ℕ) = m₀ + 2 by omega] using h_unit

/-- Smooth off-diagonal fundamental solution theorem on `H_R^d` (`2 ≤ d`, `0 < R`). -/
theorem isSmoothFundamentalSolution_hyperboloidGreenKernel {d : ℕ} (hd : 2 ≤ d) {R : ℝ}
    (hR : 0 < R) :
    IsSmoothFundamentalSolution hR (hyperboloidGreenKernel d hR) := by
  rw [isSmoothFundamentalSolution_iff]
  exact ⟨contMDiffOn_extendByZeroDiagProd_hyperboloidGreenKernel hd hR,
    isFundamentalSolutionAt_hyperboloidGreenKernel hd hR⟩

end Papers.arxiv_1201_4406

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Papers.arxiv_1201_4406.HyperboloidGeometry
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.RegularDomains
import PaperLib.Analysis.EllipticPDE.SchauderDirichletExistence
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Topology.GeometricManifolds.HyperbolicBarycenter
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Coordinate Elliptic Representation and Schauder Solvers on `HypSpace m`

Coordinate-level representation of the Laplace–Beltrami operator on `HypSpace m` (`m : ℕ`) as a
uniformly elliptic operator on `B(0, 1) ⊂ ℝ^{m+1}`, divergence/flux duality identities, Schauder
Dirichlet boundary solvability on the unit ball, and mollified distributional orthogonality. Used in
`HarmonicExtension.lean` for Section 4 of Howard S. Cohl and Ernie G. Kalnins, *"Fundamental
solution of the Laplacian in the hyperboloid model of hyperbolic geometry"* (`arXiv:1201.4406v1`).
All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `laplaceBeltrami_eq_zero_on_of_integral_eq_zero`: classical harmonicity on any open set `U` on
  which a `C^∞` function is distributionally harmonic.
* `hypDensity`, `hypMatrixA`, `hypDriftB`, `hypDivMatrix`, `hypFlux`: coordinate graph density,
  principal symbol matrix, drift vector field, divergence-form matrix, and hyperbolic flux field.
* `uniformlyEllipticOn_hypDivMatrix`, `nonDivergenceOp_hypMatrixA_eq`,
  `fderivDivergence_hypFlux_eq`, `fderivDivergence_smul_at`, `fderivDivergence_sub_at`,
  `contDiffAt_hypFlux`: elliptic bounds and differential identities.
* `exists_schauder_dirichlet_ball`, `integral_hypDensity_mul_nonDivergenceOp_mul_eq_zero`:
  Schauder Dirichlet solver on `B(0, 1)` and mollified distributional test identity.

## Source correspondence

* `arXiv:1201.4406v1` Section 4
  (`\label{Uniquenessoffundamentalsolutionintermsofdecayatinfinity}`, proof of
  `\label{propuniquelaplace}`): coordinate local elliptic regularity machinery on `H_R^d`.
-/

public section
open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow TauCeti.PDE
open WithMetric (toWithMetric ofWithMetric ofWithMetric_injective ofWithMetric_toWithMetric)
open scoped ContDiff Distributions Gradient InnerProductSpace Laplacian Manifold Matrix NNReal
noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μHyp(" m ")" => riemannianVolume (𝓡 (m + 1)) (HypSpace m)

/-! ### Part 1: Classical Harmonicity from Distributional Harmonicity -/

/-- If `w` is `C^∞` on an open set `U ⊆ HypSpace m` and orthogonal to `Δ ψ` for all test
functions `ψ ∈ C_c^∞(U)`, then `Δ w = 0` pointwise on `U`. -/
theorem laplaceBeltrami_eq_zero_on_of_integral_eq_zero {m : ℕ} {U : Set (HypSpace m)}
    (hU : IsOpen U) {w : HypSpace m → ℝ} (hw : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) ∞ w U)
    (hint : ∀ ψ : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∫ y, laplaceBeltrami (𝓡 (m + 1)) ψ y * w y ∂μHyp(m) = 0) :
    ∀ p ∈ U, laplaceBeltrami (𝓡 (m + 1)) w p = 0 := by
  intro p hp
  have hU' : IsOpen (ofWithMetric '' U) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph (hypMetric m)).isOpenMap U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU' p.ofWithMetric ⟨p, hp, rfl⟩
  let b : ContDiffBump p.ofWithMetric := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  let χ : HypSpace m → ℝ := fun z ↦ b z.ofWithMetric
  have hχ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ χ :=
    b.contDiff.contMDiff.comp WithMetric.contMDiff_ofWithMetric
  have hsubU : closedBall p.ofWithMetric (δ / 2) ⊆ ofWithMetric '' U :=
    (closedBall_subset_ball (by linarith)).trans hball
  let wCut : HypSpace m → ℝ := fun z ↦ χ z * w z
  have hwCut : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ wCut := fun z ↦ by
    by_cases hz : z ∈ U
    · exact hχ.contMDiffAt.mul (hw.contMDiffAt (hU.mem_nhds hz))
    · have hdist : δ / 2 < dist z.ofWithMetric p.ofWithMetric := by
        by_contra hle
        obtain ⟨q, hqU, hqeq⟩ := hsubU (mem_closedBall.mpr (not_lt.mp hle))
        exact hz (ofWithMetric_injective hqeq.symm ▸ hqU)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : HypSpace m | δ / 2 < dist q.ofWithMetric p.ofWithMetric} :=
        isOpen_Ioi.preimage ((continuous_id.dist continuous_const).comp
          WithMetric.continuous_ofWithMetric)
      filter_upwards [hopen.mem_nhds hdist] with q
        (hq : δ / 2 < dist q.ofWithMetric p.ofWithMetric)
      simp [wCut, χ, b.zero_of_le_dist hq.le]
  let V : Set (HypSpace m) := {z | dist z.ofWithMetric p.ofWithMetric < δ / 3}
  have hVopen : IsOpen V := isOpen_Iio.preimage
    ((continuous_id.dist continuous_const).comp WithMetric.continuous_ofWithMetric)
  have hpV : p ∈ V := by
    change dist p.ofWithMetric p.ofWithMetric < δ / 3; rw [dist_self]; linarith
  have hVU : V ⊆ U := fun z (hz : dist z.ofWithMetric p.ofWithMetric < δ / 3) ↦ by
    obtain ⟨q, hqU, hqeq⟩ := hsubU (mem_closedBall.mpr (hz.le.trans (by linarith)))
    exact ofWithMetric_injective hqeq.symm ▸ hqU
  have heq_on : ∀ z ∈ V, laplaceBeltrami (𝓡 (m + 1)) wCut z = laplaceBeltrami (𝓡 (m + 1)) w z :=
    fun z hz ↦ by
      have hev : wCut =ᶠ[𝓝 z] w := by
        filter_upwards [hVopen.mem_nhds hz] with q
          (hq : dist q.ofWithMetric p.ofWithMetric < δ / 3)
        simp [wCut, χ, b.one_of_mem_closedBall (mem_closedBall.mpr hq.le)]
      exact laplaceBeltrami_congr_of_eventuallyEq hev (hwCut.of_le (by simp)).contMDiffAt
        ((hw.of_le (by simp)).contMDiffAt (hU.mem_nhds (hVU hz)))
  have hae : ∀ᵐ z ∂μHyp(m).restrict V, laplaceBeltrami (𝓡 (m + 1)) wCut z = 0 := by
    let _ : SigmaCompactSpace (HypSpace m) :=
      (WithMetric.homeomorph (hypMetric m)).isClosedEmbedding.sigmaCompactSpace
    refine (ae_restrict_iff' hVopen.measurableSet).mpr ?_
    refine hVopen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 (m + 1))
      ((continuous_laplaceBeltrami (hwCut.of_le (by simp))).locallyIntegrable.locallyIntegrableOn
        V)
      fun ψ hψ hψc hψV ↦ ?_
    have hgreen := integral_mul_laplaceBeltrami_right_eq_left
      (hψ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hψc (hwCut.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    simp only [smul_eq_mul]
    rw [hgreen, ← hint ψ hψ hψc (hψV.trans hVU)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ V
    · simp [wCut, χ, b.one_of_mem_closedBall (mem_closedBall.mpr hz.le)]
    · have hznot : z ∉ tsupport ψ := fun h ↦ hz (hψV h)
      have hlap0 : laplaceBeltrami (𝓡 (m + 1)) ψ z = 0 := by
        have hev0 : ψ =ᶠ[𝓝 z] (fun _ ↦ 0) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hznot,
              fun q hq ↦ image_eq_zero_of_notMem_tsupport hq⟩
        rw [laplaceBeltrami_congr_of_eventuallyEq hev0 (hψ.of_le (by simp)).contMDiffAt
          contMDiffAt_const, laplaceBeltrami_const]
      simp [hlap0]
  have hzeroV := Measure.eqOn_open_of_ae_eq hae hVopen
    (continuous_laplaceBeltrami (hwCut.of_le (by simp))).continuousOn continuousOn_const
  rw [← heq_on p hpV, hzeroV hpV]

/-! ### Part 2: Hyperbolic Operator in Graph Coordinates on `B(0, 1) ⊂ ℝⁿ` -/

section CoordinateElliptic

/-- Volume density `√(1 + ‖x‖²)⁻¹` of `HypSpace m` in spatial graph coordinates. -/
def hypDensity (m : ℕ) (x : Euc(m + 1)) : ℝ := (hypTime x)⁻¹

/-- Unfolding lemma for `hypDensity`. -/
theorem hypDensity_def (m : ℕ) (x : Euc(m + 1)) : hypDensity m x = (hypTime x)⁻¹ := by
  rw [hypDensity]

/-- Principal symbol matrix `I + x ⊗ x` of the Laplace–Beltrami operator in graph coordinates. -/
def hypMatrixA (m : ℕ) (x : Euc(m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) + x i * x j
/-- Unfolding lemma for `hypMatrixA`. -/
theorem hypMatrixA_def (m : ℕ) (x : Euc(m + 1)) :
    hypMatrixA m x = Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) + x i * x j := (rfl)

/-- Drift vector field `(m + 1) x` of the Laplace–Beltrami operator in graph coordinates. -/
def hypDriftB (m : ℕ) (x : Euc(m + 1)) : Euc(m + 1) :=
  ((m + 1 : ℕ) : ℝ) • x
/-- Unfolding lemma for `hypDriftB`. -/
theorem hypDriftB_def (m : ℕ) (x : Euc(m + 1)) : hypDriftB m x = ((m + 1 : ℕ) : ℝ) • x := (rfl)

/-- Divergence-form matrix `hypDensity m x • hypMatrixA m x`. -/
def hypDivMatrix (m : ℕ) (x : Euc(m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  hypDensity m x • hypMatrixA m x
/-- Unfolding lemma for `hypDivMatrix`. -/
theorem hypDivMatrix_def (m : ℕ) (x : Euc(m + 1)) :
    hypDivMatrix m x = hypDensity m x • hypMatrixA m x := (rfl)

/-- Conormal hyperbolic flux `hypDensity m x • (∇ v x + ⟪x, ∇ v x⟫ x)` in graph coordinates. -/
def hypFlux (m : ℕ) (v : Euc(m + 1) → ℝ) (x : Euc(m + 1)) : Euc(m + 1) :=
  hypDensity m x • (∇ v x + ⟪x, ∇ v x⟫_ℝ • x)
/-- Unfolding lemma for `hypFlux`. -/
theorem hypFlux_def (m : ℕ) (v : Euc(m + 1) → ℝ) (x : Euc(m + 1)) :
    hypFlux m v x = hypDensity m x • (∇ v x + ⟪x, ∇ v x⟫_ℝ • x) := (rfl)

/-- Positivity of `hypDensity m x`. -/
theorem hypDensity_pos {m : ℕ} (x : Euc(m + 1)) : 0 < hypDensity m x :=
  inv_pos.mpr (hypTime_pos x)

/-- Upper bound `hypDensity m x ≤ 1`. -/
theorem hypDensity_le_one {m : ℕ} (x : Euc(m + 1)) : hypDensity m x ≤ 1 := by
  rw [hypDensity, inv_le_one_iff₀]; right; rw [hypTime_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])

private lemma half_lt_hypDensity {m : ℕ} {x : Euc(m + 1)} (hx : x ∈ ball (0 : Euc(m + 1)) 1) :
    (1 / 2 : ℝ) < hypDensity m x := by
  have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have htime : hypTime x < 2 := by
    rw [hypTime_def, Real.sqrt_lt' (by norm_num)]
    nlinarith [norm_nonneg x]
  rw [hypDensity, one_div]
  exact inv_strictAnti₀ (hypTime_pos x) htime

/-- Smoothness of `hypDensity m`. -/
theorem contDiff_hypDensity (m : ℕ) : ContDiff ℝ ∞ (hypDensity m) :=
  contDiff_hypTime.inv fun x ↦ (hypTime_pos x).ne'

/-- Smoothness of each matrix entry `hypMatrixA m · i j`. -/
theorem contDiff_hypMatrixA_entry (m : ℕ) (i j : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun x : Euc(m + 1) ↦ hypMatrixA m x i j) := by
  have hproj : ∀ k : Fin (m + 1), ContDiff ℝ ∞ (fun x : Euc(m + 1) ↦ x k) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) k).comp
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap).contDiff
  exact contDiff_const.add ((hproj i).mul (hproj j))

/-- Smoothness of `hypDriftB m`. -/
theorem contDiff_hypDriftB (m : ℕ) : ContDiff ℝ ∞ (hypDriftB m) :=
  (contDiff_id : ContDiff ℝ ∞ (fun x : Euc(m + 1) ↦ x)).const_smul ((m + 1 : ℕ) : ℝ)

/-- Smoothness of each matrix entry `hypDivMatrix m · i j`. -/
theorem contDiff_hypDivMatrix_entry (m : ℕ) (i j : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun x : Euc(m + 1) ↦ hypDivMatrix m x i j) :=
  (contDiff_hypDensity m).mul (contDiff_hypMatrixA_entry m i j)

private lemma hypMatrixA_mulVec (m : ℕ) (x ξ : Euc(m + 1)) :
    WithLp.toLp 2 (hypMatrixA m x *ᵥ ξ) = ξ + ⟪x, ξ⟫_ℝ • x := by
  ext i
  simp only [Matrix.mulVec, hypMatrixA, dotProduct, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; rw [mul_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hypDivMatrix_mulVec (m : ℕ) (x ξ : Euc(m + 1)) :
    WithLp.toLp 2 (hypDivMatrix m x *ᵥ ξ) = hypDensity m x • (ξ + ⟪x, ξ⟫_ℝ • x) := by
  ext i
  have h := congrArg (fun v : Euc(m + 1) ↦ v i) (hypMatrixA_mulVec m x ξ)
  simp only [Matrix.mulVec, hypDivMatrix, Matrix.smul_apply, dotProduct, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, PiLp.smul_apply] at h ⊢
  rw [← h]

private lemma matrixBilinearForm_hypDivMatrix (m : ℕ) (x η ξ : Euc(m + 1)) :
    matrixBilinearForm (hypDivMatrix m x) η ξ =
      hypDensity m x * (⟪η, ξ⟫_ℝ + ⟪x, η⟫_ℝ * ⟪x, ξ⟫_ℝ) := by
  have hdot : η ⬝ᵥ (hypDivMatrix m x *ᵥ ξ) = ⟪η, WithLp.toLp 2 (hypDivMatrix m x *ᵥ ξ)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [matrixBilinearForm_apply, hdot, hypDivMatrix_mulVec, inner_smul_right, inner_add_right,
    inner_smul_right, real_inner_comm η x]; ring

/-- Symmetry of the bilinear form associated with `hypDivMatrix m x`. -/
theorem matrixBilinearForm_hypDivMatrix_symm (m : ℕ) (x η ξ : Euc(m + 1)) :
    matrixBilinearForm (hypDivMatrix m x) η ξ = matrixBilinearForm (hypDivMatrix m x) ξ η := by
  simp only [matrixBilinearForm_hypDivMatrix, real_inner_comm η ξ, mul_comm ⟪x, η⟫_ℝ ⟪x, ξ⟫_ℝ]

/-- Uniform ellipticity of `hypMatrixA m` on the unit ball `B(0, 1)`. -/
theorem uniformlyEllipticOn_hypMatrixA (m : ℕ) :
    UniformlyEllipticOn (ball (0 : Euc(m + 1)) 1) (hypMatrixA m) 1 2 := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨zero_lt_one, by norm_num, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hq : (hypMatrixA m x).toQuadraticForm' ξ = ‖ξ‖ ^ 2 + ⟪x, ξ⟫_ℝ ^ 2 := by
      have hdot : ξ ⬝ᵥ (hypMatrixA m x *ᵥ ξ) = ⟪ξ, WithLp.toLp 2 (hypMatrixA m x *ᵥ ξ)⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [Matrix.toQuadraticForm'_apply, hdot, hypMatrixA_mulVec, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm ξ x]; ring
    rw [hq, one_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
  · have hdot : η ⬝ᵥ (hypMatrixA m x *ᵥ ξ) = ⟪η, WithLp.toLp 2 (hypMatrixA m x *ᵥ ξ)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, hypMatrixA_mulVec, inner_add_right, inner_smul_right, real_inner_comm x η,
      mul_comm ⟪x, ξ⟫_ℝ ⟪x, η⟫_ℝ]
    have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
    calc |⟪η, ξ⟫_ℝ + ⟪x, η⟫_ℝ * ⟪x, ξ⟫_ℝ|
        ≤ |⟪η, ξ⟫_ℝ| + |⟪x, η⟫_ℝ| * |⟪x, ξ⟫_ℝ| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ ‖η‖ * ‖ξ‖ + (‖x‖ * ‖η‖) * (‖x‖ * ‖ξ‖) := add_le_add
          (abs_real_inner_le_norm η ξ)
          (mul_le_mul (abs_real_inner_le_norm x η) (abs_real_inner_le_norm x ξ)
            (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg η)))
      _ ≤ ‖η‖ * ‖ξ‖ + (1 * ‖η‖) * (1 * ‖ξ‖) := add_le_add_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hx1 (norm_nonneg η))
            (mul_le_mul_of_nonneg_right hx1 (norm_nonneg ξ))
            (mul_nonneg (norm_nonneg x) (norm_nonneg ξ)) (mul_nonneg zero_le_one (norm_nonneg η))) _
      _ = 2 * ‖η‖ * ‖ξ‖ := by ring

/-- Uniform ellipticity of `hypDivMatrix m` on the unit ball `B(0, 1)`. -/
theorem uniformlyEllipticOn_hypDivMatrix (m : ℕ) :
    UniformlyEllipticOn (ball (0 : Euc(m + 1)) 1) (hypDivMatrix m) (1 / 2) 2 := by
  have hA := uniformlyEllipticOn_hypMatrixA m
  rw [uniformlyEllipticOn_iff]
  refine ⟨by norm_num, by norm_num, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · have hquad : (hypDivMatrix m x).toQuadraticForm' ξ =
        hypDensity m x * (hypMatrixA m x).toQuadraticForm' ξ := by
      rw [← matrixBilinearForm_self, ← matrixBilinearForm_self, hypDivMatrix,
        matrixBilinearForm_smul_apply]
    rw [hquad]
    have hlow := hA.lower_bound hx ξ; rw [one_mul] at hlow
    exact mul_le_mul (half_lt_hypDensity hx).le hlow (sq_nonneg _) (hypDensity_pos x).le
  · have hbil : η ⬝ᵥ (hypDivMatrix m x *ᵥ ξ) =
        hypDensity m x * (η ⬝ᵥ (hypMatrixA m x *ᵥ ξ)) := by
      rw [← matrixBilinearForm_apply, ← matrixBilinearForm_apply, hypDivMatrix,
        matrixBilinearForm_smul_apply]
    rw [hbil, abs_mul, abs_of_pos (hypDensity_pos x)]
    calc hypDensity m x * |η ⬝ᵥ (hypMatrixA m x *ᵥ ξ)|
        ≤ 1 * (2 * ‖η‖ * ‖ξ‖) := mul_le_mul (hypDensity_le_one x) (hA.upper_bound hx η ξ)
          (abs_nonneg _) zero_le_one
      _ = 2 * ‖η‖ * ‖ξ‖ := one_mul _

private lemma laplacian_eq_sum_hessian_single {m : ℕ} (φ : Euc(m + 1) → ℝ) (x : Euc(m + 1)) :
    Δ φ x = ∑ i : Fin (m + 1),
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)) x]
  simp [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]

private lemma gradient_coord_eq {m : ℕ} (g : Euc(m + 1) → ℝ) (y : Euc(m + 1))
    (j : Fin (m + 1)) :
    ∇ g y j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
  rw [← EuclideanSpace.inner_basisFun_real (Fin (m + 1)) (∇ g y) j,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, EuclideanSpace.basisFun_apply]

/-- Identification of `nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0` with the hyperbolic
Laplace–Beltrami operator in graph coordinates. -/
theorem nonDivergenceOp_hypMatrixA_eq (m : ℕ) {φ : Euc(m + 1) → ℝ} {x : Euc(m + 1)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x =
      laplaceBeltrami (𝓡 (m + 1)) (φ ∘ ofWithMetric) (toWithMetric (hypMetric m) x) := by
  rw [hypSpace_laplaceBeltrami_comp_ofWithMetric hφ, nonDivergenceOp_apply, Pi.zero_apply,
    zero_mul, add_zero, hypDriftB, map_smul, smul_eq_mul]
  have hx_repr : ∑ i : Fin (m + 1), x i • EuclideanSpace.single i (1 : ℝ) = x := by
    calc ∑ i : Fin (m + 1), x i • EuclideanSpace.single i (1 : ℝ)
        = ∑ i : Fin (m + 1),
            ⟪EuclideanSpace.basisFun (Fin (m + 1)) ℝ i, x⟫_ℝ •
              EuclideanSpace.basisFun (Fin (m + 1)) ℝ i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
      _ = x := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' x
  have h1 : ∑ i : Fin (m + 1), fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = Δ φ x :=
    (laplacian_eq_sum_hessian_single φ x).symm
  have h2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), x i * x j *
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ φ) x x x := by
    have hinner : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), x j *
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) x := fun i ↦ by
      calc ∑ j : Fin (m + 1), x j *
              fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          = fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
              (∑ j : Fin (m + 1), x j • EuclideanSpace.single j 1) := by
            simp only [map_sum, map_smul, smul_eq_mul]
        _ = fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) x := by rw [hx_repr]
    simp_rw [mul_assoc, ← Finset.mul_sum, hinner]
    calc ∑ i : Fin (m + 1), x i * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) x
        = fderiv ℝ (fderiv ℝ φ) x (∑ i : Fin (m + 1), x i • EuclideanSpace.single i 1) x := by
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
      _ = fderiv ℝ (fderiv ℝ φ) x x x := by rw [hx_repr]
  simp_rw [hypMatrixA, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte, h1, h2]

/-- Divergence of the hyperbolic flux `hypFlux m φ` equals `hypDensity m * L φ`. -/
theorem fderivDivergence_hypFlux_eq {m : ℕ} {φ : Euc(m + 1) → ℝ} {x : Euc(m + 1)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    fderivDivergence (hypFlux m φ) x =
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
  have hdiff_d1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hρ_der : HasFDerivAt (hypDensity m)
      (-(hypDensity m x ^ 3) • innerSL ℝ x) x := by
    have ht := (hasDerivAt_inv (hypTime_pos x).ne').comp_hasFDerivAt x (hasFDerivAt_hypTime x)
    refine ht.congr_fderiv ?_
    ext v
    simp only [hypDensity, smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hpair_der : HasFDerivAt (fun y : Euc(m + 1) ↦ fderiv ℝ φ y y)
      ((fderiv ℝ (fderiv ℝ φ) x).flip x + fderiv ℝ φ x) x :=
    (hdiff_d1.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [add_comm])
  have heq_j : ∀ (j : Fin (m + 1)) (y : Euc(m + 1)), hypFlux m φ y j =
      hypDensity m y * (fderiv ℝ φ y (EuclideanSpace.single j 1) + y j * fderiv ℝ φ y y) :=
    fun j y ↦ by
      have h1 : ∇ φ y j = fderiv ℝ φ y (EuclideanSpace.single j 1) := gradient_coord_eq φ y j
      have h2 : ⟪y, ∇ φ y⟫_ℝ = fderiv ℝ φ y y := by
        rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      simp only [hypFlux, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1, h2]; ring
  have hcoord : ∀ j : Fin (m + 1),
      fderiv ℝ (fun y ↦ hypFlux m φ y j) x (EuclideanSpace.single j 1) =
        -(hypDensity m x ^ 3) * x j * (fderiv ℝ φ x (EuclideanSpace.single j 1) +
          x j * fderiv ℝ φ x x) + hypDensity m x *
          (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
            fderiv ℝ φ x x + x j * (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) x +
              fderiv ℝ φ x (EuclideanSpace.single j 1))) := fun j ↦ by
    let ej := EuclideanSpace.single j (1 : ℝ)
    let pj : Euc(m + 1) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd_j : HasFDerivAt (fun y ↦ fderiv ℝ φ y ej)
        ((fderiv ℝ (fderiv ℝ φ) x).flip ej) x :=
      (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hdiff_d1.hasFDerivAt
    have hd_rhs : HasFDerivAt (fun y ↦ fderiv ℝ φ y ej + y j * fderiv ℝ φ y y)
        ((fderiv ℝ (fderiv ℝ φ) x).flip ej +
          (fderiv ℝ φ x x • pj + x j • ((fderiv ℝ (fderiv ℝ φ) x).flip x + fderiv ℝ φ x))) x :=
      hd_j.add ((pj.hasFDerivAt.fun_mul hpair_der).congr_fderiv (by ext v; simp [pj]; ring))
    have hfull := hρ_der.fun_mul hd_rhs
    have hfun : (fun y ↦ hypFlux m φ y j) =
        fun y ↦ hypDensity m y * (fderiv ℝ φ y ej + y j * fderiv ℝ φ y y) := funext (heq_j j)
    rw [hfun, hfull.fderiv]
    have hpj : pj (EuclideanSpace.single j (1 : ℝ)) = 1 := by simp [pj]
    have hin : innerSL ℝ x (EuclideanSpace.single j (1 : ℝ)) = x j := by
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    dsimp only [ej]
    rw [hpj, hin]
    have hsym : fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) x =
        fderiv ℝ (fderiv ℝ φ) x x (EuclideanSpace.single j 1) :=
      hφ.isSymmSndFDerivAt (by simp) _ x
    rw [hsym]; ring
  rw [fderivDivergence_apply]; simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hx_repr : ∑ j : Fin (m + 1), x j • EuclideanSpace.single j (1 : ℝ) = x := by
    calc ∑ j : Fin (m + 1), x j • EuclideanSpace.single j (1 : ℝ)
        = ∑ j : Fin (m + 1),
            ⟪EuclideanSpace.basisFun (Fin (m + 1)) ℝ j, x⟫_ℝ •
              EuclideanSpace.basisFun (Fin (m + 1)) ℝ j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
      _ = x := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' x
  have hx_df : ∑ j : Fin (m + 1), x j * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      fderiv ℝ φ x x := by
    calc ∑ j : Fin (m + 1), x j * fderiv ℝ φ x (EuclideanSpace.single j 1)
        = fderiv ℝ φ x (∑ j : Fin (m + 1), x j • EuclideanSpace.single j 1) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = fderiv ℝ φ x x := by rw [hx_repr]
  have hx_norm : ∑ j : Fin (m + 1), x j ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have h1 : ∑ j : Fin (m + 1), -(hypDensity m x ^ 3) * x j *
      (fderiv ℝ φ x (EuclideanSpace.single j 1) + x j * fderiv ℝ φ x x) =
      -(hypDensity m x * fderiv ℝ φ x x) := by
    simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, show ∀ j : Fin (m + 1),
      -(hypDensity m x ^ 3) * x j * fderiv ℝ φ x (EuclideanSpace.single j 1) =
        -(hypDensity m x ^ 3) * (x j * fderiv ℝ φ x (EuclideanSpace.single j 1)) from fun _ ↦ by
        ring, ← Finset.mul_sum, hx_df, show ∀ j : Fin (m + 1),
      -(hypDensity m x ^ 3) * x j * x j * fderiv ℝ φ x x =
        -(hypDensity m x ^ 3) * fderiv ℝ φ x x * (x j ^ 2) from fun _ ↦ by ring,
      ← Finset.mul_sum, hx_norm]
    have hsq : hypDensity m x ^ 2 * (1 + ‖x‖ ^ 2) = 1 := by
      rw [hypDensity, inv_pow, ← hypTime_sq x, inv_mul_cancel₀ (pow_ne_zero 2 (hypTime_pos x).ne')]
    linear_combination -fderiv ℝ φ x x * hypDensity m x * hsq
  have h2 : ∑ j : Fin (m + 1),
      (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
        fderiv ℝ φ x x + x j * (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) x +
          fderiv ℝ φ x (EuclideanSpace.single j 1))) =
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x + fderiv ℝ φ x x := by
    rw [nonDivergenceOp_hypMatrixA_eq m hφ, hypSpace_laplaceBeltrami_comp_ofWithMetric hφ,
      laplacian_eq_sum_hessian_single φ x]
    have hd2 : ∑ j : Fin (m + 1), x j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) x =
        fderiv ℝ (fderiv ℝ φ) x x x := by
      calc ∑ j : Fin (m + 1), x j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) x
          = fderiv ℝ (fderiv ℝ φ) x (∑ j : Fin (m + 1), x j • EuclideanSpace.single j 1) x := by
            simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
        _ = fderiv ℝ (fderiv ℝ φ) x x x := by rw [hx_repr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, hx_df, hd2]
    change ∑ j, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
      ((m + 1 : ℕ) : ℝ) * fderiv ℝ φ x x +
        (fderiv ℝ (fderiv ℝ φ) x x x + fderiv ℝ φ x x) = _
    ring
  rw [h1, h2]; ring

/-- Product rule for `fderivDivergence (fun y ↦ φ y • F y)` at a `C¹` point. -/
theorem fderivDivergence_smul_at {m : ℕ} {φ : Euc(m + 1) → ℝ} {F : Euc(m + 1) → Euc(m + 1)}
    {x : Euc(m + 1)} (hφ : ContDiffAt ℝ 1 φ x) (hF : ContDiffAt ℝ 1 F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪∇ φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hφd := hφ.differentiableAt one_ne_zero
  have hterm : ∀ j : Fin (m + 1),
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        ∇ φ x j * F x j + φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) :=
    fun j ↦ by
      let qj : Euc(m + 1) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
        (qj.contDiff.contDiffAt.comp x hF).differentiableAt one_ne_zero
      change fderiv ℝ (fun y ↦ φ y * F y j) x (EuclideanSpace.single j 1) = _
      rw [(hφd.hasFDerivAt.fun_mul hFj.hasFDerivAt).fderiv, gradient_coord_eq]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Subtractivity of `fderivDivergence` at a point where both vector fields are `C¹`. -/
theorem fderivDivergence_sub_at {m : ℕ} {F G : Euc(m + 1) → Euc(m + 1)} {x : Euc(m + 1)}
    (hF : ContDiffAt ℝ 1 F x) (hG : ContDiffAt ℝ 1 G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  have hterm : ∀ j : Fin (m + 1),
      fderiv ℝ (fun y ↦ (F y - G y) j) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ G y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let qj : Euc(m + 1) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (qj.contDiff.contDiffAt.comp x hF).differentiableAt one_ne_zero
    have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
      (qj.contDiff.contDiffAt.comp x hG).differentiableAt one_ne_zero
    change fderiv ℝ (fun y ↦ F y j - G y j) x (EuclideanSpace.single j 1) = _
    rw [(hFj.hasFDerivAt.fun_sub hGj.hasFDerivAt).fderiv]; simp
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_sub_distrib]

/-- If `v` is `C²` at `x`, then `hypFlux m v` is `C¹` at `x`. -/
theorem contDiffAt_hypFlux {m : ℕ} {v : Euc(m + 1) → ℝ} {x : Euc(m + 1)}
    (hv : ContDiffAt ℝ 2 v x) : ContDiffAt ℝ 1 (hypFlux m v) x := by
  have hgrad : ContDiffAt ℝ 1 (∇ v) x :=
    (InnerProductSpace.toDual ℝ Euc(m + 1)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      x (hv.fderiv_right (m := 1) (by norm_num))
  have hin : ContDiffAt ℝ 1 (fun y : Euc(m + 1) ↦ ⟪y, ∇ v y⟫_ℝ) x :=
    contDiffAt_id.inner ℝ hgrad
  exact ((contDiff_hypDensity m).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.smul
    (hgrad.add (hin.smul (contDiffAt_id.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))))

/-- Bilinear pairing of `∇ v x` with `hypFlux m u x` equals
`matrixBilinearForm (hypDivMatrix m x)`. -/
theorem hypFlux_apply_inner_gradient {m : ℕ} (u v : Euc(m + 1) → ℝ) (x : Euc(m + 1)) :
    ⟪∇ v x, hypFlux m u x⟫_ℝ = matrixBilinearForm (hypDivMatrix m x) (∇ v x) (∇ u x) := by
  rw [matrixBilinearForm_hypDivMatrix, hypFlux, inner_smul_right, inner_add_right,
    inner_smul_right, real_inner_comm (∇ v x) x]; ring

/-- Continuity of `nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u` when `u` is `C²`. -/
theorem continuous_nonDivergenceOp_hypMatrixA {m : ℕ} {u : Euc(m + 1) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u) := by
  rw [nonDivergenceOp_def]
  have hu1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hu2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (show ContDiff ℝ 1 (fderiv ℝ u) from
      hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hsum : Continuous fun x : Euc(m + 1) ↦
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), hypMatrixA m x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    let evij : (Euc(m + 1) →L[ℝ] Euc(m + 1) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (Euc(m + 1) →L[ℝ] ℝ) (EuclideanSpace.single i 1))
    exact (contDiff_hypMatrixA_entry m i j).continuous.mul (evij.continuous.comp hu2)
  have hdrift : Continuous fun x : Euc(m + 1) ↦ fderiv ℝ u x (hypDriftB m x) :=
    hu1.clm_apply (contDiff_hypDriftB m).continuous
  have htot : Continuous fun x : Euc(m + 1) ↦
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), hypMatrixA m x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x (hypDriftB m x) := hsum.add hdrift
  simpa only [Pi.zero_apply, zero_mul, add_zero] using htot

/-- Pulling back a locally integrable function on `HypSpace m` by `toWithMetric (hypMetric m)`
yields integrability of `hypDensity m x * w (toWithMetric _ x)` on every compact set `K`. -/
theorem integrableOn_hypDensity_mul_of_isCompact {m : ℕ} {w₀ : HypSpace m → ℝ}
    (hw_loc : LocallyIntegrable w₀ μHyp(m)) {K : Set (Euc(m + 1))} (hK : IsCompact K) :
    IntegrableOn (fun x ↦ hypDensity m x * w₀ (toWithMetric (hypMetric m) x)) K volume := by
  let KK := toWithMetric (hypMetric m) '' K
  have hKK : IsCompact KK := hK.image WithMetric.continuous_toWithMetric
  have hw_int := hw_loc.integrableOn_isCompact hKK
  have hpre : (ofWithMetric : HypSpace m → Euc(m + 1)) ⁻¹' K = KK := by
    ext y; refine ⟨fun hy ↦ ⟨y.ofWithMetric, hy, WithMetric.toWithMetric_ofWithMetric _ y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩; exact hx
  have hmap_w : Measure.map ofWithMetric (μHyp(m).restrict KK) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypTime x)⁻¹)).restrict K := by
    rw [← hpre, ← Measure.restrict_map WithMetric.continuous_ofWithMetric.measurable
      hK.isClosed.measurableSet, map_ofWithMetric_riemannianVolume_hypSpace]
  have hemb_of : MeasurableEmbedding (ofWithMetric : HypSpace m → Euc(m + 1)) := by
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph (hypMetric m)).measurableEmbedding
  have hw_push : IntegrableOn (fun x ↦ w₀ (toWithMetric (hypMetric m) x)) K
      (volume.withDensity (fun x ↦ ENNReal.ofReal (hypTime x)⁻¹)) := by
    rw [IntegrableOn, ← hmap_w, hemb_of.integrable_map_iff]
    simpa [IntegrableOn, Function.comp_def] using hw_int
  have hm_dens : Measurable fun x : Euc(m + 1) ↦ ENNReal.ofReal (hypTime x)⁻¹ :=
    Measurable.ennreal_ofReal
      (contDiff_hypTime.continuous.inv₀ fun x ↦ (hypTime_pos x).ne').measurable
  rw [IntegrableOn, restrict_withDensity hK.measurableSet] at hw_push
  have hres : IntegrableOn (fun x ↦
        w₀ (toWithMetric (hypMetric m) x) * (ENNReal.ofReal (hypTime x)⁻¹).toReal) K volume :=
    (integrable_withDensity_iff hm_dens (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
      hw_push
  exact hres.congr_fun (fun x _ ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hypTime_pos x).le), hypDensity, mul_comm])
    hK.measurableSet

end CoordinateElliptic

/-! ### Part 3: Schauder Solvers and Compactly Supported Mollification -/

section SchauderAndMollify

private lemma holderOnWith_half_of_contDiff {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : Euc(m + 1) → G} (hF : ContDiff ℝ 1 F) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ ball (0 : Euc(m + 1)) 1, ‖F x‖ ≤ M) ∧
      HolderOnWith M.toNNReal (1 / 2 : ℝ≥0) F (ball (0 : Euc(m + 1)) 1) := by
  have hK : IsCompact (closedBall (0 : Euc(m + 1)) 1) := isCompact_closedBall 0 1
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  let L₁ : ℝ := max C₁ 0
  let M : ℝ := max (max C₀ 0) (2 * L₁)
  have hL₁ : 0 ≤ L₁ := le_max_right _ _
  have hM : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLip : LipschitzOnWith L₁.toNNReal F (closedBall (0 : Euc(m + 1)) 1) :=
    (convex_closedBall (0 : Euc(m + 1)) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hF.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL₁]
        exact (hC₁ x hx).trans (le_max_left _ _))
  refine ⟨M, hM, fun x hx ↦ (hC₀ x (ball_subset_closedBall hx)).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ hM]
  have hdist_le : dist (F x) (F y) ≤ L₁ * dist x y := by
    simpa [Real.coe_toNNReal _ hL₁] using hLip.dist_le_mul x (ball_subset_closedBall hx) y
      (ball_subset_closedBall hy)
  have hxy2 : dist x y ≤ 2 := by
    have hx' : dist x 0 < 1 := mem_ball.mp hx
    have hy' : dist y 0 < 1 := mem_ball.mp hy
    linarith [dist_triangle x 0 y, dist_comm y 0]
  have hrpow : (dist x y : ℝ) = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' dist_nonneg (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]; norm_num
  have hsqrt : dist x y ^ (1 / 2 : ℝ) ≤ 2 := by
    calc dist x y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow dist_nonneg hxy2 (by positivity)
      _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
      _ = 2 := by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]
  calc dist (F x) (F y) ≤ L₁ * (dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ)) := by
        rwa [← hrpow]
    _ = L₁ * dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by ring
    _ ≤ (2 * L₁) * dist x y ^ (1 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hsqrt hL₁)
          (Real.rpow_nonneg dist_nonneg _)
    _ ≤ M * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

/-- Schauder Dirichlet solvability for `nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u = f` on
`ball (0 : Euc(m + 1)) 1` with boundary datum `φ`. -/
theorem exists_schauder_dirichlet_ball {m : ℕ} {f φ : Euc(m + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 3 φ) :
    ∃ u : Euc(m + 1) → ℝ,
      ContinuousOn u (closure (ball (0 : Euc(m + 1)) 1)) ∧
      ContDiffOn ℝ 2 u (ball (0 : Euc(m + 1)) 1) ∧
      (∃ M_u : ℝ, ∀ x ∈ ball (0 : Euc(m + 1)) 1,
        |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
      (∀ x ∈ ball (0 : Euc(m + 1)) 1,
        nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u x = f x) ∧
      (∀ z ∈ frontier (ball (0 : Euc(m + 1)) 1), u z = φ z) := by
  let Ω := ball (0 : Euc(m + 1)) 1
  have hn : 0 < m + 1 := Nat.succ_pos m
  have hΩ : IsC2AlphaDomain hn Ω (1 / 2 : ℝ≥0) :=
    isC2AlphaDomain_ball hn 0 zero_lt_one (by norm_num)
  have hEll : UniformlyEllipticOn Ω (hypMatrixA m) 1 2 := uniformlyEllipticOn_hypMatrixA m
  choose M_A hMA using fun i j : Fin (m + 1) ↦
    holderOnWith_half_of_contDiff ((contDiff_hypMatrixA_entry m i j).of_le (by simp))
  obtain ⟨M_B, hMB⟩ := holderOnWith_half_of_contDiff ((contDiff_hypDriftB m).of_le (by simp))
  let M_coeff : ℝ := (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), M_A i j) + M_B
  have hM_nn : 0 ≤ M_coeff :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hMA i j).1) hMB.1
  have hA_le : ∀ i j : Fin (m + 1), M_A i j ≤ M_coeff := fun i j ↦
    le_trans (Finset.single_le_sum (f := fun j ↦ M_A i j)
        (fun k _ ↦ (hMA i k).1) (Finset.mem_univ j))
      (le_trans (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin (m + 1), M_A i j)
        (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ (hMA k l).1) (Finset.mem_univ i))
        (le_add_of_nonneg_right hMB.1))
  have ha : ∀ i j : Fin (m + 1), (∀ x ∈ Ω, |hypMatrixA m x i j| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal (1 / 2 : ℝ≥0) (fun x ↦ hypMatrixA m x i j) Ω :=
    fun i j ↦ ⟨fun x hx ↦ ((hMA i j).2.1 x hx).trans (hA_le i j),
      (hMA i j).2.2.mono_const (Real.toNNReal_le_toNNReal (hA_le i j))⟩
  have hB_le : M_B ≤ M_coeff :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hMA i j).1)
  have hb : (∀ x ∈ Ω, ‖hypDriftB m x‖ ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal (1 / 2 : ℝ≥0) (hypDriftB m) Ω :=
    ⟨fun x hx ↦ (hMB.2.1 x hx).trans hB_le,
      hMB.2.2.mono_const (Real.toNNReal_le_toNNReal hB_le)⟩
  have hc : (∀ x ∈ Ω, |(0 : Euc(m + 1) → ℝ) x| ≤ M_coeff) ∧
      HolderOnWith M_coeff.toNNReal (1 / 2 : ℝ≥0) (0 : Euc(m + 1) → ℝ) Ω :=
    ⟨fun _ _ ↦ by simp [hM_nn], fun x _ y _ ↦ by simp⟩
  obtain ⟨M_f, hMf0, hMf_b, hMf_h⟩ := holderOnWith_half_of_contDiff hf
  obtain ⟨M₀, hM₀0, hM₀_b, _⟩ := holderOnWith_half_of_contDiff (hφ.of_le (by norm_num))
  obtain ⟨M₁, hM₁0, hM₁_b, _⟩ :=
    holderOnWith_half_of_contDiff
      (show ContDiff ℝ 1 (fderiv ℝ φ) from hφ.fderiv_right (m := 1) (by norm_num))
  obtain ⟨M₂, hM₂0, hM₂_b, hM₂_h⟩ :=
    holderOnWith_half_of_contDiff
      (show ContDiff ℝ 1 (iteratedFDeriv ℝ 2 φ) from
        hφ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num))
  let Mφ : ℝ := max M₀ (max M₁ M₂)
  have hMφ0 : 0 ≤ Mφ := le_trans hM₀0 (le_max_left _ _)
  have hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Mφ :=
    fun x hx ↦ ⟨(hM₀_b x hx).trans (le_max_left _ _),
      (hM₁_b x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₂_b x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hφ_hol : HolderOnWith Mφ.toNNReal (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 φ) Ω :=
    hM₂_h.mono_const (Real.toNNReal_le_toNNReal (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨u, hu_c, hu_cd, hu_bdd, _, hu_pde, hu_bdy⟩ := schauder_boundary_dirichlet_exists_aux
    hn (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1) hΩ hEll hM_nn hMf0
    hMφ0 ha hb hc (fun _ _ ↦ le_rfl) ⟨fun x hx ↦ by simpa using hMf_b x hx, hMf_h⟩
    hφ.continuous.continuousOn (hφ.of_le (by norm_num)).contDiffOn hφ_bdd hφ_hol
  exact ⟨u, hu_c, hu_cd, hu_bdd, hu_pde, hu_bdy⟩

/-- Mollified distributional harmonicity in graph coordinates: any `C²_c(ℝ^{m+1})` test function `φ`
is orthogonal to `hypDensity m * v₀` under `nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0`. -/
theorem integral_hypDensity_mul_nonDivergenceOp_mul_eq_zero {m : ℕ}
    {w₀ : HypSpace m → ℝ} (hw_loc : LocallyIntegrable w₀ μHyp(m))
    (hw_dist : ∀ ψ : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∫ y, laplaceBeltrami (𝓡 (m + 1)) ψ y * w₀ y ∂μHyp(m) = 0)
    {φ : Euc(m + 1) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : Euc(m + 1),
        hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x *
          w₀ (toWithMetric (hypMetric m) x) = 0 := by
  let f : Euc(m + 1) → ℝ := fun x ↦ w₀ (toWithMetric (hypMetric m) x)
  obtain ⟨g, K, hK, _, hg, hlim⟩ :=
    hφ.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hφc isOpen_univ
      (subset_univ _)
  let L := K ∪ tsupport φ
  have hL_comp : IsCompact L := hK.union hφc.isCompact
  have hg_supp : ∀ n, HasCompactSupport (g n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact hK (subset_tsupport (g n) |>.trans (hg n).2)
  have hg_zero : ∀ n, ∫ x : Euc(m + 1),
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g n) x * f x = 0 := by
    intro n
    let ψn : HypSpace m → ℝ := g n ∘ ofWithMetric
    have hψn_cd : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψn :=
      (hg n).1.contMDiff.comp WithMetric.contMDiff_ofWithMetric
    have hψn_cs : HasCompactSupport ψn := by
      simpa only [WithMetric.coe_homeomorph] using
        (hg_supp n).comp_homeomorph (WithMetric.homeomorph (hypMetric m))
    have h0 := hw_dist ψn hψn_cd hψn_cs
    have hemb : MeasurableEmbedding (ofWithMetric : HypSpace m → Euc(m + 1)) := by
      simpa only [WithMetric.coe_homeomorph] using
        (WithMetric.homeomorph (hypMetric m)).measurableEmbedding
    have hpull : ∫ y : HypSpace m, laplaceBeltrami (𝓡 (m + 1)) ψn y * w₀ y ∂μHyp(m) =
        ∫ x : Euc(m + 1), laplaceBeltrami (𝓡 (m + 1)) ψn (toWithMetric (hypMetric m) x) * f x
          ∂Measure.map ofWithMetric μHyp(m) := by
      rw [hemb.integral_map]
    have hm_dens : Measurable fun x : Euc(m + 1) ↦ ENNReal.ofReal (hypTime x)⁻¹ :=
      Measurable.ennreal_ofReal
        (contDiff_hypTime.continuous.inv₀ fun x ↦ (hypTime_pos x).ne').measurable
    rw [hpull, map_ofWithMetric_riemannianVolume_hypSpace,
      integral_withDensity_eq_integral_toReal_smul hm_dens
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h0
    rw [← h0]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hypTime_pos x).le), smul_eq_mul,
      nonDivergenceOp_hypMatrixA_eq m ((hg n).1.of_le (by simp)).contDiffAt]
    change hypDensity m x * laplaceBeltrami (𝓡 (m + 1)) ψn (toWithMetric (hypMetric m) x) * f x = _
    rw [hypDensity]; ring
  have hf_int_L : IntegrableOn (fun x ↦ hypDensity m x * f x) L volume :=
    integrableOn_hypDensity_mul_of_isCompact hw_loc hL_comp
  have h_unif1 := hlim 1 (by simp)
  have h_unif2 := hlim 2 (by simp)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendstoUniformly_iff.mp h_unif1 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (Metric.tendstoUniformly_iff.mp h_unif2 1 zero_lt_one).exists_forall_of_atTop
  obtain ⟨C₁, hC₁⟩ := hL_comp.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨C₂, hC₂⟩ := hL_comp.exists_bound_of_continuousOn
    ((show ContDiff ℝ 1 (fderiv ℝ φ) from
      hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨RL, hRL⟩ := hL_comp.isBounded.subset_closedBall (0 : Euc(m + 1))
  let R : ℝ := max RL 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hx_bound : ∀ x ∈ L, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hRL hx)).trans (le_max_left _ _)
  let M_op : ℝ :=
    ((m + 1 : ℕ) : ℝ) ^ 2 * ((1 + R * R) * (max C₂ 0 + 1)) +
      (max C₁ 0 + 1) * (((m + 1 : ℕ) : ℝ) * R)
  have hM_op_nn : 0 ≤ M_op := by positivity
  let bound : Euc(m + 1) → ℝ := L.indicator fun x ↦ M_op * |hypDensity m x * f x|
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hL_comp.measurableSet]
    exact hf_int_L.abs.const_mul M_op
  have hop_zero : ∀ {u : Euc(m + 1) → ℝ} {x : Euc(m + 1)}, x ∉ tsupport u →
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u x = 0 := fun {u} {x} hx ↦ by
    have hev : u =ᶠ[𝓝 x] (fun _ : Euc(m + 1) ↦ (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hfd1 : fderiv ℝ u x = 0 := by rw [hev.fderiv_eq]; ext v; simp
    have hfd2 : fderiv ℝ (fderiv ℝ u) x = 0 := by
      have h : fderiv ℝ u =ᶠ[𝓝 x] (fun _ ↦ (0 : Euc(m + 1) →L[ℝ] ℝ)) := by
        filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy; rw [hy]; ext v; simp
      rw [h.fderiv_eq]; ext v w; simp
    rw [nonDivergenceOp_apply, hfd1, hfd2]
    simp
  let N := max N₁ N₂
  let F : ℕ → Euc(m + 1) → ℝ := fun n x ↦
    hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x * f x
  let Flim : Euc(m + 1) → ℝ := fun x ↦
    hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x * f x
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hsub : tsupport (g (n + N)) ⊆ L := (hg (n + N)).2.trans subset_union_left
    have heq_ind : F n = L.indicator fun x ↦
        nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x * (hypDensity m x * f x) := by
      ext x; by_cases hx : x ∈ L
      · simp only [F, indicator_of_mem hx]; ring
      · have h0 := hop_zero (fun h ↦ hx (hsub h))
        simp only [F, indicator_of_notMem hx, h0, mul_zero, zero_mul]
    rw [heq_ind]
    have hmul : AEStronglyMeasurable (fun x ↦
        nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x * (hypDensity m x * f x))
        (volume.restrict L) :=
      (continuous_nonDivergenceOp_hypMatrixA
        ((hg (n + N)).1.of_le (by simp))).aestronglyMeasurable.mul hf_int_L.aestronglyMeasurable
    exact (aestronglyMeasurable_indicator_iff hL_comp.measurableSet).mpr hmul
  have hF_bound : ∀ n, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := fun n ↦ Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ L
    · have hn1 : dist (iteratedFDeriv ℝ 1 (g (n + N)) x) (iteratedFDeriv ℝ 1 φ x) < 1 := by
        rw [dist_comm]
        exact hN₁ (n + N) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) x
      have hn2 : dist (iteratedFDeriv ℝ 2 (g (n + N)) x) (iteratedFDeriv ℝ 2 φ x) < 1 := by
        rw [dist_comm]
        exact hN₂ (n + N) (le_trans (le_max_right _ _) (Nat.le_add_left _ _)) x
      have hfd1_le : ‖fderiv ℝ (g (n + N)) x‖ ≤ max C₁ 0 + 1 := by
        rw [← norm_iteratedFDeriv_one (g (n + N))]
        have htri : ‖iteratedFDeriv ℝ 1 (g (n + N)) x‖ - ‖iteratedFDeriv ℝ 1 φ x‖ ≤
            dist (iteratedFDeriv ℝ 1 (g (n + N)) x) (iteratedFDeriv ℝ 1 φ x) := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        rw [norm_iteratedFDeriv_one φ] at htri
        linarith [hC₁ x hx, le_max_left C₁ 0]
      have hfd2_le : ‖iteratedFDeriv ℝ 2 (g (n + N)) x‖ ≤ max C₂ 0 + 1 := by
        have htri : ‖iteratedFDeriv ℝ 2 (g (n + N)) x‖ - ‖iteratedFDeriv ℝ 2 φ x‖ ≤
            dist (iteratedFDeriv ℝ 2 (g (n + N)) x) (iteratedFDeriv ℝ 2 φ x) := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        have h2φ : ‖iteratedFDeriv ℝ 2 φ x‖ ≤ C₂ := by
          rw [← LinearIsometryEquiv.norm_map
            (TauCeti.continuousMultilinearCurryFin2 ℝ Euc(m + 1) ℝ),
            TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
          exact hC₂ x hx
        linarith [h2φ, le_max_left C₂ 0]
      have hx_norm := hx_bound x hx
      have hA_entry : ∀ i j : Fin (m + 1), |hypMatrixA m x i j| ≤ 1 + R * R := fun i j ↦ by
        simp only [hypMatrixA, Matrix.of_apply]
        have hxi : |x i| ≤ R :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans hx_norm
        have hxj : |x j| ≤ R :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j : |x j| ≤ ‖x‖).trans hx_norm
        calc |(if i = j then (1 : ℝ) else 0) + x i * x j|
            ≤ |(if i = j then (1 : ℝ) else 0)| + |x i * x j| := abs_add_le _ _
          _ ≤ 1 + R * R := add_le_add (by split_ifs <;> norm_num)
              (by rw [abs_mul]; exact mul_le_mul hxi hxj (abs_nonneg _) hR_nn)
      have hB_norm : ‖hypDriftB m x‖ ≤ ((m + 1 : ℕ) : ℝ) * R := by
        rw [hypDriftB, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hx_norm (Nat.cast_nonneg _)
      have hhess_le : ∀ i j : Fin (m + 1),
          |fderiv ℝ (fderiv ℝ (g (n + N))) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| ≤ max C₂ 0 + 1 := fun i j ↦ by
        let v : Fin 2 → Euc(m + 1) := ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
        have heq : fderiv ℝ (fderiv ℝ (g (n + N))) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = iteratedFDeriv ℝ 2 (g (n + N)) x v := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [heq, ← Real.norm_eq_abs]
        refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
        have hprod : ∏ k : Fin 2, ‖v k‖ = 1 := by
          rw [Fin.prod_univ_two]
          simp [v, PiLp.norm_single]
        rw [hprod, mul_one]; exact hfd2_le
      have hop_le : |nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x| ≤ M_op := by
        rw [nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i : Fin (m + 1), |∑ j : Fin (m + 1), hypMatrixA m x i j *
                  fderiv ℝ (fderiv ℝ (g (n + N))) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)|
              ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  |hypMatrixA m x i j| * |fderiv ℝ (fderiv ℝ (g (n + N))) x
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
                refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
                exact Finset.sum_le_sum fun j _ ↦ by rw [abs_mul]
            _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (1 + R * R) * (max C₂ 0 + 1) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                exact mul_le_mul (hA_entry i j) (hhess_le i j) (abs_nonneg _) (by positivity)
            _ = ((m + 1 : ℕ) : ℝ) ^ 2 * ((1 + R * R) * (max C₂ 0 + 1)) := by
                simp [sq]; ring
        · rw [← Real.norm_eq_abs]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          exact mul_le_mul hfd1_le hB_norm (norm_nonneg _) (by positivity)
      simp only [F, bound, indicator_of_mem hx, Real.norm_eq_abs]
      calc |hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x * f x|
          = |nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x| *
              |hypDensity m x * f x| := by rw [← abs_mul]; congr 1; ring
        _ ≤ M_op * |hypDensity m x * f x| :=
            mul_le_mul_of_nonneg_right hop_le (abs_nonneg _)
    · have hnot : x ∉ tsupport (g (n + N)) := fun h ↦ hx (subset_union_left ((hg (n + N)).2 h))
      have h0 := hop_zero hnot
      simp only [F, bound, indicator_of_notMem hx, h0, mul_zero, zero_mul, norm_zero, le_refl]
  have hlim_pt : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 (Flim x)) :=
    Eventually.of_forall fun x ↦ by
      have ht1 : Tendsto (fun n ↦ fderiv ℝ (g (n + N)) x (hypDriftB m x)) atTop
          (𝓝 (fderiv ℝ φ x (hypDriftB m x))) := by
        have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Euc(m + 1)) ℝ
          (fun _ ↦ hypDriftB m x)).continuous.tendsto _).comp
          ((h_unif1.tendsto_at x).comp (tendsto_add_atTop_nat N))
        simpa [Function.comp_def, iteratedFDeriv_one_apply] using h
      have ht2 : ∀ i j : Fin (m + 1), Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (g (n + N))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) := fun i j ↦ by
        have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc(m + 1)) ℝ
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).continuous.tendsto _).comp
          ((h_unif2.tendsto_at x).comp (tendsto_add_atTop_nat N))
        simpa [Function.comp_def, iteratedFDeriv_two_apply] using h
      have htop : Tendsto (fun n ↦ nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (g (n + N)) x)
          atTop (𝓝 (nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x)) := by
        simp only [nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero]
        refine (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦ ?_).add ht1
        exact tendsto_const_nhds.mul (ht2 i j)
      exact (tendsto_const_nhds.mul htop).mul tendsto_const_nhds
  have hdom := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hlim_pt
  have hzero_seq : (fun n ↦ ∫ x, F n x) = fun _ ↦ 0 := funext fun n ↦ hg_zero (n + N)
  rw [hzero_seq] at hdom
  simpa only [Flim, f] using tendsto_nhds_unique hdom tendsto_const_nhds

end SchauderAndMollify

end Papers.arxiv_1201_4406
end

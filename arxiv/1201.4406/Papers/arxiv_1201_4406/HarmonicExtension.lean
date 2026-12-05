module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1201_4406.HyperboloidGeometry

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.EllipticPDE.NonDivergence
import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
import PaperLib.Geometry.Riemannian.DomainPoisson
import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Sets.Opens
import Papers.arxiv_1201_4406.CoordinateElliptic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.EnergyForm.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Local Elliptic Regularity and Smooth Harmonic Extension Across Isolated Singularities

Local elliptic regularity for `C^∞` functions on `HypSpace m` (`m : ℕ`) that are distributionally
harmonic across an isolated singularity `y₀`, used in Section 4
(`\label{Uniquenessoffundamentalsolutionintermsofdecayatinfinity}`) of Howard S. Cohl and Ernie G.
Kalnins, *"Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry"*
(`arXiv:1201.4406v1`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `exists_contMDiff_harmonic_extension_hypSpace`: smooth (`C^∞`) harmonic extension across an
  isolated singularity `y₀ : HypSpace m` (`m : ℕ`, corresponding to `1 ≤ d`), via Schauder
  Dirichlet existence, Gauss–Green duality on geodesic coordinate balls, and interior `H¹`
  elliptic smoothness.

## Source correspondence

* `arXiv:1201.4406v1` Section 4
  (`\label{Uniquenessoffundamentalsolutionintermsofdecayatinfinity}`, proof of
  `\label{propuniquelaplace}`): local elliptic regularity across an isolated pole `x'`.
-/

public section
open Bundle Manifold MeasureTheory Metric Set Filter Topology TopologicalSpace
open TauCeti TauCeti.Manifold TauCeti.Mostow TauCeti.PDE
open WithMetric (toWithMetric ofWithMetric ofWithMetric_injective ofWithMetric_toWithMetric)
open scoped ContDiff Distributions Gradient InnerProductSpace Laplacian Manifold NNReal
noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μHyp(" m ")" => riemannianVolume (𝓡 (m + 1)) (HypSpace m)

/-! ### Part 4: Wronskian Divergence Duality and Interior Sobolev Smoothness -/

section WronskianAndSmooth

private lemma fderivDivergence_wronskian_at {m : ℕ} {u v : Euc(m + 1) → ℝ} {x : Euc(m + 1)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    fderivDivergence (fun y ↦ v y • hypFlux m u y - u y • hypFlux m v y) x =
      hypDensity m x * (v x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 u x -
        u x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 v x) := by
  change fderivDivergence (fun y ↦ (v • hypFlux m u) y - (u • hypFlux m v) y) x = _
  rw [fderivDivergence_sub_at ((hv.of_le (by simp)).smul (contDiffAt_hypFlux hu))
      ((hu.of_le (by simp)).smul (contDiffAt_hypFlux hv))]
  change fderivDivergence (fun y ↦ v y • hypFlux m u y) x -
      fderivDivergence (fun y ↦ u y • hypFlux m v y) x = _
  rw [fderivDivergence_smul_at (hv.of_le (by simp)) (contDiffAt_hypFlux hu),
    fderivDivergence_smul_at (hu.of_le (by simp)) (contDiffAt_hypFlux hv),
    hypFlux_apply_inner_gradient u v x, hypFlux_apply_inner_gradient v u x,
    matrixBilinearForm_hypDivMatrix_symm m x (∇ u x) (∇ v x),
    fderivDivergence_hypFlux_eq hu, fderivDivergence_hypFlux_eq hv]
  ring

private lemma norm_hypFlux_le {m : ℕ} (v : Euc(m + 1) → ℝ) {x : Euc(m + 1)} (hx : ‖x‖ ≤ 1) :
    ‖hypFlux m v x‖ ≤ 2 * ‖fderiv ℝ v x‖ := by
  have hgrad : ‖∇ v x‖ = ‖fderiv ℝ v x‖ := norm_gradient_eq_norm_fderiv v x
  have hinner : ‖⟪x, ∇ v x⟫_ℝ • x‖ ≤ ‖fderiv ℝ v x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪x, ∇ v x⟫_ℝ| * ‖x‖
        ≤ (‖x‖ * ‖∇ v x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x (∇ v x)) (norm_nonneg x)
      _ ≤ (1 * ‖fderiv ℝ v x‖) * 1 := by
          rw [hgrad]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hx
            (norm_nonneg x) (by positivity)
      _ = ‖fderiv ℝ v x‖ := by ring
  rw [hypFlux_def, norm_smul, Real.norm_of_nonneg (hypDensity_pos x).le]
  calc hypDensity m x * ‖∇ v x + ⟪x, ∇ v x⟫_ℝ • x‖
      ≤ 1 * (‖∇ v x‖ + ‖⟪x, ∇ v x⟫_ℝ • x‖) :=
        mul_le_mul (hypDensity_le_one x) (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖fderiv ℝ v x‖ + ‖fderiv ℝ v x‖) := by linarith [hgrad, hinner]
    _ = 2 * ‖fderiv ℝ v x‖ := by ring

private lemma hyp_wronskian_ball_limit {m : ℕ} {h₀ φ ψ₂ η : Euc(m + 1) → ℝ}
    (hh_cont : ContinuousOn h₀ (closedBall (0 : Euc(m + 1)) 1))
    (hh_cd : ContDiffOn ℝ 2 h₀ (ball (0 : Euc(m + 1)) 1))
    {Mh : ℝ} (hh_bdd : ∀ x ∈ ball (0 : Euc(m + 1)) 1, |h₀ x| ≤ Mh ∧ ‖fderiv ℝ h₀ x‖ ≤ Mh)
    (hh_pde : ∀ x ∈ ball (0 : Euc(m + 1)) 1,
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 h₀ x = 0)
    (hφ : ContDiff ℝ 3 φ)
    (hψ_cont : ContinuousOn ψ₂ (closedBall (0 : Euc(m + 1)) 1))
    (hψ_cd : ContDiffOn ℝ 2 ψ₂ (ball (0 : Euc(m + 1)) 1))
    {Mψ : ℝ} (hψ_bdd : ∀ x ∈ ball (0 : Euc(m + 1)) 1, |ψ₂ x| ≤ Mψ ∧ ‖fderiv ℝ ψ₂ x‖ ≤ Mψ)
    (hψ_pde : ∀ x ∈ ball (0 : Euc(m + 1)) 1,
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 ψ₂ x = η x)
    (hη : Continuous η)
    (hbdy : ∀ z ∈ sphere (0 : Euc(m + 1)) 1, h₀ z = φ z ∧ ψ₂ z = 0) :
    ∫ x in ball (0 : Euc(m + 1)) 1, h₀ x * hypDensity m x * η x =
      ∫ x in ball (0 : Euc(m + 1)) 1, φ x * hypDensity m x * η x -
        ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
  let B : Set (Euc(m + 1)) := ball 0 1
  let KB : Set (Euc(m + 1)) := closedBall 0 1
  have hK_comp : IsCompact KB := isCompact_closedBall 0 1
  let W : Euc(m + 1) → Euc(m + 1) := fun x ↦
    ψ₂ x • hypFlux m (fun y ↦ h₀ y - φ y) x - (h₀ x - φ x) • hypFlux m ψ₂ x
  let G : Euc(m + 1) → ℝ := fun x ↦
    (φ x - h₀ x) * hypDensity m x * η x -
      ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x
  have hLφ_cont : Continuous (nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ) :=
    continuous_nonDivergenceOp_hypMatrixA (hφ.of_le (by norm_num))
  have hG_cont : ContinuousOn G KB := by
    have h1 : ContinuousOn (fun x ↦ (φ x - h₀ x) * hypDensity m x * η x) KB :=
      (((hφ.continuous.continuousOn.sub hh_cont).mul
        (contDiff_hypDensity m).continuous.continuousOn).mul hη.continuousOn)
    have h2 : ContinuousOn
        (fun x ↦ ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x) KB :=
      ((hψ_cont.mul (contDiff_hypDensity m).continuous.continuousOn).mul hLφ_cont.continuousOn)
    exact h1.sub h2
  have hG_int_B : IntegrableOn G B volume :=
    (hG_cont.integrableOn_compact hK_comp).mono_set ball_subset_closedBall
  have hdiv_eq : EqOn (fderivDivergence W) G B := fun x hx ↦ by
    have hφ2 : ContDiffOn ℝ 2 φ B := (hφ.of_le (by norm_num)).contDiffOn
    have hh_at := hh_cd.contDiffAt (isOpen_ball.mem_nhds hx)
    have hφ_at := (hφ2.contDiffAt (isOpen_ball.mem_nhds hx))
    have hψ_at := hψ_cd.contDiffAt (isOpen_ball.mem_nhds hx)
    have hsub_at : ContDiffAt ℝ 2 (fun y ↦ h₀ y - φ y) x := hh_at.sub hφ_at
    have hW_eq : fderivDivergence W x =
        hypDensity m x * ((ψ₂ x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0
            (fun y ↦ h₀ y - φ y) x) -
          (h₀ x - φ x) * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 ψ₂ x) :=
      fderivDivergence_wronskian_at hsub_at hψ_at
    have hop_sub : nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 (fun y ↦ h₀ y - φ y) x =
        nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 h₀ x -
          nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
      have hsub_fun : (fun y ↦ h₀ y - φ y) = h₀ - φ := rfl
      rw [hsub_fun]
      exact nonDivergenceOp_sub (hypMatrixA m) (hypDriftB m) 0 hh_at hφ_at
    rw [hW_eq, hop_sub, hh_pde x hx, hψ_pde x hx]
    dsimp only [G]; ring
  have hW_cd_B : ContDiffOn ℝ 1 W B := by
    have hdiff_sub : ContDiffOn ℝ 2 (fun y ↦ h₀ y - φ y) B :=
      hh_cd.sub (hφ.of_le (by norm_num)).contDiffOn
    have hf1 : ContDiffOn ℝ 1 (hypFlux m (fun y ↦ h₀ y - φ y)) B := fun x hx ↦
      (contDiffAt_hypFlux (hdiff_sub.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
    have hf2 : ContDiffOn ℝ 1 (hypFlux m ψ₂) B := fun x hx ↦
      (contDiffAt_hypFlux (hψ_cd.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
    exact ((hψ_cd.of_le one_le_two).smul hf1).sub
      (((hh_cd.of_le one_le_two).sub (hφ.of_le (by norm_num)).contDiffOn).smul hf2)
  have hlim_vol : Tendsto (fun r : ℝ ↦ ∫ x in ball (0 : Euc(m + 1)) r, fderivDivergence W x)
      (𝓝[<] 1) (𝓝 (∫ x in B, G x)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict B) (l := 𝓝[<] 1)
      (F := fun r : ℝ ↦ (ball (0 : Euc(m + 1)) r).indicator G)
      (f := G) (bound := fun x ↦ ‖G x‖)
      (Eventually.of_forall fun r ↦ hG_int_B.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ ball (0 : Euc(m + 1)) r <;> simp [hx])
      hG_int_B.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hlt : dist x 0 < 1 := mem_ball.mp hx
        refine (tendsto_const_nhds (f := 𝓝[<] 1) (x := G x)).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
        exact (indicator_of_mem (mem_ball.mpr hr.1) G).symm)
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right
      (ball_subset_ball hr.2.le)]
    exact setIntegral_congr_fun measurableSet_ball fun x hx ↦
      (hdiv_eq (ball_subset_ball hr.2.le hx)).symm
  obtain ⟨Mφ, hMφ⟩ := hK_comp.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Mφ', hMφ'⟩ := hK_comp.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by norm_num)).continuousOn
  have : IsFiniteMeasure ((μHE[m] : Measure (Euc(m + 1))).restrict (sphere (0 : Euc(m + 1)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,
          TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
            finrank_euclideanSpace_fin]; exact ENNReal.ofReal_lt_top⟩
  let C_bdy : ℝ := max Mψ 0 * (2 * (max Mh 0 + max Mφ' 0)) +
    (max Mh 0 + max Mφ 0) * (2 * max Mψ 0)
  have hC_bdy_nn : 0 ≤ C_bdy := by positivity
  have hsph_lim : Tendsto
      (fun r : ℝ ↦ r ^ m * ∫ u in sphere (0 : Euc(m + 1)) 1, ⟪W (r • u), u⟫_ℝ ∂μHE[m])
      (𝓝[<] 1) (𝓝 0) := by
    have hunit_lim : Tendsto
        (fun r : ℝ ↦ ∫ u in sphere (0 : Euc(m + 1)) 1, ⟪W (r • u), u⟫_ℝ ∂μHE[m])
        (𝓝[<] 1) (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ in sphere (0 : Euc(m + 1)) 1, (0 : ℝ) ∂μHE[m] by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_bdy)
        (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          have hmaps : MapsTo (fun u : Euc(m + 1) ↦ r • u) (sphere 0 1) B := by
            intro u hu
            rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
              mem_sphere_zero_iff_norm.mp hu, mul_one]
            exact hr.2
          have hW_cont_r : ContinuousOn (fun u ↦ W (r • u)) (sphere 0 1) :=
            hW_cd_B.continuousOn.comp (continuous_const_smul r).continuousOn hmaps
          exact (hW_cont_r.inner (𝕜 := ℝ) continuousOn_id).aestronglyMeasurable
            isClosed_sphere.measurableSet)
        (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
          have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
          have hru_norm : ‖r • u‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg hr.1.le, hu1, mul_one]; exact hr.2.le
          have hru_B : r • u ∈ B := by
            simpa [B, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le, hu1]
              using hr.2
          have hru_K : r • u ∈ KB := ball_subset_closedBall hru_B
          have hW_norm : ‖W (r • u)‖ ≤ C_bdy := by
            have hd_fderiv : fderiv ℝ (fun y ↦ h₀ y - φ y) (r • u) =
                fderiv ℝ h₀ (r • u) - fderiv ℝ φ (r • u) :=
              fderiv_sub ((hh_cd.differentiableOn (by norm_num)).differentiableAt
                (isOpen_ball.mem_nhds hru_B)) (hφ.differentiable (by norm_num) _)
            have hf1 : ‖hypFlux m (fun y ↦ h₀ y - φ y) (r • u)‖ ≤
                2 * (max Mh 0 + max Mφ' 0) := by
              refine (norm_hypFlux_le _ hru_norm).trans ?_
              rw [hd_fderiv]
              have hn : ‖fderiv ℝ h₀ (r • u) - fderiv ℝ φ (r • u)‖ ≤ max Mh 0 + max Mφ' 0 :=
                (norm_sub_le _ _).trans (add_le_add ((hh_bdd _ hru_B).2.trans (le_max_left _ _))
                  ((hMφ' _ hru_K).trans (le_max_left _ _)))
              linarith
            have hf2 : ‖hypFlux m ψ₂ (r • u)‖ ≤ 2 * max Mψ 0 := by
              refine (norm_hypFlux_le _ hru_norm).trans ?_
              have hn : ‖fderiv ℝ ψ₂ (r • u)‖ ≤ max Mψ 0 :=
                (hψ_bdd _ hru_B).2.trans (le_max_left _ _)
              linarith
            have hψ_val : |ψ₂ (r • u)| ≤ max Mψ 0 :=
              (hψ_bdd _ hru_B).1.trans (le_max_left _ _)
            have hh_val : |h₀ (r • u) - φ (r • u)| ≤ max Mh 0 + max Mφ 0 :=
              (abs_sub _ _).trans (add_le_add ((hh_bdd _ hru_B).1.trans (le_max_left _ _))
                ((hMφ _ hru_K).trans (le_max_left _ _)))
            calc ‖W (r • u)‖
                ≤ ‖ψ₂ (r • u) • hypFlux m (fun y ↦ h₀ y - φ y) (r • u)‖ +
                    ‖(h₀ (r • u) - φ (r • u)) • hypFlux m ψ₂ (r • u)‖ := norm_sub_le _ _
              _ = |ψ₂ (r • u)| * ‖hypFlux m (fun y ↦ h₀ y - φ y) (r • u)‖ +
                    |h₀ (r • u) - φ (r • u)| * ‖hypFlux m ψ₂ (r • u)‖ := by
                  simp only [norm_smul, Real.norm_eq_abs]
              _ ≤ max Mψ 0 * (2 * (max Mh 0 + max Mφ' 0)) +
                    (max Mh 0 + max Mφ 0) * (2 * max Mψ 0) :=
                  add_le_add
                    (mul_le_mul hψ_val hf1 (norm_nonneg _) (le_max_right _ _))
                    (mul_le_mul hh_val hf2 (norm_nonneg _) (by positivity))
          calc ‖⟪W (r • u), u⟫_ℝ‖ ≤ ‖W (r • u)‖ * ‖u‖ := norm_inner_le_norm _ _
            _ = ‖W (r • u)‖ := by rw [hu1, mul_one]
            _ ≤ C_bdy := hW_norm)
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
          have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
          have hu_K : u ∈ KB := sphere_subset_closedBall hu
          have hmaps : ∀ᶠ r in 𝓝[<] (1 : ℝ), r • u ∈ KB := by
            filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
            rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le, hu1,
              mul_one]
            exact hr.2.le
          have harg : Tendsto (fun r : ℝ ↦ r • u) (𝓝[<] (1 : ℝ)) (𝓝[KB] u) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ))).mono_left
                nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := u)))
              hmaps
          have hψ_lim : Tendsto (fun r : ℝ ↦ ψ₂ (r • u)) (𝓝[<] 1) (𝓝 0) := by
            rw [← (hbdy u hu).2]
            exact (hψ_cont u hu_K).tendsto.comp harg
          have hdiff_lim : Tendsto (fun r : ℝ ↦ h₀ (r • u) - φ (r • u)) (𝓝[<] 1) (𝓝 0) := by
            have hsub0 : h₀ u - φ u = 0 := sub_eq_zero.mpr (hbdy u hu).1
            rw [← hsub0]
            exact ((hh_cont.sub hφ.continuous.continuousOn) u hu_K).tendsto.comp harg
          have hzero1 : Tendsto
              (fun r : ℝ ↦ ψ₂ (r • u) * ⟪hypFlux m (fun y ↦ h₀ y - φ y) (r • u), u⟫_ℝ)
              (𝓝[<] 1) (𝓝 0) := by
            refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
            have hbound_C : 0 < 2 * (max Mh 0 + max Mφ' 0) + 1 := by positivity
            filter_upwards [Metric.tendsto_nhds.mp hψ_lim (ε / (2 * (max Mh 0 + max Mφ' 0) + 1))
                (div_pos hε hbound_C),
              Ioo_mem_nhdsLT zero_lt_one] with r hψr hr
            have hru_B : r • u ∈ B := by
              simpa [B, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le, hu1]
                using hr.2
            have hru_norm : ‖r • u‖ ≤ 1 := by
              simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hru_B).le
            have hfd_sub : fderiv ℝ (fun y ↦ h₀ y - φ y) (r • u) =
                fderiv ℝ h₀ (r • u) - fderiv ℝ φ (r • u) :=
              fderiv_sub ((hh_cd.differentiableOn (by norm_num)).differentiableAt
                (isOpen_ball.mem_nhds hru_B)) (hφ.differentiable (by norm_num) _)
            have hf1 : ‖⟪hypFlux m (fun y ↦ h₀ y - φ y) (r • u), u⟫_ℝ‖ ≤
                2 * (max Mh 0 + max Mφ' 0) := by
              refine (norm_inner_le_norm _ _).trans ?_
              rw [hu1, mul_one]
              refine (norm_hypFlux_le _ hru_norm).trans ?_
              rw [hfd_sub]
              have hn : ‖fderiv ℝ h₀ (r • u) - fderiv ℝ φ (r • u)‖ ≤ max Mh 0 + max Mφ' 0 :=
                (norm_sub_le _ _).trans (add_le_add ((hh_bdd _ hru_B).2.trans (le_max_left _ _))
                  ((hMφ' _ (ball_subset_closedBall hru_B)).trans (le_max_left _ _)))
              linarith
            rw [Real.dist_eq, sub_zero] at hψr ⊢
            rw [abs_mul]
            calc |ψ₂ (r • u)| * |⟪hypFlux m (fun y ↦ h₀ y - φ y) (r • u), u⟫_ℝ|
                ≤ |ψ₂ (r • u)| * (2 * (max Mh 0 + max Mφ' 0)) :=
                  mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hf1) (abs_nonneg _)
              _ < (ε / (2 * (max Mh 0 + max Mφ' 0) + 1)) * (2 * (max Mh 0 + max Mφ' 0) + 1) := by
                  have h1 : |ψ₂ (r • u)| * (2 * (max Mh 0 + max Mφ' 0)) ≤
                      |ψ₂ (r • u)| * (2 * (max Mh 0 + max Mφ' 0) + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                  exact h1.trans_lt ((mul_lt_mul_iff_left₀ hbound_C).mpr hψr)
              _ = ε := div_mul_cancel₀ ε hbound_C.ne'
          have hzero2 : Tendsto (fun r : ℝ ↦ (h₀ (r • u) - φ (r • u)) * ⟪hypFlux m ψ₂ (r • u), u⟫_ℝ)
              (𝓝[<] 1) (𝓝 0) := by
            refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
            have hbound_C : 0 < 2 * max Mψ 0 + 1 := by positivity
            filter_upwards [Metric.tendsto_nhds.mp hdiff_lim (ε / (2 * max Mψ 0 + 1))
                (div_pos hε hbound_C),
              Ioo_mem_nhdsLT zero_lt_one] with r hdr hr
            have hru_B : r • u ∈ B := by
              simpa [B, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le, hu1]
                using hr.2
            have hru_norm : ‖r • u‖ ≤ 1 := by
              simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hru_B).le
            have hf2 : ‖⟪hypFlux m ψ₂ (r • u), u⟫_ℝ‖ ≤ 2 * max Mψ 0 := by
              refine (norm_inner_le_norm _ _).trans ?_
              rw [hu1, mul_one]
              refine (norm_hypFlux_le _ hru_norm).trans ?_
              have hn : ‖fderiv ℝ ψ₂ (r • u)‖ ≤ max Mψ 0 :=
                (hψ_bdd _ hru_B).2.trans (le_max_left _ _)
              linarith
            rw [Real.dist_eq, sub_zero] at hdr ⊢
            rw [abs_mul]
            calc |h₀ (r • u) - φ (r • u)| * |⟪hypFlux m ψ₂ (r • u), u⟫_ℝ|
                ≤ |h₀ (r • u) - φ (r • u)| * (2 * max Mψ 0) :=
                  mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hf2) (abs_nonneg _)
              _ < (ε / (2 * max Mψ 0 + 1)) * (2 * max Mψ 0 + 1) := by
                  have h1 : |h₀ (r • u) - φ (r • u)| * (2 * max Mψ 0) ≤
                      |h₀ (r • u) - φ (r • u)| * (2 * max Mψ 0 + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                  exact h1.trans_lt ((mul_lt_mul_iff_left₀ hbound_C).mpr hdr)
              _ = ε := div_mul_cancel₀ ε hbound_C.ne'
          simpa only [sub_zero] using (hzero1.sub hzero2).congr' (by
            filter_upwards with r
            dsimp [W]
            rw [inner_sub_left, inner_smul_left, inner_smul_left]
            simp [conj_trivial]))
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)))).pow m).mul hunit_lim
  have hmatch : (fun r : ℝ ↦ ∫ x in ball (0 : Euc(m + 1)) r, fderivDivergence W x) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ r ^ m * ∫ u in sphere (0 : Euc(m + 1)) 1, ⟪W (r • u), u⟫_ℝ ∂μHE[m] := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hW_c_r : ContinuousOn W (closedBall 0 r) :=
      hW_cd_B.continuousOn.mono (closedBall_subset_ball hr.2)
    have hW_cd_r : ContDiffOn ℝ 1 W (ball 0 r) := hW_cd_B.mono (ball_subset_ball hr.2.le)
    have hW_div_r : IntegrableOn (fderivDivergence W) (ball 0 r) volume :=
      (hG_int_B.mono_set (ball_subset_ball hr.2.le)).congr_fun
        (fun x hx ↦ (hdiv_eq (ball_subset_ball hr.2.le hx)).symm) measurableSet_ball
    rw [PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere
        (Nat.succ_pos m) 0 hr.1 hW_c_r hW_cd_r hW_div_r,
      Nat.succ_sub_one m,
      TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one m 0 hr.1, smul_eq_mul]
    congr 1; refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u hu ↦ ?_
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hnorm : ‖(0 : Euc(m + 1)) + r • u - 0‖ = r := by
      rw [zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hr.1.le, hu1, mul_one]
    rw [hnorm, zero_add, sub_zero, inv_smul_smul₀ hr.1.ne']
  have hG_zero : ∫ x in B, G x = 0 := tendsto_nhds_unique hlim_vol (hsph_lim.congr' hmatch.symm)
  have hint_sub : ∫ x in B, G x =
      (∫ x in B, φ x * hypDensity m x * η x -
        ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x) -
      ∫ x in B, h₀ x * hypDensity m x * η x := by
    have ha : IntegrableOn (fun x ↦ h₀ x * hypDensity m x * η x) B volume :=
      (((hh_cont.mul (contDiff_hypDensity m).continuous.continuousOn).mul
        hη.continuousOn).integrableOn_compact hK_comp).mono_set ball_subset_closedBall
    have hb : IntegrableOn
        (fun x ↦ φ x * hypDensity m x * η x -
          ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x)
        B volume :=
      (((((hφ.continuous.continuousOn.mul (contDiff_hypDensity m).continuous.continuousOn).mul
        hη.continuousOn).sub ((hψ_cont.mul (contDiff_hypDensity m).continuous.continuousOn).mul
          hLφ_cont.continuousOn))).integrableOn_compact hK_comp).mono_set ball_subset_closedBall
    rw [← integral_sub hb ha]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    dsimp only [G]; ring
  linarith [hG_zero, hint_sub]

private lemma hyp_test_cutoff_identity {m : ℕ} {v₀ φ ψ₂ η : Euc(m + 1) → ℝ}
    (hv_loc : LocallyIntegrable (fun x ↦ hypDensity m x * v₀ x) volume)
    (hv_dist : ∀ τ : Euc(m + 1) → ℝ, ContDiff ℝ 2 τ → HasCompactSupport τ →
      ∫ x : Euc(m + 1), hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x *
        v₀ x = 0)
    (hφ : ContDiff ℝ 3 φ)
    (hφ_eq : ∀ x : Euc(m + 1), 1 / 4 ≤ ‖x‖ → φ x = v₀ x)
    (hφ_pde : ∀ x : Euc(m + 1), 1 / 4 < ‖x‖ →
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x = 0)
    (hψ_cont : ContinuousOn ψ₂ (closedBall (0 : Euc(m + 1)) 1))
    (hψ_cd : ContDiffOn ℝ 2 ψ₂ (ball (0 : Euc(m + 1)) 1))
    (hψ_pde : ∀ x ∈ ball (0 : Euc(m + 1)) 1,
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 ψ₂ x = η x)
    (hη : Continuous η) :
    ∫ x in ball (0 : Euc(m + 1)) 1, v₀ x * hypDensity m x * η x =
      ∫ x in ball (0 : Euc(m + 1)) 1, φ x * hypDensity m x * η x -
        ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
  classical
  let ξ : ContDiffBump (0 : Euc(m + 1)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let τ : Euc(m + 1) → ℝ := fun x ↦ if x ∈ ball (0 : Euc(m + 1)) 1 then ξ x * ψ₂ x else 0
  have hτ_out : ∀ x, 3 / 4 ≤ ‖x‖ → τ x = 0 := fun x hx ↦ by
    have h0 : ξ x = 0 := ξ.zero_of_le_dist (by simpa [Real.dist_eq, dist_zero_right] using hx)
    dsimp [τ]; split_ifs <;> simp [h0]
  have hτ_tsupp : tsupport τ ⊆ closedBall (0 : Euc(m + 1)) (3 / 4) :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      rw [mem_closedBall, dist_zero_right, not_le] at hnot
      exact hx (hτ_out x hnot.le)) isClosed_closedBall
  have hτ_cs : HasCompactSupport τ :=
    (isCompact_closedBall 0 (3 / 4)).of_isClosed_subset (isClosed_tsupport τ) hτ_tsupp
  have hτ_cd : ContDiff ℝ 2 τ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : ‖x‖ < 7 / 8
    · have hxB : x ∈ ball (0 : Euc(m + 1)) 1 := by
        rw [mem_ball, dist_zero_right]; linarith
      have hev : τ =ᶠ[𝓝 x] fun y ↦ ξ y * ψ₂ y := by
        filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
        dsimp [τ]; simp only [hy, ↓reduceIte]
      exact (((ξ.contDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt).mul
        (hψ_cd.contDiffAt (isOpen_ball.mem_nhds hxB))).congr_of_eventuallyEq hev
    · have hev : τ =ᶠ[𝓝 x] 0 := by
        have hgt : (3 / 4 : ℝ) < ‖x‖ := by linarith
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y
          (hy : 3 / 4 < ‖y‖)
        exact hτ_out y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hτ_in : ∀ x ∈ ball (0 : Euc(m + 1)) (1 / 2),
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x = η x := fun x hx ↦ by
    have hx1 : x ∈ ball (0 : Euc(m + 1)) 1 := ball_subset_ball (by norm_num) hx
    have hev : τ =ᶠ[𝓝 x] ψ₂ := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      have hy1 : y ∈ ball (0 : Euc(m + 1)) 1 := ball_subset_ball (by norm_num) hy
      have hξ1 : ξ y = 1 := ξ.one_of_mem_closedBall (ball_subset_closedBall hy)
      dsimp [τ]; simp only [hy1, ↓reduceIte, hξ1, one_mul]
    have hfd1 : fderiv ℝ τ x = fderiv ℝ ψ₂ x := hev.fderiv_eq
    have hfd2 : fderiv ℝ (fderiv ℝ τ) x = fderiv ℝ (fderiv ℝ ψ₂) x := hev.fderiv.fderiv_eq
    have hτψ : τ x = ψ₂ x := hev.eq_of_nhds
    rw [nonDivergenceOp_apply, hfd1, hfd2, hτψ, ← nonDivergenceOp_apply]
    exact hψ_pde x hx1
  have hτ_dist : ∫ x in ball (0 : Euc(m + 1)) 1,
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * v₀ x = 0 := by
    have h0 := hv_dist τ hτ_cd hτ_cs
    rw [← h0, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hnot : x ∉ tsupport τ := fun h ↦ hx <|
      (hτ_tsupp.trans (closedBall_subset_ball (by norm_num))) h
    have hev : τ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf1 : fderiv ℝ τ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy; rw [hy]; ext v; simp
    rw [nonDivergenceOp_apply, hev.fderiv_eq, hf1.fderiv_eq]; simp
  let V : Euc(m + 1) → Euc(m + 1) := fun x ↦
    φ x • hypFlux m τ x - τ x • hypFlux m φ x
  have hV_cd : ContDiff ℝ 1 V := by
    have hτ1 : ContDiff ℝ 1 τ := hτ_cd.of_le one_le_two
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hfτ : ContDiff ℝ 1 (hypFlux m τ) :=
      contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_hypFlux (hτ_cd.contDiffAt)
    have hfφ : ContDiff ℝ 1 (hypFlux m φ) :=
      contDiff_iff_contDiffAt.mpr fun x ↦
        contDiffAt_hypFlux ((hφ.of_le (by norm_num)).contDiffAt)
    exact (hφ1.smul hfτ).sub (hτ1.smul hfφ)
  have hLτ_cont : Continuous (nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ) :=
    continuous_nonDivergenceOp_hypMatrixA hτ_cd
  have hLφ_cont : Continuous (nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ) :=
    continuous_nonDivergenceOp_hypMatrixA (hφ.of_le (by norm_num))
  have hV_div_cont : Continuous (fderivDivergence V) := by
    have heq : fderivDivergence V = fun x ↦ hypDensity m x *
        (φ x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x -
          τ x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x) :=
      funext fun x ↦ fderivDivergence_wronskian_at hτ_cd.contDiffAt
        (hφ.of_le (by norm_num)).contDiffAt
    rw [heq]
    exact (contDiff_hypDensity m).continuous.mul
      ((hφ.continuous.mul hLτ_cont).sub (hτ_cd.continuous.mul hLφ_cont))
  have hV_ball : ∫ x in ball (0 : Euc(m + 1)) (7 / 8), fderivDivergence V x = 0 := by
    rw [PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere
      (Nat.succ_pos m) 0 (by norm_num)
      hV_cd.continuous.continuousOn hV_cd.contDiffOn
      ((hV_div_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (7 / 8))).mono_set ball_subset_closedBall)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hyn : (3 / 4 : ℝ) < ‖y‖ := by
      have : ‖y‖ = 7 / 8 := by simpa [mem_sphere, dist_zero_right] using hy
      linarith
    have hev : τ =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hyn] with z
        (hz : 3 / 4 < ‖z‖)
      exact hτ_out z hz.le
    have hf0 : fderiv ℝ τ y = 0 := by rw [hev.fderiv_eq]; simp
    have hfl0 : hypFlux m τ y = 0 := by
      simp [hypFlux_def, gradient, hf0]
    simp [V, hτ_out y hyn.le, hfl0]
  have hτ_adj : ∫ x in ball (0 : Euc(m + 1)) 1,
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x =
      ∫ x in ball (0 : Euc(m + 1)) 1,
        ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
    have heq_V : ∀ x, fderivDivergence V x =
        hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x -
        τ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := fun x ↦ by
      rw [fderivDivergence_wronskian_at hτ_cd.contDiffAt (hφ.of_le (by norm_num)).contDiffAt]
      ring
    have hint1 : IntegrableOn
        (fun x ↦ hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x)
        (ball 0 1) volume :=
      ((((contDiff_hypDensity m).continuous.mul hLτ_cont).mul
        hφ.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hint2 : IntegrableOn
        (fun x ↦ τ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x)
        (ball 0 1) volume :=
      (((hτ_cd.continuous.mul (contDiff_hypDensity m).continuous).mul
        hLφ_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hball_eq : ∫ x in ball (0 : Euc(m + 1)) 1, fderivDivergence V x = 0 := by
      have hv_zero_out : ∀ x ∉ ball (0 : Euc(m + 1)) (7 / 8), fderivDivergence V x = 0 := by
        intro x hx
        have hgt : (3 / 4 : ℝ) < ‖x‖ := by
          rw [mem_ball, dist_zero_right, not_lt] at hx; linarith
        have hev : τ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z
            (hz : 3 / 4 < ‖z‖)
          exact hτ_out z hz.le
        have hf1 : fderiv ℝ τ =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy; rw [hy]; ext v; simp
        rw [heq_V, nonDivergenceOp_apply, hev.fderiv_eq, hf1.fderiv_eq]
        simp [hτ_out x hgt.le]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ hv_zero_out x fun h ↦ hx (ball_subset_ball (by norm_num) h)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hv_zero_out, hV_ball]
    have hdiff := integral_sub hint1 hint2
    have hV_eq_diff : ∫ x in ball (0 : Euc(m + 1)) 1, fderivDivergence V x =
        (∫ x in ball (0 : Euc(m + 1)) 1,
          hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x) -
        ∫ x in ball (0 : Euc(m + 1)) 1,
          τ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
      rw [← hdiff]; exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ heq_V x
    have hψ_τ : ∫ x in ball (0 : Euc(m + 1)) 1,
          τ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x =
        ∫ x in ball (0 : Euc(m + 1)) 1,
          ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      by_cases hx2 : ‖x‖ < 1 / 2
      · have hξ1 : ξ x = 1 := ξ.one_of_mem_closedBall (mem_closedBall.mpr (by
          rw [dist_zero_right]; exact hx2.le))
        dsimp [τ]; simp only [hx, ↓reduceIte, hξ1, one_mul]
      · have hgt : 1 / 4 < ‖x‖ := by linarith
        rw [hφ_pde x hgt, mul_zero, mul_zero]
    linarith [hball_eq, hV_eq_diff, hψ_τ]
  have hint_v₀ : IntegrableOn
      (fun x ↦ hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * v₀ x)
      (ball 0 1) volume := by
    have heq : (fun x ↦ hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x *
        v₀ x) =
        fun x ↦ nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * (hypDensity m x * v₀ x) :=
      funext fun _ ↦ by ring
    rw [heq]
    obtain ⟨Cτ, hCτ⟩ := (isCompact_closedBall (0 : Euc(m + 1)) 1).exists_bound_of_continuousOn
      hLτ_cont.continuousOn
    exact (show IntegrableOn
        (fun x ↦ nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * (hypDensity m x * v₀ x))
        (closedBall (0 : Euc(m + 1)) 1) volume from
      (hv_loc.integrableOn_isCompact (isCompact_closedBall (0 : Euc(m + 1)) 1)).bdd_mul
        hLτ_cont.aestronglyMeasurable
        ((ae_restrict_iff' isClosed_closedBall.measurableSet).mpr
          (Eventually.of_forall fun x hx ↦ hCτ x hx))).mono_set ball_subset_closedBall
  have hint_φ : IntegrableOn
      (fun x ↦ hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x)
      (ball 0 1) volume :=
    ((((contDiff_hypDensity m).continuous.mul hLτ_cont).mul
      hφ.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hsub_eq : ∫ x in ball (0 : Euc(m + 1)) 1,
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * (v₀ x - φ x) =
      ∫ x in ball (0 : Euc(m + 1)) 1, v₀ x * hypDensity m x * η x -
        φ x * hypDensity m x * η x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    by_cases hx2 : x ∈ ball (0 : Euc(m + 1)) (1 / 2)
    · rw [hτ_in x hx2]; ring
    · have hge : (1 / 2 : ℝ) ≤ ‖x‖ := by
        simpa [mem_ball, dist_zero_right, not_lt] using hx2
      have heq := hφ_eq x (by linarith)
      simp [heq]
  have hv_η_int : IntegrableOn (fun x ↦ v₀ x * hypDensity m x * η x) (ball 0 1) volume := by
    have heq : (fun x ↦ v₀ x * hypDensity m x * η x) = fun x ↦ η x * (hypDensity m x * v₀ x) :=
      funext fun _ ↦ by ring
    rw [heq]
    obtain ⟨Cη, hCη⟩ := (isCompact_closedBall (0 : Euc(m + 1)) 1).exists_bound_of_continuousOn
      hη.continuousOn
    exact (show IntegrableOn (fun x ↦ η x * (hypDensity m x * v₀ x))
        (closedBall (0 : Euc(m + 1)) 1) volume from
      (hv_loc.integrableOn_isCompact (isCompact_closedBall (0 : Euc(m + 1)) 1)).bdd_mul
        hη.aestronglyMeasurable
        ((ae_restrict_iff' isClosed_closedBall.measurableSet).mpr
          (Eventually.of_forall fun x hx ↦ hCη x hx))).mono_set ball_subset_closedBall
  have hφ_η_int : IntegrableOn (fun x ↦ φ x * hypDensity m x * η x) (ball 0 1) volume :=
    ((((hφ.continuous.mul (contDiff_hypDensity m).continuous).mul
      hη).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1))).mono_set ball_subset_closedBall
  have hint_ψ_Lφ : IntegrableOn
      (fun x ↦ ψ₂ x * hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x)
      (ball 0 1) volume :=
    (((hψ_cont.mul (contDiff_hypDensity m).continuous.continuousOn).mul
      hLφ_cont.continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have h1 := integral_sub hint_v₀ hint_φ
  have h2 := integral_sub hv_η_int hφ_η_int
  have h4 := integral_sub hφ_η_int hint_ψ_Lφ
  have h3 : (∫ x in ball (0 : Euc(m + 1)) 1,
      hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * (v₀ x - φ x)) =
      (∫ x in ball (0 : Euc(m + 1)) 1,
        hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * v₀ x) -
      ∫ x in ball (0 : Euc(m + 1)) 1,
        hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * φ x := by
    rw [← h1]; exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
  linarith [hτ_dist, hτ_adj, hsub_eq, h2, h3, h4]

private lemma contDiffOn_infty_of_nonDivergenceOp_eq_zero {m : ℕ} {h₀ : Euc(m + 1) → ℝ}
    (hh_cd : ContDiffOn ℝ 2 h₀ (ball (0 : Euc(m + 1)) 1))
    {Mh : ℝ} (hh_bdd : ∀ x ∈ ball (0 : Euc(m + 1)) 1, |h₀ x| ≤ Mh ∧ ‖fderiv ℝ h₀ x‖ ≤ Mh)
    (hh_pde : ∀ x ∈ ball (0 : Euc(m + 1)) 1,
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 h₀ x = 0) :
    ContDiffOn ℝ ∞ h₀ (ball (0 : Euc(m + 1)) 1) := by
  let Ω : Opens (Euc(m + 1)) := ⟨ball 0 1, isOpen_ball⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (Euc(m + 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  have hh_lp : MemLp h₀ 2 (volume.restrict (Ω : Set (Euc(m + 1)))) :=
    MemLp.of_bound (hh_cd.continuousOn.aestronglyMeasurable measurableSet_ball) Mh
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact (hh_bdd x hx).1)
  have hg_cont : ContinuousOn (∇ h₀) (Ω : Set (Euc(m + 1))) :=
    (InnerProductSpace.toDual ℝ Euc(m + 1)).symm.continuous.comp_continuousOn
      (hh_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
  have hg_lp : MemLp (∇ h₀) 2 (volume.restrict (Ω : Set (Euc(m + 1)))) :=
    MemLp.of_bound (hg_cont.aestronglyMeasurable measurableSet_ball) Mh
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [norm_gradient_eq_norm_fderiv]
          exact (hh_bdd x hx).2)
  obtain ⟨U, hUh, hUg⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn (hh_cd.of_le one_le_two) hh_lp hg_lp
  have ha_cont : Continuous (hypDivMatrix m) :=
    continuous_matrix fun i j ↦ (contDiff_hypDivMatrix_entry m i j).continuous
  have hcoeff : MemLp (fun x ↦ energyIntegrand (hypDivMatrix m x) 0 0) ⊤
      (volume.restrict (Ω : Set (Euc(m + 1)))) :=
    memLp_energyIntegrand_of_continuousOn
      (by dsimp [Ω]; rw [closure_ball (0 : Euc(m + 1)) one_ne_zero]
          exact isCompact_closedBall 0 1)
      ha_cont.continuousOn continuousOn_const continuousOn_const
  have hu_weak : ∀ v : W1p0 volume Ω 2, energyFormH1 (hypDivMatrix m) 0 0 U v = 0 := by
    have heq0 : ∀ v : W1p0 volume Ω 2,
        energyFormH1 (hypDivMatrix m) 0 0 U (v : W1p volume Ω 2) =
          ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))) x *
            W1p.value (v : W1p volume Ω 2) x ↔
        energyFormH1 (hypDivMatrix m) 0 0 U (v : W1p volume Ω 2) = 0 := fun v ↦ by
      have hz : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))) x *
          W1p.value (v : W1p volume Ω 2) x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [hz]
    have htest := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (a := hypDivMatrix m) (b := 0) (c := 0) hcoeff
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))) U).mpr fun φ ↦ ?_
    · intro v; exact (heq0 v).mp (htest v)
    · have hz : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))) x * φ x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euc(m + 1))))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [hz, energyFormH1_zero_zero_eq_setIntegral]
      have hint_eq : ∫ x in Ω, matrixBilinearForm (hypDivMatrix m x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient U x) =
          ∫ x in ball (0 : Euc(m + 1)) 1, ⟪∇ (φ : Euc(m + 1) → ℝ) x, hypFlux m h₀ x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hUg] with x hx hgx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hgx, hypFlux_apply_inner_gradient]
      rw [hint_eq]
      let F : Euc(m + 1) → Euc(m + 1) := fun y ↦ φ y • hypFlux m h₀ y
      have hdiv_F : EqOn (fderivDivergence F)
          (fun x ↦ ⟪∇ (φ : Euc(m + 1) → ℝ) x, hypFlux m h₀ x⟫_ℝ) (ball 0 1) := fun x hx ↦ by
        have hh_at := hh_cd.contDiffAt (isOpen_ball.mem_nhds hx)
        rw [fderivDivergence_smul_at (φ.contDiff.contDiffAt.of_le (by simp))
          (contDiffAt_hypFlux hh_at), fderivDivergence_hypFlux_eq hh_at, hh_pde x hx,
          mul_zero, mul_zero, add_zero]
      have hF_cd : ContDiffOn ℝ 1 F (ball 0 1) := fun x hx ↦
        ((φ.contDiff.contDiffAt.of_le (by simp)).smul
          (contDiffAt_hypFlux (hh_cd.contDiffAt (isOpen_ball.mem_nhds hx)))).contDiffWithinAt
      have hF_cont : ContinuousOn F (closedBall 0 1) := by
        have hU : IsOpen (ball (0 : Euc(m + 1)) 1 ∪ (tsupport (φ : Euc(m + 1) → ℝ))ᶜ) :=
          isOpen_ball.union (isClosed_tsupport _).isOpen_compl
        have hcontU : ContinuousOn F (ball 0 1 ∪ (tsupport (φ : Euc(m + 1) → ℝ))ᶜ) :=
          ContinuousOn.union_of_isOpen hF_cd.continuousOn
            ((continuousOn_const (c := (0 : Euc(m + 1)))).congr
              fun x (hx : x ∉ tsupport (φ : Euc(m + 1) → ℝ)) ↦ by
                simp [F, image_eq_zero_of_notMem_tsupport hx])
            isOpen_ball (isClosed_tsupport _).isOpen_compl
        exact hcontU.mono fun x hx ↦ by
          by_cases hxB : x ∈ ball (0 : Euc(m + 1)) 1
          · exact Or.inl hxB
          · exact Or.inr fun hts ↦ hxB (φ.tsupport_subset hts)
      have hF_int : IntegrableOn (fderivDivergence F) (ball 0 1) volume := by
        have hcont_inn : ContinuousOn (fun x ↦ ⟪∇ (φ : Euc(m + 1) → ℝ) x, hypFlux m h₀ x⟫_ℝ)
            (ball 0 1) :=
          (TauCeti.continuous_gradient_testFunction φ).continuousOn.inner
            (ContinuousOn.mono (fun x hx ↦
              (contDiffAt_hypFlux (hh_cd.contDiffAt (isOpen_ball.mem_nhds hx))).continuousAt
                |>.continuousWithinAt) Subset.rfl)
        have hbdd : ∀ x ∈ ball (0 : Euc(m + 1)) 1,
            ‖⟪∇ (φ : Euc(m + 1) → ℝ) x, hypFlux m h₀ x⟫_ℝ‖ ≤
              (2 * Mh) * ‖∇ (φ : Euc(m + 1) → ℝ) x‖ := fun x hx ↦ by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (norm_hypFlux_le h₀ (mem_ball_zero_iff.mp hx).le).trans
            (mul_le_mul_of_nonneg_left (hh_bdd x hx).2 zero_le_two)
        have hdom_int : IntegrableOn (fun x ↦ (2 * Mh) * ‖∇ (φ : Euc(m + 1) → ℝ) x‖) (ball 0 1)
            volume :=
          (((TauCeti.continuous_gradient_testFunction φ).norm.const_mul (2 * Mh)).continuousOn
            |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
        exact IntegrableOn.congr_fun
          (hdom_int.mono' (hcont_inn.aestronglyMeasurable measurableSet_ball)
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hbdd)))
          hdiv_F.symm measurableSet_ball
      rw [← setIntegral_congr_fun measurableSet_ball hdiv_F,
        PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere
          (Nat.succ_pos m) 0 zero_lt_one
          hF_cont hF_cd hF_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ ball (0 : Euc(m + 1)) 1 := by
        have h1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
        simp [mem_ball, dist_zero_right, h1]
      have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (φ.tsupport_subset h)
      simp [F, h0]
  have hf_triv : ∀ x ∈ Ω, ∃ V : Opens (Euc(m + 1)), x ∈ V ∧
      ∀ k, ∃ F : Wkp volume V 2 k,
        (Wkp.value k F : Euc(m + 1) → ℝ) =ᵐ[volume.restrict (V : Set _)]
          (0 : Euc(m + 1) → ℝ) := fun x hx ↦ ⟨Ω, hx, fun k ↦ ⟨0, by
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _⟩⟩
  obtain ⟨g, hg_cd, hg_ae⟩ :=
    (uniformlyEllipticOn_hypDivMatrix m).exists_contDiffOn_ae_eq_of_contDiffOn
      (b := 0) (c := 0) (u := U)
      (fun i j ↦ (contDiff_hypDivMatrix_entry m i j).contDiffOn)
      contDiffOn_const contDiffOn_const hf_triv fun v ↦ by
        rw [hu_weak v]; simp
  have heq_on : EqOn h₀ g (ball 0 1) :=
    Measure.eqOn_open_of_ae_eq (hUh.symm.trans hg_ae) isOpen_ball hh_cd.continuousOn
      hg_cd.continuousOn
  exact hg_cd.congr fun _ hx ↦ heq_on hx

end WronskianAndSmooth

/-! ### Part 5: Smooth Harmonic Extension Across `y₀` on `HypSpace m` -/

section SmoothExtension

private lemma exists_contMDiff_harmonic_extension_hypSpace_origin {m : ℕ}
    {w₀ : HypSpace m → ℝ} (hw : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) ∞ w₀ {y | y ≠ hypOrigin m})
    (hw_loc : LocallyIntegrable w₀ μHyp(m))
    (hw_dist : ∀ ψ : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∫ y, laplaceBeltrami (𝓡 (m + 1)) ψ y * w₀ y ∂μHyp(m) = 0) :
    ∃ wExt : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ wExt ∧
      (∀ y, laplaceBeltrami (𝓡 (m + 1)) wExt y = 0) ∧ (∀ y ≠ hypOrigin m, wExt y = w₀ y) := by
  classical
  let v₀ : Euc(m + 1) → ℝ := fun x ↦ w₀ (toWithMetric (hypMetric m) x)
  have hv₀_cd : ContDiffOn ℝ ∞ v₀ {x | x ≠ 0} := by
    refine contMDiffOn_iff_contDiffOn.mp <|
      hw.comp WithMetric.contMDiff_toWithMetric.contMDiffOn fun x (hx : x ≠ 0) h0 ↦ hx ?_
    rw [← WithMetric.ofWithMetric_toWithMetric (hypMetric m) x, h0, ofWithMetric_hypOrigin]
  have hharm_away : ∀ y ≠ hypOrigin m, laplaceBeltrami (𝓡 (m + 1)) w₀ y = 0 :=
    laplaceBeltrami_eq_zero_on_of_integral_eq_zero isOpen_ne hw fun ψ hψ hψc _ ↦ hw_dist ψ hψ hψc
  have hv₀_pde : ∀ x : Euc(m + 1), x ≠ 0 →
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 v₀ x = 0 := fun x hx ↦ by
    have hv2 : ContDiffAt ℝ 2 v₀ x := (hv₀_cd.contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)
    rw [nonDivergenceOp_hypMatrixA_eq m hv2]
    have hcomp_w : v₀ ∘ ofWithMetric = w₀ := funext fun y ↦ by
      simp [v₀, WithMetric.toWithMetric_ofWithMetric]
    rw [hcomp_w]
    refine hharm_away _ fun h0 ↦ hx ?_
    rw [← WithMetric.ofWithMetric_toWithMetric (hypMetric m) x, h0, ofWithMetric_hypOrigin]
  have hv₀_loc : LocallyIntegrable (fun x ↦ hypDensity m x * v₀ x) volume := fun x₀ ↦
    ⟨ball x₀ 1, ball_mem_nhds x₀ zero_lt_one,
      (integrableOn_hypDensity_mul_of_isCompact hw_loc
        (isCompact_closedBall x₀ 1)).mono_set ball_subset_closedBall⟩
  have hv₀_dist : ∀ τ : Euc(m + 1) → ℝ, ContDiff ℝ 2 τ → HasCompactSupport τ →
      ∫ x : Euc(m + 1),
        hypDensity m x * nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 τ x * v₀ x = 0 :=
    fun τ hτ hτc ↦ integral_hypDensity_mul_nonDivergenceOp_mul_eq_zero hw_loc hw_dist hτ hτc
  let b₀ : ContDiffBump (0 : Euc(m + 1)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let φ : Euc(m + 1) → ℝ := fun x ↦ if x = 0 then 0 else (1 - b₀ x) * v₀ x
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : ‖x‖ < 1 / 8
    · have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y
          (hy : ‖y‖ < 1 / 8)
        have hb1 : b₀ y = 1 :=
          b₀.one_of_mem_closedBall (mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.le))
        dsimp [φ]; split_ifs <;> simp [hb1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
      have hev : φ =ᶠ[𝓝 x] fun y ↦ (1 - b₀ y) * v₀ y := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y (hy : y ≠ 0)
        simp [φ, hy]
      exact ((contDiffAt_const.sub b₀.contDiff.contDiffAt).mul
        (hv₀_cd.contDiffAt (isOpen_ne.mem_nhds hx0))).congr_of_eventuallyEq hev
  have hφ_eq : ∀ x : Euc(m + 1), 1 / 4 ≤ ‖x‖ → φ x = v₀ x := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
    have hb0 : b₀ x = 0 := b₀.zero_of_le_dist (by dsimp [b₀]; rw [dist_zero_right]; exact hx)
    simp [φ, hx0, hb0]
  have hφ_pde : ∀ x : Euc(m + 1), 1 / 4 < ‖x‖ →
      nonDivergenceOp (hypMatrixA m) (hypDriftB m) 0 φ x = 0 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
    have hev : φ =ᶠ[𝓝 x] v₀ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y
        (hy : 1 / 4 < ‖y‖)
      exact hφ_eq y hy.le
    rw [nonDivergenceOp_apply, hev.fderiv_eq, (hev.fderiv (𝕜 := ℝ)).fderiv_eq, hφ_eq x hx.le,
      ← nonDivergenceOp_apply]
    exact hv₀_pde x hx0
  obtain ⟨h₀, hh_cont, hh_cd, ⟨Mh, hh_bdd⟩, hh_pde, hh_bdy⟩ := exists_schauder_dirichlet_ball
    (f := 0) (φ := φ) contDiff_const (hφ_cd.of_le (by norm_num))
  rw [closure_ball (0 : Euc(m + 1)) one_ne_zero] at hh_cont
  simp only [Pi.zero_apply] at hh_pde
  have hh_bdy' : ∀ z ∈ sphere (0 : Euc(m + 1)) 1, h₀ z = φ z := fun z hz ↦
    hh_bdy z (by simpa [frontier_ball (0 : Euc(m + 1)) one_ne_zero] using hz)
  have hh_int : ∀ η : Euc(m + 1) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ ball (0 : Euc(m + 1)) 1 →
      ∫ x in ball (0 : Euc(m + 1)) 1, η x * (hypDensity m x * (v₀ x - h₀ x)) = 0 :=
    fun η hη _ _ ↦ by
      obtain ⟨ψ₂, hψ_cont, hψ_cd, ⟨Mψ, hψ_bdd⟩, hψ_pde, hψ_bdy⟩ :=
        exists_schauder_dirichlet_ball (f := η) (φ := 0) (hη.of_le (by simp)) contDiff_const
      rw [closure_ball (0 : Euc(m + 1)) one_ne_zero] at hψ_cont
      have hψ_bdy' : ∀ z ∈ sphere (0 : Euc(m + 1)) 1, ψ₂ z = 0 := fun z hz ↦
        hψ_bdy z (by simpa [frontier_ball (0 : Euc(m + 1)) one_ne_zero] using hz)
      have hlim1 := hyp_wronskian_ball_limit hh_cont hh_cd
        (fun x hx ↦ ⟨(hh_bdd x hx).1, (hh_bdd x hx).2.1⟩) hh_pde (hφ_cd.of_le (by norm_num))
        hψ_cont hψ_cd (fun x hx ↦ ⟨(hψ_bdd x hx).1, (hψ_bdd x hx).2.1⟩) hψ_pde hη.continuous
        fun z hz ↦ ⟨hh_bdy' z hz, hψ_bdy' z hz⟩
      have hlim2 := hyp_test_cutoff_identity hv₀_loc hv₀_dist (hφ_cd.of_le (by norm_num)) hφ_eq
        hφ_pde hψ_cont hψ_cd hψ_pde hη.continuous
      have h_eq : ∫ x in ball (0 : Euc(m + 1)) 1, v₀ x * hypDensity m x * η x =
          ∫ x in ball (0 : Euc(m + 1)) 1, h₀ x * hypDensity m x * η x := hlim2.trans hlim1.symm
      have hv_η : IntegrableOn (fun x ↦ v₀ x * hypDensity m x * η x) (ball 0 1) volume := by
        have heq : (fun x ↦ v₀ x * hypDensity m x * η x) = fun x ↦ η x * (hypDensity m x * v₀ x) :=
          funext fun _ ↦ by ring
        rw [heq]
        obtain ⟨Cη, hCη⟩ := (isCompact_closedBall (0 : Euc(m + 1)) 1).exists_bound_of_continuousOn
          hη.continuous.continuousOn
        exact (show IntegrableOn (fun x ↦ η x * (hypDensity m x * v₀ x))
            (closedBall (0 : Euc(m + 1)) 1) volume from
          (hv₀_loc.integrableOn_isCompact (isCompact_closedBall (0 : Euc(m + 1)) 1)).bdd_mul
            hη.continuous.aestronglyMeasurable
            ((ae_restrict_iff' isClosed_closedBall.measurableSet).mpr
              (Eventually.of_forall fun x hx ↦ hCη x hx))).mono_set ball_subset_closedBall
      have hh_η : IntegrableOn (fun x ↦ h₀ x * hypDensity m x * η x) (ball 0 1) volume :=
        (((hh_cont.mul (contDiff_hypDensity m).continuous.continuousOn).mul
          hη.continuous.continuousOn).integrableOn_compact
            (isCompact_closedBall (0 : Euc(m + 1)) 1)).mono_set ball_subset_closedBall
      have hint_congr : (fun x ↦ η x * (hypDensity m x * (v₀ x - h₀ x))) =
          fun x ↦ v₀ x * hypDensity m x * η x - h₀ x * hypDensity m x * η x :=
        funext fun _ ↦ by ring
      rw [hint_congr, integral_sub hv_η hh_η, h_eq, sub_self]
  have hae_diff : ∀ᵐ x ∂volume.restrict (ball (0 : Euc(m + 1)) 1),
      hypDensity m x * (v₀ x - h₀ x) = 0 := by
    have hloc_diff : LocallyIntegrableOn (fun x ↦ hypDensity m x * (v₀ x - h₀ x))
        (ball (0 : Euc(m + 1)) 1) volume := by
      have h1 := hv₀_loc.locallyIntegrableOn (ball (0 : Euc(m + 1)) 1)
      have h2 : LocallyIntegrableOn (fun x ↦ hypDensity m x * h₀ x)
          (ball (0 : Euc(m + 1)) 1) volume :=
        (((contDiff_hypDensity m).continuous.continuousOn.mul hh_cont).locallyIntegrableOn
          (μ := volume) isClosed_closedBall.measurableSet).mono_set ball_subset_closedBall
      have heq_sub : (fun x ↦ hypDensity m x * (v₀ x - h₀ x)) =
          (fun x ↦ hypDensity m x * v₀ x) - fun x ↦ hypDensity m x * h₀ x :=
        funext fun _ ↦ mul_sub _ _ _
      rw [heq_sub]
      exact h1.sub h2
    rw [ae_restrict_iff' measurableSet_ball]
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff
      fun η hη hηc hηB ↦ ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηB h)
      simp [h0]]
    simpa [smul_eq_mul] using hh_int η hη hηc hηB
  have hae_eq : v₀ =ᵐ[volume.restrict (ball (0 : Euc(m + 1)) 1 \ {0})] h₀ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hae_diff] with x hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (hypDensity_pos x).ne')
  have hv₀_eq_h₀ : EqOn v₀ h₀ (ball (0 : Euc(m + 1)) 1 \ {0}) :=
    Measure.eqOn_open_of_ae_eq hae_eq (isOpen_ball.sdiff isClosed_singleton)
      (hv₀_cd.continuousOn.mono fun _ hx ↦ hx.2)
      (hh_cont.mono (sdiff_subset.trans ball_subset_closedBall))
  have hh_infty : ContDiffOn ℝ ∞ h₀ (ball (0 : Euc(m + 1)) 1) :=
    contDiffOn_infty_of_nonDivergenceOp_eq_zero hh_cd
      (fun x hx ↦ ⟨(hh_bdd x hx).1, (hh_bdd x hx).2.1⟩) hh_pde
  let vExt : Euc(m + 1) → ℝ := fun x ↦ if x ∈ ball (0 : Euc(m + 1)) 1 then h₀ x else v₀ x
  have hvExt_cd : ContDiff ℝ ∞ vExt := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ ball (0 : Euc(m + 1)) 1
    · have hev : vExt =ᶠ[𝓝 x] h₀ := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        dsimp [vExt]; simp only [hy, ↓reduceIte]
      exact (hh_infty.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hev
    · have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
      have hev : vExt =ᶠ[𝓝 x] v₀ := by
        filter_upwards [isOpen_ne.mem_nhds hx0] with y (hy : y ≠ 0)
        dsimp [vExt]
        by_cases hyB : y ∈ ball (0 : Euc(m + 1)) 1
        · simp only [hyB, ↓reduceIte]; exact (hv₀_eq_h₀ ⟨hyB, hy⟩).symm
        · simp only [hyB, ↓reduceIte]
      exact (hv₀_cd.contDiffAt (isOpen_ne.mem_nhds hx0)).congr_of_eventuallyEq hev
  let wExt : HypSpace m → ℝ := vExt ∘ ofWithMetric
  refine ⟨wExt, hvExt_cd.contMDiff.comp WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_,
    fun y hy ↦ ?_⟩
  · have hyx : y = toWithMetric (hypMetric m) y.ofWithMetric :=
      (WithMetric.toWithMetric_ofWithMetric _ y).symm
    by_cases hB : y.ofWithMetric ∈ ball (0 : Euc(m + 1)) 1
    · rw [hyx, ← nonDivergenceOp_hypMatrixA_eq m (hvExt_cd.of_le (by simp)).contDiffAt]
      have hev : vExt =ᶠ[𝓝 y.ofWithMetric] h₀ := by
        filter_upwards [isOpen_ball.mem_nhds hB] with z hz
        dsimp [vExt]; simp only [hz, ↓reduceIte]
      rw [nonDivergenceOp_apply, hev.fderiv_eq, (hev.fderiv (𝕜 := ℝ)).fderiv_eq, hev.eq_of_nhds,
        ← nonDivergenceOp_apply]
      exact hh_pde y.ofWithMetric hB
    · have hy0 : y ≠ hypOrigin m := fun h ↦ hB (by simp [h])
      have hev : wExt =ᶠ[𝓝 y] w₀ := by
        filter_upwards [isOpen_ne.mem_nhds hy0] with z (hz : z ≠ hypOrigin m)
        have hz0 : z.ofWithMetric ≠ 0 := fun h ↦ hz (ofWithMetric_injective (by simpa using h))
        dsimp [wExt, vExt]
        by_cases hzB : z.ofWithMetric ∈ ball (0 : Euc(m + 1)) 1
        · simp only [hzB, ↓reduceIte]; exact (hv₀_eq_h₀ ⟨hzB, hz0⟩).symm
        · simp only [hzB, ↓reduceIte]; rfl
      rw [laplaceBeltrami_congr_of_eventuallyEq hev
        ((hvExt_cd.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp)).contMDiffAt
        ((hw.of_le (by simp)).contMDiffAt (isOpen_ne.mem_nhds hy0))]
      exact hharm_away y hy0
  · have hy0 : y.ofWithMetric ≠ 0 := fun h ↦ hy (ofWithMetric_injective (by simpa using h))
    dsimp [wExt, vExt]
    by_cases hyB : y.ofWithMetric ∈ ball (0 : Euc(m + 1)) 1
    · simp only [hyB, ↓reduceIte]; exact (hv₀_eq_h₀ ⟨hyB, hy0⟩).symm
    · simp only [hyB, ↓reduceIte]; rfl

/-- **Local elliptic regularity on `HypSpace m` (`m : ℕ`):** any function `w` that is `C^∞` on
`HypSpace m \ {y₀}`, locally integrable, and distributionally harmonic everywhere on `HypSpace m`
admits a global `C^∞` harmonic extension agreeing with `w` off `y₀`. -/
theorem exists_contMDiff_harmonic_extension_hypSpace {m : ℕ} (y₀ : HypSpace m)
    {w : HypSpace m → ℝ} (hw : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) ∞ w {y | y ≠ y₀})
    (hw_loc : LocallyIntegrable w μHyp(m))
    (hw_dist : ∀ ψ : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∫ y, laplaceBeltrami (𝓡 (m + 1)) ψ y * w y ∂μHyp(m) = 0) :
    ∃ wExt : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ wExt ∧
      (∀ y, laplaceBeltrami (𝓡 (m + 1)) wExt y = 0) ∧ (∀ y ≠ y₀, wExt y = w y) := by
  let Φ := hypCenterIsom y₀
  let w₀ : HypSpace m → ℝ := w ∘ Φ
  have hw₀ : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ) ∞ w₀ {y | y ≠ hypOrigin m} := by
    refine hw.comp Φ.toDiffeomorph.contMDiff.contMDiffOn fun y (hy : y ≠ hypOrigin m) h0 ↦ hy ?_
    exact Φ.toDiffeomorph.injective (h0.trans (hypCenterIsom_hypOrigin_apply y₀).symm)
  have hw₀_loc : LocallyIntegrable w₀ μHyp(m) := by
    have hmp := Φ.measurePreserving_riemannianVolume
    have hmap :=
      locallyIntegrable_map_homeomorph Φ.toDiffeomorph.toHomeomorph (f := w) (μ := μHyp(m))
    have hmap_eq : Measure.map Φ.toDiffeomorph.toHomeomorph μHyp(m) = μHyp(m) := hmp.map_eq
    rw [hmap_eq] at hmap
    exact hmap.mp hw_loc
  have hw₀_dist : ∀ ψ : HypSpace m → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∫ y, laplaceBeltrami (𝓡 (m + 1)) ψ y * w₀ y ∂μHyp(m) = 0 := fun ψ hψ hψc ↦ by
    let ψ' : HypSpace m → ℝ := ψ ∘ Φ.symm
    have hψ' : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ) ∞ ψ' :=
      hψ.comp Φ.symm.toDiffeomorph.contMDiff
    have hψ'c : HasCompactSupport ψ' :=
      hψc.comp_homeomorph Φ.symm.toDiffeomorph.toHomeomorph
    have h0 := hw_dist ψ' hψ' hψ'c
    have hmp := Φ.measurePreserving_riemannianVolume
    have hemb : MeasurableEmbedding (Φ : HypSpace m → HypSpace m) :=
      Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    rw [← hmp.integral_comp hemb fun z ↦ laplaceBeltrami (𝓡 (m + 1)) ψ' z * w z] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hlap := Φ.laplaceBeltrami_comp (x := y)
      ((hψ'.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt)
    have hcomp : ψ' ∘ Φ = ψ := funext fun z ↦ by dsimp [ψ']; rw [Φ.symm_apply_apply]
    rw [hcomp] at hlap
    dsimp only; rw [hlap]; rfl
  obtain ⟨w₀Ext, hw₀_cd, hw₀_harm, hw₀_eq⟩ :=
    exists_contMDiff_harmonic_extension_hypSpace_origin hw₀ hw₀_loc hw₀_dist
  refine ⟨w₀Ext ∘ Φ.symm, hw₀_cd.comp Φ.symm.toDiffeomorph.contMDiff, fun y ↦ ?_,
    fun y hy ↦ ?_⟩
  · have hlap := Φ.symm.laplaceBeltrami_comp (x := y)
      ((hw₀_cd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt)
    exact hlap.trans (hw₀_harm _)
  · have hne : Φ.symm y ≠ hypOrigin m := fun h ↦ hy <| by
      have := congrArg Φ h
      rw [Φ.apply_symm_apply, hypCenterIsom_hypOrigin_apply] at this
      exact this
    calc w₀Ext (Φ.symm y) = w₀ (Φ.symm y) := hw₀_eq _ hne
      _ = w (Φ (Φ.symm y)) := rfl
      _ = w y := by rw [Φ.apply_symm_apply]

end SmoothExtension

end Papers.arxiv_1201_4406
end


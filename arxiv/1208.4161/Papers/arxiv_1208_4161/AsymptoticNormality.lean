module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v3), https://arxiv.org/abs/1208.4161v3. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1208_4161.ScoreCLT
public import Papers.arxiv_1208_4161.HessianTaylor
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multi-Quantizer Asymptotic Normality and Cramér–Rao Normalization Limit

This module formalizes Theorem 1 (Eqs. (19)–(20), lines 983–1196) of Shen, Varshney, and Zhu
(`arXiv:1208.4161v3`), proving the asymptotic Cramér–Rao normalization limit and the multivariate
asymptotic normality of the multi-quantizer maximum likelihood estimator $\hat{\theta}_R$:
$$\sqrt{N}(\hat{\theta}_R - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\left(\sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)}(y))\right)^{-1}\right).$$

## Main declarations

- `Papers.arxiv_1208_4161.tendsto_totalSample_mul_inv_fisher_eq`: asymptotic Cramér–Rao
  normalization limit $N_m (\sum_{j=1}^J N_{m,j} \mathcal{I}_j)^{-1} \to (S_\omega^2)^{-1}$.
- `Papers.arxiv_1208_4161.robustMLE_asymptoticNormality_of_consistent`: asymptotic normality of
  any consistent sequence of score roots under `MultiQuantizerRegularity` (without compactness).
- `Papers.arxiv_1208_4161.robustMLE_asymptoticNormality`,
  `Papers.arxiv_1208_4161.robustMLE_asymptoticNormality_of_isCompact`: asymptotic normality of
  approximate maximizers on compact neighborhoods $K \subseteq \Theta$ (and globally when $\Theta$
  is compact).
- `Papers.arxiv_1208_4161.exists_asymptoticallyNormal_robustMLE`: existence of a measurable
  consistent and asymptotically normal local MLE $\hat{\theta}_R \in \Theta$ without compactness of
  $\Theta$.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v3`):
  - Theorem 1 (Eqs. (19)–(20), lines 983–1196): Eqs. (19)–(20) and (33).

## Formalization Notes

- `MultiQuantizerRegularity` does not assume `IsCompact Θ`. Theorem 1 is proved for any
  consistent score root (`robustMLE_asymptoticNormality_of_consistent`), for any approximate
  maximizer on a compact neighborhood $K \subseteq \Theta$ with $\theta^* \in \mathrm{int}\,K$
  (`robustMLE_asymptoticNormality`), and unconditionally as an existence theorem
  (`exists_asymptoticallyNormal_robustMLE`) on arbitrary (possibly unbounded) parameter sets
  $\Theta$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_1208_4161

/-! ### 1. Asymptotic Cramér–Rao Normalization Limit (Eq. (20)) -/

/-- **Asymptotic Cramér–Rao normalization limit (Eq. (20))**: as $N_{m,j} / N_m \to \omega_j$
with $N_m \to \infty$ and nonsingular limiting Fisher information $S_\omega^2 = \sum_{j=1}^J
\omega_j \mathcal{I}(\theta^*; I^{(j)})$, the normalized finite-sample Cramér–Rao bound
$N_m (\sum_{j=1}^J N_{m,j} \mathcal{I}(\theta^*; I^{(j)}))^{-1}$ converges to
$(S_\omega^2)^{-1}$. -/
theorem tendsto_totalSample_mul_inv_fisher_eq {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)).PosDef)
    {N : ℕ → Fin J → ℕ}
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j))) :
    Tendsto
      (fun m ↦ (((∑ j : Fin J, N m j : ℕ) : ℝ)) •
        (∑ j : Fin J, (N m j : ℝ) • discreteFisherMatrix (f j) θ₀)⁻¹)
      atTop (𝓝 (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))⁻¹) := by
  let N_tot : ℕ → ℕ := fun m ↦ ∑ j : Fin J, N m j
  let S_ω : Matrix (Fin d) (Fin d) ℝ :=
    weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)
  let W_m : ℕ → Matrix (Fin d) (Fin d) ℝ := fun m ↦
    ∑ j : Fin J, ((N m j : ℝ) / (N_tot m : ℝ)) • discreteFisherMatrix (f j) θ₀
  have hW_lim : Tendsto W_m atTop (𝓝 S_ω) := by
    dsimp [W_m, S_ω]
    rw [weightedFisherMatrix_def]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (hN_prop j).smul_const (discreteFisherMatrix (f j) θ₀)
  have hW_inv_lim : Tendsto (fun m ↦ (W_m m)⁻¹) atTop (𝓝 S_ω⁻¹) :=
    hS_pos.tendsto_inv hW_lim
  have hW_ev_unit : ∀ᶠ m in atTop, IsUnit (W_m m).det := by
    have hdet_lim : Tendsto (fun m ↦ (W_m m).det) atTop (𝓝 S_ω.det) :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hW_lim
    exact (hdet_lim.eventually_ne hS_pos.det_pos.ne').mono fun _ hm ↦ isUnit_iff_ne_zero.mpr hm
  refine hW_inv_lim.congr' ?_
  filter_upwards [hN_tot_atTop.eventually_ge_atTop 1, hW_ev_unit] with m hm hm_unit
  have hN_pos : (0 : ℝ) < (N_tot m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hfac : ∑ j : Fin J, (N m j : ℝ) • discreteFisherMatrix (f j) θ₀ = (N_tot m : ℝ) • W_m m := by
    dsimp [W_m]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hN_pos.ne']
  let _ : Invertible (N_tot m : ℝ) := invertibleOfNonzero hN_pos.ne'
  rw [hfac, Matrix.inv_smul _ (N_tot m : ℝ) hm_unit, invOf_eq_inv, smul_smul,
    mul_inv_cancel₀ hN_pos.ne', one_smul]

/-! ### 2. Main Theorem 1: Multi-Quantizer Asymptotic Normality and Efficiency -/

private lemma partialDeriv_avgLogLik_at_true {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (N : Fin J → ℕ) (u_all : ∀ j : Fin J, Fin (N j) → 𝒮) (a : Fin d) :
    partialDeriv a (avgMultiLogLikelihood f N u_all) θ₀ =
      (((∑ j : Fin J, N j : ℕ) : ℝ))⁻¹ * multiSampleScore f N θ₀ u_all a := by
  let N_tot : ℕ := ∑ j : Fin J, N j
  have hfun : avgMultiLogLikelihood f N u_all =
      fun θ ↦ ((N_tot : ℝ))⁻¹ *
        ∑ p : Σ j : Fin J, Fin (N j), Real.log (f p.1 θ (u_all p.1 p.2)) := by
    ext θ
    rw [avgMultiLogLikelihood_def, multiLogLikelihood_def]
    simp_rw [singleLogLikelihood_def]
    rw [Fintype.sum_sigma]
  have hcd_each : ∀ p : Σ j : Fin J, Fin (N j),
      DifferentiableAt ℝ (fun θ ↦ Real.log (f p.1 θ (u_all p.1 p.2))) θ₀ := fun p ↦
    (hreg.contDiffAt_log (interior_subset hreg.mem_interior) p.1 (u_all p.1 p.2)).differentiableAt
      (by decide)
  rw [hfun, partialDeriv_def, fderiv_const_mul (DifferentiableAt.fun_sum fun p _ ↦ hcd_each p),
    smul_apply, smul_eq_mul, ← partialDeriv_def]
  have hsum_pd : partialDeriv a
      (fun θ ↦ ∑ p : Σ j : Fin J, Fin (N j), Real.log (f p.1 θ (u_all p.1 p.2))) θ₀ =
      ∑ p : Σ j : Fin J, Fin (N j),
        partialDeriv a (fun θ ↦ Real.log (f p.1 θ (u_all p.1 p.2))) θ₀ := by
    classical
    have h1 : ∀ s : Finset (Σ j : Fin J, Fin (N j)),
        partialDeriv a (fun θ ↦ ∑ p ∈ s, Real.log (f p.1 θ (u_all p.1 p.2))) θ₀ =
          ∑ p ∈ s, partialDeriv a (fun θ ↦ Real.log (f p.1 θ (u_all p.1 p.2))) θ₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [partialDeriv_def]
      | @insert p s hp ih =>
        have hsum_fn : (fun θ ↦ ∑ q ∈ insert p s, Real.log (f q.1 θ (u_all q.1 q.2))) =
            fun θ ↦ Real.log (f p.1 θ (u_all p.1 p.2)) +
              ∑ q ∈ s, Real.log (f q.1 θ (u_all q.1 q.2)) := by
          ext θ; exact Finset.sum_insert hp
        rw [hsum_fn, partialDeriv_def,
          fderiv_fun_add (hcd_each p) (DifferentiableAt.fun_sum fun q _ ↦ hcd_each q),
          add_apply, ← partialDeriv_def, ← partialDeriv_def, Finset.sum_insert hp, ih]
    exact h1 Finset.univ
  rw [hsum_pd]
  congr 1
  rw [multiSampleScore_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [scoreVec_apply]

private lemma exists_entry_ball_of_mem_nhds_matrix {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {U : Set (Matrix (Fin d) (Fin d) ℝ)} (hU : U ∈ 𝓝 S) :
    ∃ δ > 0, ∀ M : Matrix (Fin d) (Fin d) ℝ, (∀ a b, |M a b - S a b| < δ) → M ∈ U := by
  have hcont_of : Continuous (fun f : Fin d → Fin d → ℝ ↦ Matrix.of f) :=
    continuous_matrix fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  have hmem : (fun f : Fin d → Fin d → ℝ ↦ Matrix.of f) ⁻¹' U ∈ 𝓝 (fun a b ↦ S a b) :=
    hcont_of.continuousAt.preimage_mem_nhds hU
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ_pos, fun M hM ↦ ?_⟩
  have hdist : (fun a b ↦ M a b) ∈ Metric.ball (fun a b ↦ S a b) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]; intro a
    rw [dist_pi_lt_iff hδ_pos]; intro b
    rw [Real.dist_eq]
    exact hM a b
  exact hball hdist

private lemma iIndepFun_group_of_sigma {J : ℕ} {𝒮 : Type*} [MeasurableSpace 𝒮] {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    {N : ℕ → Fin J → ℕ} {U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮}
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m)) (m : ℕ) (j : Fin J) :
    iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m) := by
  have hinj : Function.Injective (fun n : Fin (N m j) ↦
      (⟨j, n⟩ : Σ j' : Fin J, Fin (N m j'))) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (hU_indep m).precomp hinj

/-- **Theorem 1 (Eqs. (19)–(20), lines 983–1196), consistent
score-root form**: under `MultiQuantizerRegularity` on an arbitrary (possibly unbounded) parameter
set `Θ` and nonsingularity of $S_\omega^2 = \sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)})$,
any weakly consistent estimator sequence `θ_hat` satisfying the score equation
$\nabla_\theta \bar{l}_m(\hat{\theta}_R) = 0$ with probability tending to $1$ satisfies
$$\sqrt{N_m}(\hat{\theta}_R - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\left(\sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)})\right)^{-1}\right).$$ -/
theorem robustMLE_asymptoticNormality_of_consistent {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)).PosDef)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0))
    (hθ_crit_prob : Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ∃ a : Fin d, partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
        (θ_hat m ω') ≠ 0}) atTop (𝓝 0))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' := by
  classical
  let N_tot : ℕ → ℕ := fun m ↦ ∑ j : Fin J, N m j
  let S_ω : Matrix (Fin d) (Fin d) ℝ :=
    weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)
  have hU_group_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m) :=
    iIndepFun_group_of_sigma hU_indep
  obtain ⟨r, hr_pos, M, hball_sub, hM⟩ := hreg.thirdDeriv_bound
  obtain ⟨C_tay, hC_tay_pos, h_tay⟩ := score_secondOrder_taylor_remainder_bound hreg hball_sub hM
  let R_rem : ∀ m, Ω m → Matrix (Fin d) (Fin d) ℝ := fun m ω' ↦
    Matrix.of fun a b ↦
      if hball : θ_hat m ω' ∈ Metric.ball θ₀ r then
        if hne : θ_hat m ω' - θ₀ ≠ 0 then
          let h := θ_hat m ω' - θ₀
          let rem := partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
              (θ_hat m ω') -
            partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
              θ₀ * h.ofLp c
          (rem / ‖h‖ ^ 2) * h.ofLp b
        else 0
      else 0
  let A_mat : ∀ m, Ω m → Matrix (Fin d) (Fin d) ℝ := fun m ω' ↦
    Matrix.of fun a b ↦
      -(secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ +
        R_rem m ω' a b)
  let C_mat : ∀ m, Ω m → Matrix (Fin d) (Fin d) ℝ := fun m ω' ↦
    if IsUnit (A_mat m ω') then (A_mat m ω')⁻¹ else S_ω⁻¹
  have hU_all_meas : ∀ m,
      Measurable (fun (ω' : Ω m) (j : Fin J) (n : Fin (N m j)) ↦ U m j ω' n) := by
    intro m
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun n ↦ ?_
    intro s _
    have hs_eq : (fun ω' : Ω m ↦ U m j ω' n) ⁻¹' s =
        ⋃ u ∈ s, {ω' : Ω m | U m j ω' n = u} := by
      ext ω'; simp
    rw [hs_eq]
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ hU_meas m j n u
  have hA_meas : ∀ m, AEMeasurable (A_mat m) (P m) := fun m ↦ by
    refine (Matrix.measurable_of (Fin d) (Fin d) ℝ).comp_aemeasurable
      (AEMeasurable.of_eval fun a ↦ AEMeasurable.of_eval fun b ↦ ?_)
    have h2_meas : Measurable (fun ω' : Ω m ↦
        secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀) :=
      (measurable_of_finite (fun u_all : ∀ j : Fin J, Fin (N m j) → 𝒮 ↦
        secondPartialDeriv a b (avgMultiLogLikelihood f (N m) u_all) θ₀)).comp (hU_all_meas m)
    let R_of_obs : (∀ j : Fin J, Fin (N m j) → 𝒮) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u_all θ ↦
        if θ ∈ Metric.ball θ₀ r then
          if θ - θ₀ ≠ 0 then
            let h := θ - θ₀
            let rem := partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ -
              partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ₀ -
              ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) u_all) θ₀ *
                h.ofLp c
            (rem / ‖h‖ ^ 2) * h.ofLp b
          else 0
        else 0
    have hR_obs_meas : ∀ u_all, Measurable (R_of_obs u_all) := by
      intro u_all
      have hfun : avgMultiLogLikelihood f (N m) u_all =
          fun θ ↦ ∑ p : Fin J × 𝒮,
            (((N_tot m : ℝ))⁻¹ * (cellCount (u_all p.1) p.2 : ℝ)) * Real.log (f p.1 θ p.2) := by
        ext θ
        rw [avgMultiLogLikelihood_eq_sum_cellCount, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [N_tot]; ring
      have hcont_ball : ContinuousOn
          (fun θ ↦ partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ)
          (Metric.ball θ₀ r) := by
        intro θ' hθ'
        have hcdAt : ContDiffAt ℝ 2 (avgMultiLogLikelihood f (N m) u_all) θ' := by
          rw [hfun]
          exact ContDiffAt.sum fun p _ ↦ contDiffAt_const.mul
            ((hreg.contDiffAt_log (interior_subset (hball_sub hθ')) p.1 p.2).of_le (by decide))
        have hf : ContinuousAt (fderiv ℝ (avgMultiLogLikelihood f (N m) u_all)) θ' :=
          (hcdAt.fderiv_right (m := 1) (by decide)).continuousAt
        have hev : (fun θ ↦ partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ) =
            fun θ ↦ fderiv ℝ (avgMultiLogLikelihood f (N m) u_all) θ
              (EuclideanSpace.single a 1) := by
          ext θ; exact partialDeriv_def a _ θ
        rw [hev]
        exact (hf.clm_apply continuousAt_const).continuousWithinAt
      have hopen2 : IsOpen {θ : EuclideanSpace ℝ (Fin d) | θ - θ₀ ≠ 0} :=
        isOpen_ne.preimage (continuous_id.sub continuous_const)
      have hcont_inner : ContinuousOn
          (fun θ : EuclideanSpace ℝ (Fin d) ↦
            let h := θ - θ₀
            let rem := partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ -
              partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ₀ -
              ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) u_all) θ₀ *
                h.ofLp c
            (rem / ‖h‖ ^ 2) * h.ofLp b)
          (Metric.ball θ₀ r ∩ {θ | θ - θ₀ ≠ 0}) := by
        refine ContinuousOn.mul ?_ ?_
        · refine ContinuousOn.div ?_ ?_ ?_
          · refine ((hcont_ball.mono Set.inter_subset_left).sub continuousOn_const).sub ?_
            exact continuousOn_finsetSum Finset.univ fun c _ ↦
              continuousOn_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) c).comp
                (continuous_id.sub continuous_const)).continuousOn
          · exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
          · intro θ hθ
            exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ.2)
        · exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) b).comp
            (continuous_id.sub continuous_const)).continuousOn
      have hsub_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦
          if θ ∈ Metric.ball θ₀ r ∩ {θ | θ - θ₀ ≠ 0} then
            let h := θ - θ₀
            let rem := partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ -
              partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ₀ -
              ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) u_all) θ₀ *
                h.ofLp c
            (rem / ‖h‖ ^ 2) * h.ofLp b
          else 0) = R_of_obs u_all := by
        ext θ; dsimp [R_of_obs]
        by_cases h1 : θ ∈ Metric.ball θ₀ r <;> by_cases h2 : θ - θ₀ ≠ 0 <;> simp [h1, h2]
      rw [← hsub_eq]
      refine measurable_of_isOpen fun U hU ↦ ?_
      let s := Metric.ball θ₀ r ∩ {θ | θ - θ₀ ≠ 0}
      have hs_open : IsOpen s := Metric.isOpen_ball.inter hopen2
      have hpre : (fun θ : EuclideanSpace ℝ (Fin d) ↦
          if θ ∈ s then
            let h := θ - θ₀
            let rem := partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ -
              partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ₀ -
              ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) u_all) θ₀ *
                h.ofLp c
            (rem / ‖h‖ ^ 2) * h.ofLp b
          else 0) ⁻¹' U =
          (s ∩ (fun θ : EuclideanSpace ℝ (Fin d) ↦
            let h := θ - θ₀
            let rem := partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ -
              partialDeriv a (avgMultiLogLikelihood f (N m) u_all) θ₀ -
              ∑ c : Fin d, secondPartialDeriv a c (avgMultiLogLikelihood f (N m) u_all) θ₀ *
                h.ofLp c
            (rem / ‖h‖ ^ 2) * h.ofLp b) ⁻¹' U) ∪
          (if (0 : ℝ) ∈ U then sᶜ else ∅) := by
        ext θ
        by_cases hθ : θ ∈ s <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hθ, h0]
      rw [hpre]
      refine (hcont_inner.isOpen_inter_preimage hs_open hU).measurableSet.union ?_
      split_ifs
      · exact hs_open.measurableSet.compl
      · exact MeasurableSet.empty
    have hR_decomp : (fun ω' : Ω m ↦ R_rem m ω' a b) =
        fun ω' ↦ ∑ u_all : (∀ j : Fin J, Fin (N m j) → 𝒮),
          {ω'' : Ω m | (fun j n ↦ U m j ω'' n) = u_all}.indicator
            (fun ω'' ↦ R_of_obs u_all (θ_hat m ω'')) ω' := by
      ext ω'
      rw [Finset.sum_eq_single (fun j n ↦ U m j ω' n)]
      · simp [R_rem, R_of_obs]
      · intro u_all _ hu
        simp [Set.indicator_of_notMem, Ne.symm hu]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hR_meas : AEMeasurable (fun ω' : Ω m ↦ R_rem m ω' a b) (P m) := by
      rw [hR_decomp]
      refine Finset.aemeasurable_fun_sum Finset.univ fun u_all _ ↦ ?_
      have hset : MeasurableSet {ω'' : Ω m | (fun j n ↦ U m j ω'' n) = u_all} :=
        (hU_all_meas m) (measurableSet_singleton u_all)
      exact ((hR_obs_meas u_all).comp_aemeasurable (hθ_meas m)).indicator hset
    exact (h2_meas.aemeasurable.add hR_meas).neg
  have hR_prob : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ |R_rem m ω' a b|}) atTop (𝓝 0) := by
    intro a b ε hε
    let δ : ℝ := min (r / 2) (ε / C_tay)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (div_pos hε hC_tay_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono ?_)
      (hcons δ hδ_pos)
    intro ω' hω'
    simp only [Set.mem_ofPred_eq] at hω' ⊢
    by_contra! hlt
    have hball : θ_hat m ω' ∈ Metric.ball θ₀ r := by
      rw [Metric.mem_ball]
      exact hlt.trans_le ((min_le_left _ _).trans (half_lt_self hr_pos).le)
    have hR_le : |R_rem m ω' a b| ≤ C_tay * dist (θ_hat m ω') θ₀ := by
      dsimp [R_rem]
      rw [ite_eq_left hball]
      by_cases hne : θ_hat m ω' - θ₀ = 0
      · simp only [hne, not_true_eq_false, ↓reduceIte, abs_zero]
        exact mul_nonneg hC_tay_pos.le dist_nonneg
      · rw [ite_eq_left hne]
        let h := θ_hat m ω' - θ₀
        have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hne
        have hrem_le := h_tay (N m) (fun j ↦ U m j ω') (θ_hat m ω') hball a
        have hb_le : |h.ofLp b| ≤ ‖h‖ :=
          (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le h b)
        rw [abs_mul, abs_div, abs_pow, abs_norm, dist_eq_norm]
        calc (|partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') -
                partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
                ∑ c : Fin d, secondPartialDeriv a c
                  (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ * h.ofLp c| /
              ‖h‖ ^ 2) * |h.ofLp b|
            ≤ ((C_tay * ‖h‖ ^ 2) / ‖h‖ ^ 2) * ‖h‖ :=
              mul_le_mul (div_le_div_of_nonneg_right hrem_le (sq_nonneg _)) hb_le
                (abs_nonneg _) (by positivity)
          _ = C_tay * ‖h‖ := by field_simp [hh_pos.ne']
    have hlt_ε : |R_rem m ω' a b| < ε := by
      calc |R_rem m ω' a b| ≤ C_tay * dist (θ_hat m ω') θ₀ := hR_le
        _ < C_tay * δ := mul_lt_mul_of_pos_left hlt hC_tay_pos
        _ ≤ C_tay * (ε / C_tay) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_tay_pos.le
        _ = ε := mul_div_cancel₀ ε hC_tay_pos.ne'
    exact not_le_of_gt hlt_ε hω'
  have hA_prob : ∀ a b : Fin d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ |A_mat m ω' a b - S_ω a b|}) atTop (𝓝 0) := by
    intro a b ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hH := avgMultiHessian_tendstoInProbability hreg hN_atTop hN_prop U hU_meas hU_law
      hU_group_indep a b hε2
    have hR := hR_prob a b (ε / 2) hε2
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
      (by simpa only [add_zero] using hH.add hR)
    have hsub : {ω' : Ω m | ε ≤ |A_mat m ω' a b - S_ω a b|} ⊆
        {ω' : Ω m | ε / 2 ≤ |secondPartialDeriv a b
          (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ - (-S_ω a b)|} ∪
        {ω' : Ω m | ε / 2 ≤ |R_rem m ω' a b|} := by
      intro ω' hω'
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω' ⊢
      by_contra! hboth
      have heq : A_mat m ω' a b - S_ω a b =
          -(secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            (-S_ω a b)) - R_rem m ω' a b := by
        dsimp [A_mat]; ring
      have htri : |A_mat m ω' a b - S_ω a b| ≤
          |secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            (-S_ω a b)| + |R_rem m ω' a b| := by
        rw [heq]
        exact (abs_sub _ _).trans (by rw [abs_neg])
      linarith [hboth.1, hboth.2]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hcont_inv : ContinuousAt Inv.inv S_ω :=
    hS_pos.tendsto_inv (tendsto_id (x := 𝓝 S_ω))
  have hcont_det : ContinuousAt Matrix.det S_ω :=
    (Continuous.matrix_det continuous_id).continuousAt
  have hC_meas : ∀ m, AEMeasurable (C_mat m) (P m) := fun m ↦ by
    have hunit_set : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | IsUnit M} := by
      have heq : {M : Matrix (Fin d) (Fin d) ℝ | IsUnit M} =
          Matrix.det ⁻¹' {x : ℝ | x ≠ 0} := by
        ext M
        simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [heq]
      exact (Continuous.matrix_det continuous_id).measurable isOpen_ne.measurableSet
    have hf_meas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        if IsUnit M then M⁻¹ else S_ω⁻¹) :=
      Measurable.ite hunit_set TauCeti.measurable_matrix_inv measurable_const
    exact hf_meas.comp_aemeasurable (hA_meas m)
  have hdet_mem : {M : Matrix (Fin d) (Fin d) ℝ |
      |M.det - S_ω.det| < |S_ω.det|} ∈ 𝓝 S_ω :=
    hcont_det.preimage_mem_nhds
      (Metric.ball_mem_nhds S_ω.det (abs_pos.mpr hS_pos.det_pos.ne'))
  obtain ⟨δ_unit, hδ_unit_pos, hδ_unit⟩ := exists_entry_ball_of_mem_nhds_matrix hdet_mem
  have h_isUnit_ball : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (∀ a b, |M a b - S_ω a b| < δ_unit) → IsUnit M := fun M hM_entry ↦ by
    have hdet_lt : |M.det - S_ω.det| < |S_ω.det| := hδ_unit M hM_entry
    have hne : M.det ≠ 0 := by
      intro h0; rw [h0, zero_sub, abs_neg] at hdet_lt; exact lt_irrefl _ hdet_lt
    exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)
  have hC_prob : ∀ r_idx c_idx : Fin d, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ |C_mat m ω' r_idx c_idx - S_ω⁻¹ r_idx c_idx|})
        atTop (𝓝 0) := by
    intro r_idx c_idx ε hε
    have hcont_entry : ContinuousAt
        (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹ r_idx c_idx) S_ω :=
      ((continuous_id.matrix_elem r_idx c_idx).continuousAt).comp hcont_inv
    have hinv_mem : {M : Matrix (Fin d) (Fin d) ℝ |
        |M⁻¹ r_idx c_idx - S_ω⁻¹ r_idx c_idx| < ε} ∈ 𝓝 S_ω :=
      hcont_entry.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    obtain ⟨δ_inv, hδ_inv_pos, hδ_inv⟩ := exists_entry_ball_of_mem_nhds_matrix hinv_mem
    let δ₀ : ℝ := min δ_unit δ_inv
    have hδ₀_pos : 0 < δ₀ := lt_min hδ_unit_pos hδ_inv_pos
    have h_sum_e : Tendsto (fun m ↦ ∑ p : Fin d × Fin d,
        (P m).real {ω' : Ω m | δ₀ ≤ |A_mat m ω' p.1 p.2 - S_ω p.1 p.2|}) atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (Fin d × Fin d))
          fun (p : Fin d × Fin d) _ ↦ hA_prob p.1 p.2 δ₀ hδ₀_pos
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun m ↦ (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le _)) h_sum_e
    intro ω' hω'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω' ⊢
    by_contra! hlt
    have hunit : IsUnit (A_mat m ω') :=
      h_isUnit_ball (A_mat m ω') fun a b ↦ (hlt (a, b)).trans_le (min_le_left _ _)
    have hentry_lt : |((A_mat m ω')⁻¹) r_idx c_idx - S_ω⁻¹ r_idx c_idx| < ε :=
      hδ_inv (A_mat m ω') fun a b ↦ (hlt (a, b)).trans_le (min_le_right _ _)
    simp only [C_mat, ite_eq_left hunit] at hω'
    exact not_le_of_gt hentry_lt hω'
  let Z_score : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := id
  have hZ_score : HasLaw Z_score (multivariateGaussian 0 S_ω) (multivariateGaussian 0 S_ω) :=
    HasLaw.id
  have hscore_clt := normalizedMultiScore_tendstoInDistribution hreg hN_tot_atTop hN_prop U
    hU_meas hU_law hU_indep hZ_score
  have hslutsky := hscore_clt.matrix_toEuclideanLin_of_tendsto_measure_entrywise hC_meas hC_prob
  have hS_inv_symm : (S_ω⁻¹)ᵀ = S_ω⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have htr : S_ωᵀ = S_ω := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS_pos.isHermitian.eq]
    rw [htr]
  have hlaw_target : HasLaw (fun z : EuclideanSpace ℝ (Fin d) ↦ S_ω⁻¹.toEuclideanLin (Z_score z))
      (multivariateGaussian 0 S_ω⁻¹) (multivariateGaussian 0 S_ω) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ S_ω⁻¹.toEuclideanLin z) :=
      S_ω⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
    refine ⟨hcont.measurable.aemeasurable, ?_⟩
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hS_pos.posSemidef S_ω⁻¹ 0
    simp only [add_zero, map_zero, hS_inv_symm] at haff
    have hmul : S_ω⁻¹ * S_ω * S_ω⁻¹ = S_ω⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS_pos.det_pos.ne'), Matrix.one_mul]
    rw [hmul] at haff
    exact haff
  have hV_meas : ∀ m, AEMeasurable
      (fun ω' : Ω m ↦ Real.sqrt (N_tot m : ℝ) • (θ_hat m ω' - θ₀)) (P m) := fun m ↦
    ((hθ_meas m).fun_sub aemeasurable_const).const_smul (Real.sqrt (N_tot m : ℝ))
  have h_agree : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ε ≤ dist
        (Real.sqrt (N_tot m : ℝ) • (θ_hat m ω' - θ₀))
        ((C_mat m ω').toEuclideanLin
          ((Real.sqrt (N_tot m : ℝ))⁻¹ • multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω')))})
      atTop (𝓝 0) := by
    intro ε hε
    have h_bad_sum : Tendsto (fun m ↦
        ((P m).real {ω' : Ω m | r ≤ dist (θ_hat m ω') θ₀} +
          (P m).real {ω' : Ω m | ∃ a : Fin d, partialDeriv a
            (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') ≠ 0}) +
        ∑ p : Fin d × Fin d, (P m).real {ω' : Ω m | δ_unit ≤ |A_mat m ω' p.1 p.2 - S_ω p.1 p.2|})
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun m ↦ ∑ p : Fin d × Fin d,
          (P m).real {ω' : Ω m | δ_unit ≤ |A_mat m ω' p.1 p.2 - S_ω p.1 p.2|}) atTop (𝓝 0) := by
        simpa only [Finset.sum_const, nsmul_zero] using
          tendsto_finsetSum (Finset.univ : Finset (Fin d × Fin d))
            fun (p : Fin d × Fin d) _ ↦ hA_prob p.1 p.2 δ_unit hδ_unit_pos
      simpa only [add_zero] using ((hcons r hr_pos).add hθ_crit_prob).add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_bad_sum
    filter_upwards [hN_tot_atTop.eventually_ge_atTop 1] with m hm
    have hN_pos : (0 : ℝ) < (N_tot m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hsqrt_pos : 0 < Real.sqrt (N_tot m : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsub : {ω' : Ω m | ε ≤ dist
        (Real.sqrt (N_tot m : ℝ) • (θ_hat m ω' - θ₀))
        ((C_mat m ω').toEuclideanLin
          ((Real.sqrt (N_tot m : ℝ))⁻¹ • multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω')))} ⊆
        ({ω' : Ω m | r ≤ dist (θ_hat m ω') θ₀} ∪
          {ω' : Ω m | ∃ a : Fin d, partialDeriv a
            (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') ≠ 0}) ∪
        ⋃ p : Fin d × Fin d, {ω' : Ω m | δ_unit ≤ |A_mat m ω' p.1 p.2 - S_ω p.1 p.2|} := by
      intro ω' hω'
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hω' ⊢
      by_contra! hgood
      obtain ⟨⟨hball_lt, hcrit_all⟩, hentry_lt⟩ := hgood
      have hball : θ_hat m ω' ∈ Metric.ball θ₀ r := Metric.mem_ball.mpr hball_lt
      have hunit : IsUnit (A_mat m ω') := h_isUnit_ball (A_mat m ω') fun a b ↦ hentry_lt (a, b)
      have hlin_eq : (A_mat m ω').toEuclideanLin
          (Real.sqrt (N_tot m : ℝ) • (θ_hat m ω' - θ₀)) =
          (Real.sqrt (N_tot m : ℝ))⁻¹ •
            multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') := by
        ext a
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          PiLp.smul_apply, smul_eq_mul, A_mat, Matrix.of_apply]
        have hcrit_a : partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
            (θ_hat m ω') = 0 := hcrit_all a
        have hscore_a : partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ =
            (N_tot m : ℝ)⁻¹ * multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') a :=
          partialDeriv_avgLogLik_at_true hreg (N m) (fun j ↦ U m j ω') a
        have hrow_sum : ∑ b : Fin d,
            -(secondPartialDeriv a b (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ +
              R_rem m ω' a b) * (Real.sqrt (N_tot m : ℝ) * (θ_hat m ω' - θ₀).ofLp b) =
            Real.sqrt (N_tot m : ℝ) *
              (-(∑ b : Fin d, secondPartialDeriv a b
                  (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ *
                  (θ_hat m ω' - θ₀).ofLp b +
                ∑ b : Fin d, R_rem m ω' a b * (θ_hat m ω' - θ₀).ofLp b)) := by
          rw [← Finset.sum_add_distrib, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        have hrem_sum : ∑ b : Fin d, R_rem m ω' a b * (θ_hat m ω' - θ₀).ofLp b =
            partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') -
            partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
            ∑ c : Fin d, secondPartialDeriv a c
              (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ *
              (θ_hat m ω' - θ₀).ofLp c := by
          by_cases hne : θ_hat m ω' - θ₀ = 0
          · have hθeq : θ_hat m ω' = θ₀ := sub_eq_zero.mp hne
            simp [R_rem, hθeq]
          · have hR_eval : ∀ b : Fin d, R_rem m ω' a b =
                ((partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
                    (θ_hat m ω') -
                  partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
                  ∑ c : Fin d, secondPartialDeriv a c
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ *
                    (θ_hat m ω' - θ₀).ofLp c) /
                  ‖θ_hat m ω' - θ₀‖ ^ 2) * (θ_hat m ω' - θ₀).ofLp b := fun b ↦ by
              dsimp [R_rem]
              rw [ite_eq_left hball, ite_eq_left hne]
            simp_rw [hR_eval]
            let h := θ_hat m ω' - θ₀
            have hnorm_sq : ∑ b : Fin d, h.ofLp b * h.ofLp b = ‖h‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs, sq]
            calc ∑ b : Fin d, (((partialDeriv a
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') -
                  partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
                  ∑ c : Fin d, secondPartialDeriv a c
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ * h.ofLp c) /
                  ‖h‖ ^ 2) * h.ofLp b) * h.ofLp b
                = ((partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
                    (θ_hat m ω') -
                  partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
                  ∑ c : Fin d, secondPartialDeriv a c
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ * h.ofLp c) /
                  ‖h‖ ^ 2) * ∑ b : Fin d, h.ofLp b * h.ofLp b := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
                    (θ_hat m ω') -
                  partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ -
                  ∑ c : Fin d, secondPartialDeriv a c
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ * h.ofLp c := by
                  rw [hnorm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
        rw [hrow_sum, hrem_sum, hcrit_a, hscore_a]
        have hsqrt_inv : Real.sqrt (N_tot m : ℝ) * (N_tot m : ℝ)⁻¹ =
            (Real.sqrt (N_tot m : ℝ))⁻¹ := by
          nth_rw 2 [← Real.mul_self_sqrt hN_pos.le]
          field_simp [hsqrt_pos.ne']
        calc Real.sqrt (N_tot m : ℝ) *
              (-(∑ b : Fin d, secondPartialDeriv a b
                  (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ *
                  (θ_hat m ω' - θ₀).ofLp b +
                (0 - (N_tot m : ℝ)⁻¹ * multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') a -
                  ∑ c : Fin d, secondPartialDeriv a c
                    (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) θ₀ *
                    (θ_hat m ω' - θ₀).ofLp c)))
            = (Real.sqrt (N_tot m : ℝ) * (N_tot m : ℝ)⁻¹) *
                multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') a := by ring
          _ = (Real.sqrt (N_tot m : ℝ))⁻¹ *
                multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω') a := by
              rw [hsqrt_inv]
      have hV_eq_CU : (C_mat m ω').toEuclideanLin
          ((Real.sqrt (N_tot m : ℝ))⁻¹ • multiSampleScore f (N m) θ₀ (fun j ↦ U m j ω')) =
          Real.sqrt (N_tot m : ℝ) • (θ_hat m ω' - θ₀) := by
        dsimp [C_mat]
        rw [ite_eq_left hunit, ← hlin_eq]
        ext a
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
          Matrix.one_mulVec]
      rw [hV_eq_CU, dist_self] at hω'
      exact not_le_of_gt hε hω'
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le _)))
  have hV_lim := MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hslutsky hV_meas
    h_agree
  have hpm_eq : (⟨(multivariateGaussian 0 S_ω).map
      (fun z : EuclideanSpace ℝ (Fin d) ↦ S_ω⁻¹.toEuclideanLin (Z_score z)), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      ⟨P'.map Y, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_target.map_eq.trans hY.map_eq.symm)
  exact ⟨hV_meas, hY.aemeasurable, hpm_eq ▸ hV_lim.tendsto⟩

/-- **Theorem 1 (Eqs. (19)–(20), lines 983–1196)**: under
`MultiQuantizerRegularity` on an arbitrary (possibly unbounded) parameter set `Θ` and
nonsingularity of $S_\omega^2 = \sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)})$, if
`K ⊆ Θ` is any compact neighborhood with `θ₀ ∈ interior K`, $N_{m,j} \to \infty$,
$N_{m,j} / N_m \to \omega_j$, and $\hat{\theta}_R \in K$ is an approximate maximizer of the
multi-quantizer log-likelihood on `K` satisfying the interior score equation
$\nabla_\theta \bar{l}_m(\hat{\theta}_R) = 0$ whenever $\hat{\theta}_R \in \mathrm{int}\,K$, then
$$\sqrt{N_m}(\hat{\theta}_R - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\left(\sum_{j=1}^J \omega_j \mathcal{I}(\theta^*; I^{(j)})\right)^{-1}\right).$$ -/
theorem robustMLE_asymptoticNormality {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)).PosDef)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ interior K)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, interior_subset hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior K → ∀ a : Fin d,
      partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' := by
  have hU_group_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m) :=
    iIndepFun_group_of_sigma hU_indep
  have hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ robustMLE_tendstoInProbability hreg hK_comp hK_sub (interior_subset hθ₀_K)
      hN_atTop hN_prop U hU_meas hU_law hU_group_indep hθ_mem hθ_max hε
  obtain ⟨δ_K, hδ_K_pos, hball_K⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hθ₀_K)
  have hcrit_prob : Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ∃ a : Fin d, partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
        (θ_hat m ω') ≠ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono ?_)
      (hcons δ_K hδ_K_pos)
    intro ω' hω'
    simp only [Set.mem_ofPred_eq] at hω' ⊢
    by_contra! hlt
    obtain ⟨a, ha⟩ := hω'
    exact ha (hθ_crit m ω' (hball_K (Metric.mem_ball.mpr hlt)) a)
  exact robustMLE_asymptoticNormality_of_consistent hreg hS_pos hN_atTop hN_tot_atTop hN_prop
    U hU_meas hU_law hU_indep hθ_meas hcons hcrit_prob hY

/-- **Global compact-domain Theorem 1**: specialization of `robustMLE_asymptoticNormality` to
global approximate maximizers on `Θ` when `Θ` is compact. -/
theorem robustMLE_asymptoticNormality_of_isCompact {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hΘ : IsCompact Θ)
    (hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)).PosDef)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior Θ → ∀ a : Fin d,
      partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' :=
  robustMLE_asymptoticNormality hreg hS_pos hΘ Subset.rfl hreg.mem_interior hN_atTop hN_tot_atTop
    hN_prop U hU_meas hU_law hU_indep hθ_meas hθ_mem hθ_max hθ_crit hY

/-- **Existence of a consistent and asymptotically efficient multi-quantizer MLE (Theorem 1,
Eqs. (19)–(20), lines 983–1196)**: under `MultiQuantizerRegularity` on an
arbitrary (possibly unbounded) parameter set `Θ` and nonsingularity of $S_\omega^2$, there exists
a measurable estimator sequence `θ_hat m` in `Θ` that is weakly consistent, solves the score
equation with probability tending to `1`, and is asymptotically normal with covariance
$(S_\omega^2)^{-1}$. -/
theorem exists_asymptoticallyNormal_robustMLE {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hS_pos : (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀)).PosDef)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (p : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m p.1 ω' p.2) (P m))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω (fun j ↦ discreteFisherMatrix (f j) θ₀))⁻¹) P') :
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d),
      (∀ m, Measurable (θ_hat m)) ∧
      (∀ m ω', θ_hat m ω' ∈ Θ) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ (P m).real {ω' : Ω m |
        ∃ a : Fin d, partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
          (θ_hat m ω') ≠ 0}) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
        atTop Y P P' := by
  have hU_group_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m) :=
    iIndepFun_group_of_sigma hU_indep
  obtain ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit⟩ :=
    exists_consistent_localRobustMLE hreg hN_atTop hN_prop U hU_meas hU_law hU_group_indep
  exact ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit,
    robustMLE_asymptoticNormality_of_consistent hreg hS_pos hN_atTop hN_tot_atTop hN_prop
      U hU_meas hU_law hU_indep (fun m ↦ (hθ_meas m).aemeasurable) hcons hcrit hY⟩

end Papers.arxiv_1208_4161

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

public import Papers.arxiv_1208_4161.AsymptoticNormality

/-!
# Single-Quantizer MLE Asymptotic Normality and Quantized-Sensor Specializations

This module formalizes Lemma 1 (Eq. (15), lines 562–607) and the end-to-end quantized-sensor
`quantizedPmf` specializations of Lemma 1 and Theorem 1 (Eqs. (19)–(20), lines 983–1196) of Shen,
Varshney, and Zhu (`arXiv:1208.4161v3`).

## Main declarations

- `Papers.arxiv_1208_4161.singleQuantizerMLE_tendstoInProbability`,
  `Papers.arxiv_1208_4161.singleQuantizerMLE_tendstoInProbability_of_isCompact`: consistency of the
  single-quantizer MLE ($J = 1$) on compact neighborhoods $K \subseteq \Theta$ (and globally when
  $\Theta$ is compact).
- `Papers.arxiv_1208_4161.singleQuantizerMLE_asymptoticNormality_of_consistent`,
  `Papers.arxiv_1208_4161.singleQuantizerMLE_asymptoticNormality`,
  `Papers.arxiv_1208_4161.singleQuantizerMLE_asymptoticNormality_of_isCompact`,
  `Papers.arxiv_1208_4161.exists_asymptoticallyNormal_singleQuantizerMLE`: asymptotic normality
  $\sqrt{N}(\hat{\theta} - \theta^*) \xrightarrow{d} \mathcal{N}(0, \mathcal{I}^{-1})$ for $J = 1$
  without assuming compactness of $\Theta$.
- `Papers.arxiv_1208_4161.robustMLE_quantized_asymptoticNormality`,
  `Papers.arxiv_1208_4161.exists_asymptoticallyNormal_quantized_robustMLE`: end-to-end Theorem 1 on
  `quantizedPmf p (I j)`.
- `Papers.arxiv_1208_4161.singleQuantizerMLE_quantized_asymptoticNormality`,
  `Papers.arxiv_1208_4161.exists_asymptoticallyNormal_quantized_singleQuantizerMLE`: end-to-end
  Lemma 1 on `quantizedPmf p I`.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v3`):
  - Lemma 1 (Eq. (15), lines 562–607):
    `singleQuantizerMLE_tendstoInProbability`, `singleQuantizerMLE_asymptoticNormality`,
    `exists_asymptoticallyNormal_singleQuantizerMLE`,
    `singleQuantizerMLE_quantized_asymptoticNormality`,
    `exists_asymptoticallyNormal_quantized_singleQuantizerMLE`.
  - Theorem 1 (Eqs. (19)–(20), lines 983–1196):
    `robustMLE_quantized_asymptoticNormality`,
    `exists_asymptoticallyNormal_quantized_robustMLE`.

## Formalization Notes

- Neither `CasellaBergerRegularity` nor `MultiQuantizerRegularity` assumes `IsCompact Θ`.
  All results hold on arbitrary (possibly unbounded) parameter sets `Θ` with `θ₀ ∈ interior Θ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Main Lemma 1: Single-Quantizer Consistency and Asymptotic Normality -/

private lemma oneGroup_prop_tendsto {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop) :
    ∀ j : Fin 1,
      Tendsto (fun m ↦ ((fun _ : Fin 1 ↦ N m) j : ℝ) /
        ((∑ j' : Fin 1, (fun _ : Fin 1 ↦ N m) j' : ℕ) : ℝ)) atTop
        (𝓝 ((fun _ : Fin 1 ↦ (1 : ℝ)) j)) := by
  intro j
  have hev : ∀ᶠ m in atTop,
      ((fun _ : Fin 1 ↦ N m) j : ℝ) / ((∑ j' : Fin 1, (fun _ : Fin 1 ↦ N m) j' : ℕ) : ℝ) =
        1 := by
    filter_upwards [hN_atTop.eventually_ge_atTop 1] with m hm
    have hpos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    simp [div_self hpos.ne']
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma oneGroup_isApproxMaximizer {d : ℕ} {𝒮 : Type*}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : θ₀ ∈ K) {N : ℕ → ℕ} (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, hθ₀⟩ (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩)) :
    IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N m)
        (fun _ : Fin 1 ↦ U m ω') θ.1)
      ⟨θ₀, hθ₀⟩ (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩) := by
  have hfun : (fun m ω' (θ : K) ↦ avgMultiLogLikelihood (fun _ : Fin 1 ↦ f)
      (fun _ : Fin 1 ↦ N m) (fun _ : Fin 1 ↦ U m ω') θ.1) =
      fun m ω' (θ : K) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1 := by
    ext m ω' θ
    rw [avgMultiLogLikelihood_def, multiLogLikelihood_def]
    simp
  rwa [hfun]

/-- **Lemma 1 consistency part (Eq. (15), lines 562–607)**: for a single
quantizer profile ($J = 1$) satisfying `CasellaBergerRegularity` on an arbitrary (possibly
unbounded) parameter set `Θ`, any approximate maximizer on a compact subset `K ⊆ Θ` containing `θ₀`
converges in probability to $\theta^*$ as $N_m \to \infty$. -/
theorem singleQuantizerMLE_tendstoInProbability {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ K)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) :=
  robustMLE_tendstoInProbability hreg.toMultiQuantizerRegularity hK_comp hK_sub hθ₀_K
    (fun _ ↦ hN_atTop) (oneGroup_prop_tendsto hN_atTop)
    (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u) (fun m _ n u ↦ hU_law m n u)
    (fun m _ ↦ hU_indep m) hθ_mem
    (oneGroup_isApproxMaximizer hθ₀_K U hθ_mem hθ_max) hε

/-- **Global compact-domain Lemma 1 consistency**: specialization of
`singleQuantizerMLE_tendstoInProbability` to `K = Θ` when `Θ` is compact. -/
theorem singleQuantizerMLE_tendstoInProbability_of_isCompact {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hΘ : IsCompact Θ)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) :=
  singleQuantizerMLE_tendstoInProbability hreg hΘ Subset.rfl (interior_subset hreg.mem_interior)
    hN_atTop U hU_meas hU_law hU_indep hθ_mem hθ_max hε

private lemma oneGroup_weightedFisher_eq {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    weightedFisherMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ discreteFisherMatrix f θ₀) = discreteFisherMatrix f θ₀ := by
  rw [weightedFisherMatrix_def]; simp

private lemma oneGroup_iIndepFun {𝒮 : Type*} [MeasurableSpace 𝒮] {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    {N : ℕ → ℕ} {U : ∀ m, Ω m → Fin (N m) → 𝒮}
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m)) (m : ℕ) :
    iIndepFun
      (fun (p : Σ _ : Fin 1, Fin (N m)) (ω' : Ω m) ↦ (fun _ : Fin 1 ↦ U m) p.1 ω' p.2)
      (P m) :=
  iIndepFun.precomp (g := fun p : Σ _ : Fin 1, Fin (N m) ↦ p.2)
    (fun _ _ h ↦ Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h)) (hU_indep m)

private lemma oneGroup_avgMultiLogLikelihood_eq {d : ℕ} {𝒮 : Type*}
    (f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ) (N : ℕ) (u : Fin N → 𝒮) :
    avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N) (fun _ : Fin 1 ↦ u) =
      fun θ ↦ ((N : ℝ))⁻¹ * singleLogLikelihood f u θ := by
  ext θ; rw [avgMultiLogLikelihood_def, multiLogLikelihood_def]; simp

/-- **Lemma 1 asymptotic normality (Eq. (15), lines 562–607), consistent
score-root form**: under `CasellaBergerRegularity` on an arbitrary (possibly unbounded) `Θ` and
nonsingularity of $\mathcal{I}(\theta^*, I(y))$, any weakly consistent sequence solving the score
equation with probability tending to `1` converges in distribution:
$$\sqrt{N}(\hat{\theta} - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\mathcal{I}^{-1}(\theta^*, I(y))\right).$$ -/
theorem singleQuantizerMLE_asymptoticNormality_of_consistent {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hI_pos : (discreteFisherMatrix f θ₀).PosDef)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0))
    (hθ_crit_prob : Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ∃ a : Fin d, partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ)
        (θ_hat m ω') ≠ 0}) atTop (𝓝 0))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix f θ₀)⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' := by
  have hS1 := oneGroup_weightedFisher_eq f θ₀
  have hθ_crit1 : Tendsto (fun m ↦ (P m).real {ω' : Ω m |
      ∃ a : Fin d, partialDeriv a (avgMultiLogLikelihood (fun _ : Fin 1 ↦ f)
        (fun _ : Fin 1 ↦ N m) (fun _ : Fin 1 ↦ U m ω')) (θ_hat m ω') ≠ 0}) atTop (𝓝 0) := by
    simpa only [oneGroup_avgMultiLogLikelihood_eq] using hθ_crit_prob
  have hthm := robustMLE_asymptoticNormality_of_consistent hreg.toMultiQuantizerRegularity
    (hS1.symm ▸ hI_pos) (fun _ ↦ hN_atTop) (by simpa using hN_atTop)
    (oneGroup_prop_tendsto hN_atTop) (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u)
    (fun m _ n u ↦ hU_law m n u) (oneGroup_iIndepFun hU_indep) hθ_meas hcons hθ_crit1
    (hS1.symm ▸ hY)
  simpa using hthm

/-- **Lemma 1 asymptotic normality (Eq. (15), lines 562–607)**: for a
single quantizer profile ($J = 1$) satisfying `CasellaBergerRegularity` on an arbitrary (possibly
unbounded) parameter set `Θ` and nonsingularity of the single-sample Fisher information matrix
$\mathcal{I}(\theta^*, I(y))$, any approximate maximizer on a compact neighborhood `K ⊆ Θ` with
`θ₀ ∈ interior K` solving the interior score equation converges in distribution:
$$\sqrt{N}(\hat{\theta} - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\mathcal{I}^{-1}(\theta^*, I(y))\right)$$
(paired with `singleQuantizerMLE_tendstoInProbability` for consistency and
`discreteCramerRao_single_le` for the single-sample Cramér–Rao lower bound). -/
theorem singleQuantizerMLE_asymptoticNormality {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hI_pos : (discreteFisherMatrix f θ₀).PosDef)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ interior K)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, interior_subset hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior K → ∀ a : Fin d,
      partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ)
        (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix f θ₀)⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' := by
  have hS1 := oneGroup_weightedFisher_eq f θ₀
  have hθ_crit1 : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior K → ∀ a : Fin d,
      partialDeriv a (avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N m)
        (fun _ : Fin 1 ↦ U m ω')) (θ_hat m ω') = 0 := by
    intro m ω' hmem a
    rw [oneGroup_avgMultiLogLikelihood_eq]
    exact hθ_crit m ω' hmem a
  have hthm := robustMLE_asymptoticNormality hreg.toMultiQuantizerRegularity
    (hS1.symm ▸ hI_pos) hK_comp hK_sub hθ₀_K (fun _ ↦ hN_atTop) (by simpa using hN_atTop)
    (oneGroup_prop_tendsto hN_atTop) (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u)
    (fun m _ n u ↦ hU_law m n u) (oneGroup_iIndepFun hU_indep) hθ_meas hθ_mem
    (oneGroup_isApproxMaximizer (interior_subset hθ₀_K) U hθ_mem hθ_max)
    hθ_crit1 (hS1.symm ▸ hY)
  simpa using hthm

/-- **Global compact-domain Lemma 1 asymptotic normality**: specialization of
`singleQuantizerMLE_asymptoticNormality` to `K = Θ` when `Θ` is compact. -/
theorem singleQuantizerMLE_asymptoticNormality_of_isCompact {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hΘ : IsCompact Θ)
    (hI_pos : (discreteFisherMatrix f θ₀).PosDef)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior Θ → ∀ a : Fin d,
      partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ)
        (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix f θ₀)⁻¹) P') :
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' :=
  singleQuantizerMLE_asymptoticNormality hreg hI_pos hΘ Subset.rfl hreg.mem_interior hN_atTop
    U hU_meas hU_law hU_indep hθ_meas hθ_mem hθ_max hθ_crit hY

/-- **Existence of a consistent and asymptotically efficient single-quantizer MLE (Lemma 1,
Eq. (15), lines 562–607)**: under `CasellaBergerRegularity` on an arbitrary (possibly
unbounded) parameter set `Θ` and nonsingularity of $\mathcal{I}(\theta^*, I(y))$, there exists a
measurable estimator sequence `θ_hat m` in `Θ` that is weakly consistent, solves the score equation
with probability tending to `1`, and is asymptotically normal with covariance
$\mathcal{I}^{-1}(\theta^*, I(y))$. -/
theorem exists_asymptoticallyNormal_singleQuantizerMLE {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
    (hI_pos : (discreteFisherMatrix f θ₀).PosDef)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (f θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix f θ₀)⁻¹) P') :
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d),
      (∀ m, Measurable (θ_hat m)) ∧
      (∀ m ω', θ_hat m ω' ∈ Θ) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ (P m).real {ω' : Ω m |
        ∃ a : Fin d, partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ)
          (θ_hat m ω') ≠ 0}) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
        atTop Y P P' := by
  have hS1 := oneGroup_weightedFisher_eq f θ₀
  obtain ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist⟩ :=
    exists_asymptoticallyNormal_robustMLE hreg.toMultiQuantizerRegularity
      (hS1.symm ▸ hI_pos) (fun _ ↦ hN_atTop) (by simpa using hN_atTop)
      (oneGroup_prop_tendsto hN_atTop) (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u)
      (fun m _ n u ↦ hU_law m n u) (oneGroup_iIndepFun hU_indep) (hS1.symm ▸ hY)
  refine ⟨θ_hat, hθ_meas, hθ_mem, hcons, ?_, ?_⟩
  · simpa only [oneGroup_avgMultiLogLikelihood_eq] using hcrit
  · simpa using hdist

/-! ### 2. End-to-End Quantized-Sensor Specialization (Theorem 1 and Lemma 1 on `quantizedPmf`) -/

/-- **Theorem 1 (quantized-sensor formulation, Eqs. (19)–(20), lines 983–1196)**:
for a continuous sensor-network joint density `p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ`
and `J` quantizer profiles `I : Fin J → QuantizerProfile L k`, if the induced categorical PMFs
`quantizedPmf p (I j)` satisfy `MultiQuantizerRegularity` on `Θ` (possibly unbounded) and
nonsingularity of `S_ω = ∑ j, ω j • discreteFisherMatrix (quantizedPmf p (I j)) θ₀`, then any
approximate maximizer `θ_hat` on a compact neighborhood `K ⊆ Θ` with `θ₀ ∈ interior K` is weakly
consistent (`θ_hat →_p θ₀`), asymptotically normal with covariance `S_ω⁻¹`, and achieves the
asymptotic Cramér–Rao normalization limit. -/
theorem robustMLE_quantized_asymptoticNormality {d J L : ℕ} {k : Fin L → ℕ}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : Fin J → QuantizerProfile L k} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : MultiQuantizerRegularity Θ (fun j ↦ quantizedPmf p (I j)) ω θ₀)
    (hS_pos : (weightedFisherMatrix ω
      (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀)).PosDef)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ interior K)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → (Fin L → Fin 2))
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u,
      (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (quantizedPmf p (I j) θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (q : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m q.1 ω' q.2) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦
        avgMultiLogLikelihood (fun j ↦ quantizedPmf p (I j)) (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, interior_subset hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior K → ∀ a : Fin d,
      partialDeriv a
        (avgMultiLogLikelihood (fun j ↦ quantizedPmf p (I j)) (N m) (fun j ↦ U m j ω'))
        (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω
        (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀))⁻¹) P') :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' ∧
    Tendsto
      (fun m ↦ (((∑ j : Fin J, N m j : ℕ) : ℝ)) •
        (∑ j : Fin J, (N m j : ℝ) • discreteFisherMatrix (quantizedPmf p (I j)) θ₀)⁻¹)
      atTop (𝓝 (weightedFisherMatrix ω
        (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀))⁻¹) := by
  have hU_grp : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m) := fun m j ↦
    (hU_indep m).precomp (g := fun n : Fin (N m j) ↦ (⟨j, n⟩ : Σ j' : Fin J, Fin (N m j')))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact ⟨fun ε hε ↦ robustMLE_tendstoInProbability hreg hK_comp hK_sub (interior_subset hθ₀_K)
      hN_atTop hN_prop U hU_meas hU_law hU_grp hθ_mem hθ_max hε,
    robustMLE_asymptoticNormality hreg hS_pos hK_comp hK_sub hθ₀_K hN_atTop hN_tot_atTop hN_prop
      U hU_meas hU_law hU_indep hθ_meas hθ_mem hθ_max hθ_crit hY,
    tendsto_totalSample_mul_inv_fisher_eq hS_pos hN_tot_atTop hN_prop⟩

/-- **Theorem 1 (quantized-sensor existence formulation, Eqs. (19)–(20), lines 983–1196)**: under
`MultiQuantizerRegularity` of
`fun j ↦ quantizedPmf p (I j)` on an arbitrary (possibly unbounded) parameter set `Θ`, there exists
a measurable local MLE sequence `θ_hat` in `Θ` that is weakly consistent, solves the score
equation with probability tending to `1`, is asymptotically normal with covariance `S_ω⁻¹`, and
achieves the asymptotic Cramér–Rao normalization limit. -/
theorem exists_asymptoticallyNormal_quantized_robustMLE {d J L : ℕ} {k : Fin L → ℕ}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : Fin J → QuantizerProfile L k} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : MultiQuantizerRegularity Θ (fun j ↦ quantizedPmf p (I j)) ω θ₀)
    (hS_pos : (weightedFisherMatrix ω
      (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀)).PosDef)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_tot_atTop : Tendsto (fun m ↦ ∑ j : Fin J, N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → (Fin L → Fin 2))
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u,
      (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (quantizedPmf p (I j) θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun (q : Σ j : Fin J, Fin (N m j)) (ω' : Ω m) ↦
      U m q.1 ω' q.2) (P m))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0
      (weightedFisherMatrix ω
        (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀))⁻¹) P') :
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d),
      (∀ m, Measurable (θ_hat m)) ∧
      (∀ m ω', θ_hat m ω' ∈ Θ) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ (P m).real {ω' : Ω m |
        ∃ a : Fin d, partialDeriv a
          (avgMultiLogLikelihood (fun j ↦ quantizedPmf p (I j)) (N m) (fun j ↦ U m j ω'))
          (θ_hat m ω') ≠ 0}) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun m (ω' : Ω m) ↦ Real.sqrt ((∑ j : Fin J, N m j : ℕ) : ℝ) • (θ_hat m ω' - θ₀))
        atTop Y P P' ∧
      Tendsto
        (fun m ↦ (((∑ j : Fin J, N m j : ℕ) : ℝ)) •
          (∑ j : Fin J, (N m j : ℝ) • discreteFisherMatrix (quantizedPmf p (I j)) θ₀)⁻¹)
        atTop (𝓝 (weightedFisherMatrix ω
          (fun j ↦ discreteFisherMatrix (quantizedPmf p (I j)) θ₀))⁻¹) := by
  obtain ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist⟩ :=
    exists_asymptoticallyNormal_robustMLE hreg hS_pos hN_atTop hN_tot_atTop hN_prop
      U hU_meas hU_law hU_indep hY
  exact ⟨θ_hat, hθ_meas, hθ_mem, hcons, hcrit, hdist,
    tendsto_totalSample_mul_inv_fisher_eq hS_pos hN_tot_atTop hN_prop⟩

/-- **Lemma 1 (quantized-sensor formulation, Eq. (15), lines 562–607)**:
for a continuous sensor-network joint density `p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ`
and a single quantizer profile `I : QuantizerProfile L k`, if `quantizedPmf p I` satisfies
`CasellaBergerRegularity` on `Θ` (possibly unbounded) and nonsingularity of
`discreteFisherMatrix (quantizedPmf p I) θ₀`, then any approximate maximizer `θ_hat` on a compact
neighborhood `K ⊆ Θ` with `θ₀ ∈ interior K` is both weakly consistent (`θ_hat →_p θ₀`) and
asymptotically normal with covariance `(discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹`. -/
theorem singleQuantizerMLE_quantized_asymptoticNormality {d L : ℕ} {k : Fin L → ℕ}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : QuantizerProfile L k} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : CasellaBergerRegularity Θ (quantizedPmf p I) θ₀)
    (hI_pos : (discreteFisherMatrix (quantizedPmf p I) θ₀).PosDef)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ interior K)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → (Fin L → Fin 2))
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (quantizedPmf p I θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood (quantizedPmf p I) (U m ω') θ.1)
      ⟨θ₀, interior_subset hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior K → ∀ a : Fin d,
      partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood (quantizedPmf p I) (U m ω') θ)
        (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹) P') :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' :=
  ⟨fun _ hε ↦ singleQuantizerMLE_tendstoInProbability hreg hK_comp hK_sub (interior_subset hθ₀_K)
      hN_atTop U hU_meas hU_law hU_indep hθ_mem hθ_max hε,
    singleQuantizerMLE_asymptoticNormality hreg hI_pos hK_comp hK_sub hθ₀_K hN_atTop
      U hU_meas hU_law hU_indep hθ_meas hθ_mem hθ_max hθ_crit hY⟩

/-- **Lemma 1 (quantized-sensor existence formulation, Eq. (15),
lines 562–607)**: under `CasellaBergerRegularity` of `quantizedPmf p I` on an arbitrary (possibly
unbounded) parameter set `Θ`, there exists a measurable local MLE sequence `θ_hat` in `Θ` that is
weakly consistent, solves the score equation with probability tending to `1`, and is asymptotically
normal with covariance `(discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹`. -/
theorem exists_asymptoticallyNormal_quantized_singleQuantizerMLE {d L : ℕ} {k : Fin L → ℕ}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ}
    {I : QuantizerProfile L k} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hreg : CasellaBergerRegularity Θ (quantizedPmf p I) θ₀)
    (hI_pos : (discreteFisherMatrix (quantizedPmf p I) θ₀).PosDef)
    {N : ℕ → ℕ} (hN_atTop : Tendsto N atTop atTop)
    (U : ∀ m, Ω m → Fin (N m) → (Fin L → Fin 2))
    (hU_meas : ∀ m n u, MeasurableSet {ω' : Ω m | U m ω' n = u})
    (hU_law : ∀ m n u, (P m) {ω' : Ω m | U m ω' n = u} = ENNReal.ofReal (quantizedPmf p I θ₀ u))
    (hU_indep : ∀ m, iIndepFun (fun n (ω' : Ω m) ↦ U m ω' n) (P m))
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹) P') :
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d),
      (∀ m, Measurable (θ_hat m)) ∧
      (∀ m ω', θ_hat m ω' ∈ Θ) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ (P m).real {ω' : Ω m |
        ∃ a : Fin d, partialDeriv a
          (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood (quantizedPmf p I) (U m ω') θ)
          (θ_hat m ω') ≠ 0}) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
        atTop Y P P' :=
  exists_asymptoticallyNormal_singleQuantizerMLE hreg hI_pos hN_atTop U hU_meas hU_law hU_indep hY

end Papers.arxiv_1208_4161

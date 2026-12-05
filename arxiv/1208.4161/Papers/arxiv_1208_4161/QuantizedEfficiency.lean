module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v1), https://arxiv.org/abs/1208.4161v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1208_4161.AsymptoticNormality

/-!
# Single-Quantizer MLE Asymptotic Normality and Quantized-Sensor Specializations

This module formalizes Lemma 1 (`\label{lem_2,Eq3_14}`, lines 562–607) and the end-to-end
quantized-sensor `quantizedPmf` specializations of Lemma 1 and Theorem 1
(`\label{thm_2,Eq3_42,Eq3_43}`, lines 983–1196) of Shen, Varshney, and Zhu (`arXiv:1208.4161v1`).

## Main declarations

- `Papers.arxiv_1208_4161.singleQuantizerMLE_tendstoInProbability`: consistency of the
  single-quantizer MLE ($J = 1$).
- `Papers.arxiv_1208_4161.singleQuantizerMLE_asymptoticNormality`: asymptotic normality
  $\sqrt{N}(\hat{\theta} - \theta^*) \xrightarrow{d} \mathcal{N}(0, \mathcal{I}^{-1})$ for $J = 1$.
- `Papers.arxiv_1208_4161.robustMLE_quantized_asymptoticNormality`: end-to-end Theorem 1 on
  `quantizedPmf p (I j)`.
- `Papers.arxiv_1208_4161.singleQuantizerMLE_quantized_asymptoticNormality`: end-to-end Lemma 1
  on `quantizedPmf p I`.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{lem_2,Eq3_14}` (lines 562–607): `singleQuantizerMLE_tendstoInProbability`,
    `singleQuantizerMLE_asymptoticNormality`, `singleQuantizerMLE_quantized_asymptoticNormality`.
  - `\label{thm_2,Eq3_42,Eq3_43}` (lines 983–1196): `robustMLE_quantized_asymptoticNormality`.

## Formalization Notes

None.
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
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (hθ₀ : θ₀ ∈ Θ) {N : ℕ → ℕ} (U : ∀ m, Ω m → Fin (N m) → 𝒮)
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1)
      ⟨θ₀, hθ₀⟩ (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩)) :
    IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N m)
        (fun _ : Fin 1 ↦ U m ω') θ.1)
      ⟨θ₀, hθ₀⟩ (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩) := by
  have hfun : (fun m ω' (θ : Θ) ↦ avgMultiLogLikelihood (fun _ : Fin 1 ↦ f)
      (fun _ : Fin 1 ↦ N m) (fun _ : Fin 1 ↦ U m ω') θ.1) =
      fun m ω' (θ : Θ) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ.1 := by
    ext m ω' θ
    rw [avgMultiLogLikelihood_def, multiLogLikelihood_def]
    simp
  rwa [hfun]

/-- **Lemma 1 consistency part (`\label{lem_2,Eq3_14}`, lines 562–607)**: for a single quantizer
profile ($J = 1$) satisfying `CasellaBergerRegularity`, the single-quantizer MLE $\hat{\theta}$
converges in probability to $\theta^*$ as $N_m \to \infty$. -/
theorem singleQuantizerMLE_tendstoInProbability {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : CasellaBergerRegularity Θ f θ₀)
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
  robustMLE_tendstoInProbability hreg.toMultiQuantizerRegularity
    (fun _ ↦ hN_atTop) (oneGroup_prop_tendsto hN_atTop)
    (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u) (fun m _ n u ↦ hU_law m n u)
    (fun m _ ↦ hU_indep m) hθ_mem
    (oneGroup_isApproxMaximizer (interior_subset hreg.mem_interior) U hθ_mem hθ_max) hε

/-- **Lemma 1 asymptotic normality (`\label{lem_2,Eq3_14}`, lines 562–607)**: for a single
quantizer profile ($J = 1$) satisfying `CasellaBergerRegularity` and nonsingularity of the
single-sample Fisher information matrix $\mathcal{I}(\theta^*, I(y))$, the normalized
single-quantizer MLE converges in distribution:
$$\sqrt{N}(\hat{\theta} - \theta^*) \xrightarrow{d} \mathcal{N}\!\left(0,
\mathcal{I}^{-1}(\theta^*, I(y))\right)$$
(paired with `singleQuantizerMLE_tendstoInProbability` for consistency and
`discreteCramerRao_single_le` for the single-sample Cramér–Rao lower bound). -/
theorem singleQuantizerMLE_asymptoticNormality {d : ℕ} {𝒮 : Type*} [Fintype 𝒮]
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
      atTop Y P P' := by
  have hS1 : weightedFisherMatrix (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ discreteFisherMatrix f θ₀) = discreteFisherMatrix f θ₀ := by
    rw [weightedFisherMatrix_def]; simp
  have hU1_indep : ∀ m, iIndepFun
      (fun (p : Σ _ : Fin 1, Fin (N m)) (ω' : Ω m) ↦ (fun _ : Fin 1 ↦ U m) p.1 ω' p.2) (P m) :=
    fun m ↦ iIndepFun.precomp (g := fun p : Σ _ : Fin 1, Fin (N m) ↦ p.2)
      (fun p₁ p₂ h ↦ Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h)) (hU_indep m)
  have hθ_crit1 : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior Θ → ∀ a : Fin d,
      partialDeriv a (avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N m)
        (fun _ : Fin 1 ↦ U m ω')) (θ_hat m ω') = 0 := by
    intro m ω' hmem a
    have hfun : avgMultiLogLikelihood (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ N m)
        (fun _ : Fin 1 ↦ U m ω') =
        fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood f (U m ω') θ := by
      ext θ; rw [avgMultiLogLikelihood_def, multiLogLikelihood_def]; simp
    rw [hfun]; exact hθ_crit m ω' hmem a
  have hthm := robustMLE_asymptoticNormality hreg.toMultiQuantizerRegularity
    (hS1.symm ▸ hI_pos) (fun _ ↦ hN_atTop) (by simpa using hN_atTop)
    (oneGroup_prop_tendsto hN_atTop) (fun m _ ↦ U m) (fun m _ n u ↦ hU_meas m n u)
    (fun m _ n u ↦ hU_law m n u) hU1_indep hθ_meas hθ_mem
    (oneGroup_isApproxMaximizer (interior_subset hreg.mem_interior) U hθ_mem hθ_max)
    hθ_crit1 (hS1.symm ▸ hY)
  simpa using hthm

/-! ### 2. End-to-End Quantized-Sensor Specialization (Theorem 1 and Lemma 1 on `quantizedPmf`) -/

/-- **Theorem 1 (quantized-sensor formulation, lines 983–1196)**:
for a continuous sensor-network joint density `p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ`
and `J` quantizer profiles `I : Fin J → QuantizerProfile L k`, if the induced categorical PMFs
`quantizedPmf p (I j)` satisfy `MultiQuantizerRegularity` and nonsingularity of
`S_ω = ∑ j, ω j • discreteFisherMatrix (quantizedPmf p (I j)) θ₀`, then the robust multi-quantizer
MLE `θ_hat` is weakly consistent (`θ_hat →_p θ₀`), asymptotically normal with covariance `S_ω⁻¹`,
and achieves the asymptotic Cramér–Rao normalization limit. -/
theorem robustMLE_quantized_asymptoticNormality {d J L : ℕ} {k : Fin L → ℕ}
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
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦
        avgMultiLogLikelihood (fun j ↦ quantizedPmf p (I j)) (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior Θ → ∀ a : Fin d,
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
  exact ⟨fun ε hε ↦ robustMLE_tendstoInProbability hreg hN_atTop hN_prop U hU_meas hU_law hU_grp
      hθ_mem hθ_max hε,
    robustMLE_asymptoticNormality hreg hS_pos hN_atTop hN_tot_atTop hN_prop U hU_meas hU_law
      hU_indep hθ_meas hθ_mem hθ_max hθ_crit hY,
    tendsto_totalSample_mul_inv_fisher_eq hS_pos hN_tot_atTop hN_prop⟩

/-- **Lemma 1 (quantized-sensor formulation, lines 562–607)**:
for a continuous sensor-network joint density `p : EuclideanSpace ℝ (Fin d) → SensorSpace L k → ℝ`
and a single quantizer profile `I : QuantizerProfile L k`, if `quantizedPmf p I` satisfies
`CasellaBergerRegularity` and nonsingularity of `discreteFisherMatrix (quantizedPmf p I) θ₀`, then
the single-quantizer MLE `θ_hat` is both weakly consistent (`θ_hat →_p θ₀`) and asymptotically
normal with covariance `(discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹`. -/
theorem singleQuantizerMLE_quantized_asymptoticNormality {d L : ℕ} {k : Fin L → ℕ}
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
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_meas : ∀ m, AEMeasurable (θ_hat m) (P m))
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood (quantizedPmf p I) (U m ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    (hθ_crit : ∀ m (ω' : Ω m), θ_hat m ω' ∈ interior Θ → ∀ a : Fin d,
      partialDeriv a (fun θ ↦ ((N m : ℝ))⁻¹ * singleLogLikelihood (quantizedPmf p I) (U m ω') θ)
        (θ_hat m ω') = 0)
    {Y : Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : HasLaw Y (multivariateGaussian 0 (discreteFisherMatrix (quantizedPmf p I) θ₀)⁻¹) P') :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
    TendstoInDistribution
      (fun m (ω' : Ω m) ↦ Real.sqrt (N m : ℝ) • (θ_hat m ω' - θ₀))
      atTop Y P P' :=
  ⟨fun _ hε ↦ singleQuantizerMLE_tendstoInProbability hreg hN_atTop U hU_meas hU_law hU_indep
      hθ_mem hθ_max hε,
    singleQuantizerMLE_asymptoticNormality hreg hI_pos hN_atTop U hU_meas hU_law hU_indep
      hθ_meas hθ_mem hθ_max hθ_crit hY⟩

end Papers.arxiv_1208_4161

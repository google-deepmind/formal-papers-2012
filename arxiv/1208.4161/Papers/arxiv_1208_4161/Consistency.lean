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

public import Papers.arxiv_1208_4161.Regularity
public import PaperLib.Statistics.Asymptotic.UniformSLLN

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp

/-!
# Kullback–Leibler Identifiability and Multi-Quantizer MLE Weak Consistency

This module formalizes the Kullback–Leibler strict identifiability of the limiting multi-quantizer
expected log-likelihood, uniform convergence in probability of the normalized sample log-likelihood
on compact neighborhoods $K \subseteq \Theta$, weak consistency in probability
($\hat{\theta}_R \to_p \theta^*$), and existence of a measurable consistent local MLE sequence on
arbitrary (possibly unbounded) parameter sets $\Theta$ with $\theta^* \in \mathrm{int}\,\Theta$.

## Main declarations

- `Papers.arxiv_1208_4161.avgMultiLogLikelihood`,
  `Papers.arxiv_1208_4161.expectedLogLikelihood`: normalized sample-average multi-quantizer
  log-likelihood and its limiting population expectation $Q(\theta)$.
- `Papers.arxiv_1208_4161.group_klGap_lt_of_ne`,
  `Papers.arxiv_1208_4161.isKLIdentifiableOn_expectedLogLikelihood`: strict Kullback–Leibler
  identifiability of $Q(\theta)$ at $\theta^*$ under `MultiQuantizerRegularity`.
- `Papers.arxiv_1208_4161.robustMLE_tendstoInProbability`,
  `Papers.arxiv_1208_4161.robustMLE_tendstoInProbability_of_isCompact`: weak consistency
  $\hat{\theta}_R \to_p \theta^*$ of approximate maximizers on compact neighborhoods
  $K \subseteq \Theta$ (and globally when $\Theta$ is compact).
- `Papers.arxiv_1208_4161.exists_consistent_localRobustMLE`: existence of a measurable consistent
  local maximizer $\hat{\theta}_R \in \Theta$ solving the score equation with probability
  tending to $1$, without assuming compactness of $\Theta$.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v3`):
  - Lemma 1 (Eq. (15), lines 562–607):
    `robustMLE_tendstoInProbability` (for $J = 1$), `exists_consistent_localRobustMLE`.
  - Theorem 1 (Eqs. (19)–(20), lines 983–1030):
    `avgMultiLogLikelihood`, `expectedLogLikelihood`, `isKLIdentifiableOn_expectedLogLikelihood`,
    `robustMLE_tendstoInProbability`, `exists_consistent_localRobustMLE`.

## Formalization Notes

- `MultiQuantizerRegularity` does not assume `IsCompact Θ`. Consistency is proved for any
  approximate maximizer on a compact neighborhood $K \subseteq \Theta$ containing $\theta^*$
  (`robustMLE_tendstoInProbability`), and existence of a measurable consistent local maximizer in
  $\Theta$ is proved unconditionally in `exists_consistent_localRobustMLE`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_1208_4161

/-! ### 1. Normalized Sample Log-Likelihood and Expected Log-Likelihood -/

/-- Normalized sample-average multi-quantizer log-likelihood criterion
$\bar{l}_m(\theta) = \frac{1}{N_m} l(\theta \mid \vec{U}^{(1)}, \dots, \vec{U}^{(J)})$
written in terms of group sample sizes `N j`, total sample size `∑ j, N j`, and
`multiLogLikelihood`. -/
noncomputable def avgMultiLogLikelihood {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (N : Fin J → ℕ) (U : ∀ j : Fin J, Fin (N j) → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((∑ j : Fin J, N j : ℕ) : ℝ)⁻¹ * multiLogLikelihood f N U θ

/-- Definitional unfolding of `avgMultiLogLikelihood`. -/
theorem avgMultiLogLikelihood_def {d J : ℕ} {𝒮 : Type*}
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (N : Fin J → ℕ) (U : ∀ j : Fin J, Fin (N j) → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) :
    avgMultiLogLikelihood f N U θ =
      ((∑ j : Fin J, N j : ℕ) : ℝ)⁻¹ * multiLogLikelihood f N U θ := by
  unfold avgMultiLogLikelihood; rfl

/-- Cell-count average representation of `avgMultiLogLikelihood`:
$\bar{l}_m(\theta) = \sum_{j=1}^J \sum_{u \in \mathcal{S}} \frac{n_{j, u}}{N}
\log f_j(\theta, u)$. -/
theorem avgMultiLogLikelihood_eq_sum_cellCount {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮] [DecidableEq 𝒮]
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (N : Fin J → ℕ) (U : ∀ j : Fin J, Fin (N j) → 𝒮)
    (θ : EuclideanSpace ℝ (Fin d)) :
    avgMultiLogLikelihood f N U θ =
      ((∑ j : Fin J, N j : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin J, ∑ u : 𝒮, (cellCount (U j) u : ℝ) * Real.log (f j θ u) := by
  rw [avgMultiLogLikelihood_def, multiLogLikelihood_eq_sum_cellCount]

/-- Limiting population expected log-likelihood
$Q(\theta) = \sum_{j=1}^J \omega_j \sum_{u \in \mathcal{S}} f_j(\theta^*, u)
\log f_j(\theta, u)$. -/
noncomputable def expectedLogLikelihood {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (ω : Fin J → ℝ) (θ₀ θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u)

/-- Definitional unfolding of `expectedLogLikelihood`. -/
theorem expectedLogLikelihood_def {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    (f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ)
    (ω : Fin J → ℝ) (θ₀ θ : EuclideanSpace ℝ (Fin d)) :
    expectedLogLikelihood f ω θ₀ θ =
      ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u) := by
  unfold expectedLogLikelihood; rfl

/-! ### 2. Kullback–Leibler Strict Identifiability Gap -/

/-- Kullback–Leibler nonpositivity per categorical group: for strictly positive PMFs summing to
`1`, $\sum_u f(\theta^*, u) \log f(\theta, u) \le \sum_u f(\theta^*, u) \log f(\theta^*, u)$, with
strict inequality whenever $f(\theta, u) \ne f(\theta^*, u)$ for some $u$. -/
theorem group_klGap_lt_of_ne {𝒮 : Type*} [Fintype 𝒮] {p q : 𝒮 → ℝ}
    (hp_pos : ∀ u, 0 < p u) (hq_pos : ∀ u, 0 < q u)
    (hp_sum : ∑ u, p u = 1) (hq_sum : ∑ u, q u = 1)
    {u₀ : 𝒮} (hne : p u₀ ≠ q u₀) :
    ∑ u, p u * Real.log (q u) < ∑ u, p u * Real.log (p u) := by
  have hle : ∀ u : 𝒮, p u * Real.log (q u) - q u ≤ p u * Real.log (p u) - p u := fun u ↦ by
    have hkl := Real.log_sub_div_le_log_sub_one (hp_pos u) (hq_pos u)
    have hmul := mul_le_mul_of_nonneg_left hkl (hp_pos u).le
    have h1 : p u * (Real.log (q u) - q u / p u) = p u * Real.log (q u) - q u := by
      field_simp [(hp_pos u).ne']
    have h2 : p u * (Real.log (p u) - 1) = p u * Real.log (p u) - p u := by ring
    linarith
  have hlt : p u₀ * Real.log (q u₀) - q u₀ < p u₀ * Real.log (p u₀) - p u₀ := by
    have hkl := Real.log_sub_div_lt_log_sub_one (hp_pos u₀) (hq_pos u₀) hne
    have hmul := mul_lt_mul_of_pos_left hkl (hp_pos u₀)
    have h1 : p u₀ * (Real.log (q u₀) - q u₀ / p u₀) = p u₀ * Real.log (q u₀) - q u₀ := by
      field_simp [(hp_pos u₀).ne']
    have h2 : p u₀ * (Real.log (p u₀) - 1) = p u₀ * Real.log (p u₀) - p u₀ := by ring
    linarith
  have hsum_lt := Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₀, Finset.mem_univ u₀, hlt⟩
  simp only [Finset.sum_sub_distrib, hq_sum, hp_sum] at hsum_lt
  linarith

/-- Under `MultiQuantizerRegularity`, the limiting expected log-likelihood `expectedLogLikelihood`
is continuous on `Θ` and strictly identifiable at `θ₀` (`IsKLIdentifiableOn Θ ... θ₀`). -/
theorem isKLIdentifiableOn_expectedLogLikelihood {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀) :
    ContinuousOn (expectedLogLikelihood f ω θ₀) Θ ∧
      IsKLIdentifiableOn Θ (expectedLogLikelihood f ω θ₀) θ₀ := by
  classical
  have hcont : ContinuousOn (expectedLogLikelihood f ω θ₀) Θ := by
    obtain ⟨U, hU_open, hU_sub, hU_cd⟩ := hreg.contDiff
    have hterm : ∀ j : Fin J, ∀ u : 𝒮,
        ContinuousOn (fun θ ↦ f j θ₀ u * Real.log (f j θ u)) Θ := fun j u ↦
      continuousOn_const.mul (ContinuousOn.log ((hU_cd j u).continuousOn.mono hU_sub)
        fun θ hθ ↦ (hreg.pos j θ hθ u).ne')
    have hinner : ∀ j : Fin J, ∀ s : Finset 𝒮,
        ContinuousOn (fun θ ↦ ∑ u ∈ s, f j θ₀ u * Real.log (f j θ u)) Θ := by
      intro j s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | @insert a s ha ih =>
        have heq : (fun θ ↦ ∑ u ∈ insert a s, f j θ₀ u * Real.log (f j θ u)) =
            fun θ ↦ f j θ₀ a * Real.log (f j θ a) + ∑ u ∈ s, f j θ₀ u * Real.log (f j θ u) := by
          ext θ; exact Finset.sum_insert ha
        rw [heq]
        exact (hterm j a).add ih
    have houter : ∀ s : Finset (Fin J),
        ContinuousOn (fun θ ↦ ∑ j ∈ s, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u)) Θ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousOn_const
      | @insert a s ha ih =>
        have heq :
            (fun θ ↦ ∑ j ∈ insert a s, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u)) =
            fun θ ↦ ω a * ∑ u : 𝒮, f a θ₀ u * Real.log (f a θ u) +
              ∑ j ∈ s, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u) := by
          ext θ; exact Finset.sum_insert ha
        rw [heq]
        exact (continuousOn_const.mul (hinner a Finset.univ)).add ih
    rw [show expectedLogLikelihood f ω θ₀ =
        fun θ ↦ ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u) from by
      ext θ; exact expectedLogLikelihood_def f ω θ₀ θ]
    exact houter Finset.univ
  refine ⟨hcont, ?_⟩
  rw [isKLIdentifiableOn_iff]
  refine ⟨interior_subset hreg.mem_interior, fun θ hθ hne ↦ ?_⟩
  obtain ⟨j₀, hj₀_pos, u₀, hu₀⟩ := hreg.identifiable θ hθ θ₀ (interior_subset hreg.mem_interior) hne
  have hle : ∀ j : Fin J,
      ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ u) ≤
        ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ₀ u) := fun j ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hreg.ω_nonneg j)
    by_cases hsame : ∃ u, f j θ₀ u ≠ f j θ u
    · obtain ⟨u₁, hu₁⟩ := hsame
      exact (group_klGap_lt_of_ne (hreg.pos j θ₀ (interior_subset hreg.mem_interior))
        (hreg.pos j θ hθ) (hreg.sum_eq_one j θ₀ (interior_subset hreg.mem_interior))
        (hreg.sum_eq_one j θ hθ) hu₁).le
    · push Not at hsame
      exact le_of_eq (Finset.sum_congr rfl fun u _ ↦ by rw [hsame u])
  have hlt : ω j₀ * ∑ u : 𝒮, f j₀ θ₀ u * Real.log (f j₀ θ u) <
      ω j₀ * ∑ u : 𝒮, f j₀ θ₀ u * Real.log (f j₀ θ₀ u) := by
    refine mul_lt_mul_of_pos_left ?_ hj₀_pos
    exact group_klGap_lt_of_ne (hreg.pos j₀ θ₀ (interior_subset hreg.mem_interior))
      (hreg.pos j₀ θ hθ) (hreg.sum_eq_one j₀ θ₀ (interior_subset hreg.mem_interior))
      (hreg.sum_eq_one j₀ θ hθ) hu₀.symm
  simp_rw [expectedLogLikelihood_def]
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt⟩

/-! ### 3. Empirical Cell Frequency WLLN and Weak Consistency $\hat{\theta}_R \to_p \theta^*$ -/

/-- Chebyshev WLLN for empirical cell frequencies: for any group `j` of independent quantized
samples with law `f j θ₀`, the deviation probability
`P_m {ω | δ ≤ |(cellCount (U_m ω j) u : ℝ) / (N_m j : ℝ) - f j θ₀ u|}` vanishes as
`N_m j → ∞`. -/
theorem tendsto_cellFreq_sub_pmf {d J : ℕ} {𝒮 : Type*} [DecidableEq 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {N : ℕ → Fin J → ℕ}
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω : Ω m | U m j ω n = u})
    (hU_law : ∀ m j n u, (P m) {ω : Ω m | U m j ω n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω : Ω m) ↦ U m j ω n) (P m))
    (hpos : ∀ j u, 0 < f j θ₀ u)
    {j : Fin J} (hNj : Tendsto (fun m ↦ N m j) atTop atTop) (u : 𝒮)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m ↦ (P m).real
      {ω : Ω m | δ ≤ |(cellCount (U m j ω) u : ℝ) / (N m j : ℝ) - f j θ₀ u|}) atTop (𝓝 0) := by
  let I : ∀ m, Fin (N m j) → Ω m → ℝ := fun m n ω ↦ if U m j ω n = u then 1 else 0
  have hI_meas : ∀ m n, Measurable (I m n) := fun m n ↦
    measurable_const.ite (hU_meas m j n u) measurable_const
  have hI_memLp : ∀ m n, MemLp (I m n) 2 (P m) := fun m n ↦
    memLp_of_bounded (ae_of_all _ fun ω ↦ show I m n ω ∈ Set.Icc (0 : ℝ) 1 by
      dsimp [I]; split_ifs <;> simp)
      (hI_meas m n).aestronglyMeasurable 2
  have hI_mean : ∀ m n, (P m)[I m n] = f j θ₀ u := fun m n ↦ by
    have hind_eq : I m n = {ω : Ω m | U m j ω n = u}.indicator 1 := by
      ext ω; simp [I, Set.indicator]
    rw [hind_eq, integral_indicator_one (hU_meas m j n u)]
    simp only [Measure.real, hU_law m j n u]
    exact ENNReal.toReal_ofReal (hpos j u).le
  have hI_var_le : ∀ m n, Var[I m n; P m] ≤ 1 := fun m n ↦ by
    refine (variance_le_sq_of_bounded (a := 0) (b := 1) (ae_of_all _ fun ω ↦ by
      dsimp [I]; split_ifs <;> simp [Set.mem_Icc])
      (hI_meas m n).aemeasurable).trans ?_
    norm_num
  have hI_indep : ∀ m, Set.Pairwise (Set.univ : Set (Fin (N m j)))
      fun n₁ n₂ ↦ (I m n₁) ⟂ᵢ[P m] (I m n₂) := fun m n₁ _ n₂ _ hne ↦ by
    have hu : (fun ω ↦ U m j ω n₁) ⟂ᵢ[P m] (fun ω ↦ U m j ω n₂) := (hU_indep m j).indepFun hne
    have hmeas_ind : Measurable (fun v : 𝒮 ↦ if v = u then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_singleton u) measurable_const
    exact hu.comp hmeas_ind hmeas_ind
  have hcheb : ∀ᶠ m in atTop,
      (P m).real {ω : Ω m | δ ≤ |(cellCount (U m j ω) u : ℝ) / (N m j : ℝ) - f j θ₀ u|} ≤
        (N m j : ℝ)⁻¹ * (δ ^ 2)⁻¹ := by
    filter_upwards [hNj.eventually (Filter.eventually_ge_atTop 1)] with m hm
    have hm_pos : (0 : ℝ) < (N m j : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
    let avg : Ω m → ℝ := fun ω ↦ (N m j : ℝ)⁻¹ * ∑ n : Fin (N m j), I m n ω
    have havg_eq : ∀ ω, avg ω = (cellCount (U m j ω) u : ℝ) / (N m j : ℝ) := fun ω ↦ by
      dsimp [avg, I]
      rw [cellCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    have havg_mem : MemLp avg 2 (P m) :=
      (memLp_finsetSum Finset.univ fun n _ ↦ hI_memLp m n).const_mul _
    have havg_mean : (P m)[avg] = f j θ₀ u := by
      dsimp [avg]
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun n _ ↦ (hI_memLp m n).integrable one_le_two]
      simp_rw [hI_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have havg_var : Var[avg; P m] ≤ (N m j : ℝ)⁻¹ := by
      dsimp [avg]
      have hsum_fn : (fun ω ↦ ∑ n : Fin (N m j), I m n ω) = ∑ n : Fin (N m j), I m n := by
        ext ω; simp
      rw [variance_const_mul, hsum_fn, IndepFun.variance_sum (s := Finset.univ)
        (fun n _ ↦ hI_memLp m n) (by simpa only [Finset.coe_univ] using hI_indep m)]
      have hsum_le : ∑ n : Fin (N m j), Var[I m n; P m] ≤ (N m j : ℝ) := by
        calc ∑ n : Fin (N m j), Var[I m n; P m]
            ≤ ∑ _ : Fin (N m j), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hI_var_le m n
          _ = (N m j : ℝ) := by simp
      calc ((N m j : ℝ)⁻¹) ^ 2 * ∑ n : Fin (N m j), Var[I m n; P m]
          ≤ ((N m j : ℝ)⁻¹) ^ 2 * (N m j : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = (N m j : ℝ)⁻¹ := by field_simp [hm_pos.ne']
    have h_meas := meas_ge_le_variance_div_sq havg_mem hδ
    rw [havg_mean] at h_meas
    have hset : {ω : Ω m | δ ≤ |(cellCount (U m j ω) u : ℝ) / (N m j : ℝ) - f j θ₀ u|} =
        {ω : Ω m | δ ≤ |avg ω - f j θ₀ u|} := by
      ext ω; simp only [Set.mem_ofPred_eq, havg_eq ω]
    rw [hset, Measure.real]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hreal
    refine hreal.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right havg_var (inv_nonneg.mpr (sq_nonneg _))
  have h_inv_lim : Tendsto (fun m ↦ (N m j : ℝ)⁻¹ * (δ ^ 2)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun m ↦ (N m j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hNj)
    simpa only [zero_mul] using ht.mul_const (δ ^ 2)⁻¹
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hcheb h_inv_lim

/-- **Uniform convergence in probability and weak consistency $\hat{\theta}_R \to_p \theta^*$**
(Theorem 1 consistency step, lines 1021–1030): under `MultiQuantizerRegularity` on an arbitrary
(possibly unbounded) parameter set `Θ`, if `K ⊆ Θ` is any compact subset containing `θ₀`,
`N m j → ∞`, `N m j / N_tot m → ω j`, and `θ_hat m` is an approximate maximizer of
`avgMultiLogLikelihood f (N m) (U m · ω)` on `K`, then for every `ε > 0`,
`P_m {ω | ε ≤ dist (θ_hat m ω) θ₀} → 0` as `m → ∞`. -/
theorem robustMLE_tendstoInProbability {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Θ) (hθ₀_K : θ₀ ∈ K)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ K)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  obtain ⟨hQ_cont, hQ_ident⟩ := isKLIdentifiableOn_expectedLogLikelihood hreg
  have hQ_cont_K : ContinuousOn (expectedLogLikelihood f ω θ₀) K := hQ_cont.mono hK_sub
  have hQ_ident_K : IsKLIdentifiableOn K (expectedLogLikelihood f ω θ₀) θ₀ :=
    (isKLIdentifiableOn_iff).mpr ⟨hθ₀_K, fun θ hθ hne ↦ hQ_ident.2 θ (hK_sub hθ) hne⟩
  have hsep : IsWellSeparatedMaximizer (fun θ : K ↦ expectedLogLikelihood f ω θ₀ θ.1)
      ⟨θ₀, hθ₀_K⟩ :=
    isWellSeparatedMaximizer_subtype_of_isKLIdentifiableOn hK_comp hQ_cont_K hQ_ident_K
  have h_log_bdd : ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ K, ∀ j : Fin J, ∀ u : 𝒮, |Real.log (f j θ u)| ≤ C := by
    obtain ⟨U_open, _, hU_sub, hU_cd⟩ := hreg.contDiff
    have hf_cont : ∀ j : Fin J, ∀ u : 𝒮, ContinuousOn (fun θ ↦ |Real.log (f j θ u)|) K :=
      fun j u ↦ ((ContinuousOn.log ((hU_cd j u).continuousOn.mono (hK_sub.trans hU_sub))
        (fun θ hθ ↦ (hreg.pos j θ (hK_sub hθ) u).ne'))).abs
    by_cases hJ : J = 0
    · subst hJ
      refine ⟨1, zero_lt_one, fun _ _ j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hJ)
      by_cases hS : IsEmpty 𝒮
      · refine ⟨1, zero_lt_one, fun _ _ _ u ↦ hS.elim u⟩
      · have : Nonempty 𝒮 := not_isEmpty_iff.mp hS
        have hK_ne : K.Nonempty := ⟨θ₀, hθ₀_K⟩
        have h_each : ∀ j u, ∃ Cju : ℝ, ∀ θ ∈ K, |Real.log (f j θ u)| ≤ Cju := by
          intro j u
          obtain ⟨θ_max, _, h_max⟩ := hK_comp.exists_isMaxOn hK_ne (hf_cont j u)
          exact ⟨|Real.log (f j θ_max u)|, fun θ hθ ↦ isMaxOn_iff.mp h_max θ hθ⟩
        choose C_mat hC_mat using h_each
        let C : ℝ := 1 + ∑ j : Fin J, ∑ u : 𝒮, max (C_mat j u) 0
        refine ⟨C, by positivity, fun θ hθ j u ↦ ?_⟩
        calc |Real.log (f j θ u)| ≤ max (C_mat j u) 0 := (hC_mat j u θ hθ).trans (le_max_left _ _)
          _ ≤ ∑ u' : 𝒮, max (C_mat j u') 0 :=
              Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ u)
          _ ≤ ∑ j' : Fin J, ∑ u' : 𝒮, max (C_mat j' u') 0 :=
              Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
                (Finset.mem_univ j)
          _ ≤ C := by dsimp [C]; linarith
  obtain ⟨C, hC_pos, hC_bdd⟩ := h_log_bdd
  let w_emp : ∀ m, Fin J → ℝ := fun m j ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)
  let p_emp : ∀ m, Ω m → Fin J → 𝒮 → ℝ := fun m ω' j u ↦
    (cellCount (U m j ω') u : ℝ) / (N m j : ℝ)
  let U_env : ∀ m, Ω m → ℝ := fun m ω' ↦
    C * ∑ j : Fin J, (|w_emp m j - ω j| + ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u|)
  have hU_meas_env : ∀ m, Measurable (U_env m) := by
    intro m
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.add measurable_const (Finset.measurable_sum Finset.univ fun u _ ↦ ?_))
    have hcell : Measurable (fun ω' : Ω m ↦ (cellCount (U m j ω') u : ℝ)) := by
      have hcard : (fun ω' : Ω m ↦ (cellCount (U m j ω') u : ℝ)) =
          fun ω' ↦ ∑ n : Fin (N m j), if U m j ω' n = u then (1 : ℝ) else 0 := by
        ext ω'
        rw [cellCount_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> simp
      rw [hcard]
      exact Finset.measurable_sum Finset.univ fun n _ ↦
        measurable_const.ite (hU_meas m j n u) measurable_const
    simpa only [Real.norm_eq_abs] using ((hcell.div_const _).sub_const _).norm
  have hU_bound : ∀ m ω' (θ : K),
      |avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1 -
        expectedLogLikelihood f ω θ₀ θ.1| ≤ U_env m ω' := by
    intro m ω' θ
    by_cases hJ : J = 0
    · subst hJ
      simp [avgMultiLogLikelihood_def, multiLogLikelihood_def, expectedLogLikelihood_def, U_env]
    · by_cases hS : IsEmpty 𝒮
      · have h_avg0 : avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1 = 0 := by
          rw [avgMultiLogLikelihood_eq_sum_cellCount]
          simp
        have h_exp0 : expectedLogLikelihood f ω θ₀ θ.1 = 0 := by
          rw [expectedLogLikelihood_def]
          simp
        rw [h_avg0, h_exp0, sub_zero, abs_zero]
        dsimp [U_env]
        exact mul_nonneg hC_pos.le (Finset.sum_nonneg fun j _ ↦
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun u _ ↦ abs_nonneg _))
      · have hN_zero_or_pos : ∀ j : Fin J, N m j = 0 →
            ∑ u : 𝒮, (cellCount (U m j ω') u : ℝ) * Real.log (f j θ.1 u) = 0 := fun j hj0 ↦ by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hc0 : cellCount (U m j ω') u = 0 := by
            rw [cellCount_def]
            have : (Finset.univ : Finset (Fin (N m j))) = ∅ := by
              ext n; exact absurd n.isLt (by omega)
            simp [this]
          simp [hc0]
        rw [avgMultiLogLikelihood_eq_sum_cellCount, expectedLogLikelihood_def]
        have hsum_decomp :
            ((∑ j', N m j' : ℕ) : ℝ)⁻¹ *
                ∑ j : Fin J, ∑ u : 𝒮, (cellCount (U m j ω') u : ℝ) * Real.log (f j θ.1 u) -
              ∑ j : Fin J, ω j * ∑ u : 𝒮, f j θ₀ u * Real.log (f j θ.1 u) =
            ∑ j : Fin J,
              ((w_emp m j - ω j) * (∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)) +
                ω j * ∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hNj0 : N m j = 0
          · have hw0 : w_emp m j = 0 := by dsimp [w_emp]; rw [hNj0]; simp
            have hp0 : ∀ u, p_emp m ω' j u = 0 := fun u ↦ by
              dsimp [p_emp]
              rw [show (N m j : ℝ) = 0 from Nat.cast_eq_zero.mpr hNj0, div_zero]
            rw [hN_zero_or_pos j hNj0, mul_zero, zero_sub, hw0, zero_sub,
              Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
            simp only [hp0, zero_mul, Finset.sum_const_zero, mul_zero, zero_add]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          · have hNj_pos : (0 : ℝ) < (N m j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj0)
            have hNtot_pos : (0 : ℝ) < ((∑ j', N m j' : ℕ) : ℝ) := by
              have hle : N m j ≤ ∑ j', N m j' :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              exact Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hNj0) hle)
            have hleft : ((∑ j', N m j' : ℕ) : ℝ)⁻¹ *
                  ∑ u : 𝒮, (cellCount (U m j ω') u : ℝ) * Real.log (f j θ.1 u) =
                w_emp m j * ∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u) := by
              dsimp [w_emp, p_emp]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              field_simp [hNj_pos.ne', hNtot_pos.ne']
            rw [hleft, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hsum_decomp]
        have htri :
            |∑ j : Fin J, ((w_emp m j - ω j) * (∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)) +
              ω j * ∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u))| ≤
            ∑ j : Fin J, (|w_emp m j - ω j| * |∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)| +
              |ω j| * |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
        refine htri.trans ?_
        dsimp [U_env]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsum_p_le1 : ∑ u : 𝒮, |p_emp m ω' j u| ≤ 1 := by
          by_cases hNj0 : N m j = 0
          · have hp0 : ∀ u, p_emp m ω' j u = 0 := fun u ↦ by
              dsimp [p_emp]
              rw [show (N m j : ℝ) = 0 from Nat.cast_eq_zero.mpr hNj0, div_zero]
            simp only [hp0, abs_zero, Finset.sum_const_zero, zero_le_one]
          · have hNj_pos : (0 : ℝ) < (N m j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj0)
            have hnn : ∀ u, 0 ≤ p_emp m ω' j u := fun u ↦
              div_nonneg (Nat.cast_nonneg _) hNj_pos.le
            simp_rw [abs_of_nonneg (hnn _), p_emp, ← Finset.sum_div]
            have hcard : (∑ u : 𝒮, (cellCount (U m j ω') u : ℝ)) = (N m j : ℝ) := by
              exact_mod_cast sum_cellCount_eq (U m j ω')
            rw [hcard, div_self hNj_pos.ne']
        have hterm1 : |∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)| ≤ C := by
          calc |∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)|
              ≤ ∑ u : 𝒮, |p_emp m ω' j u * Real.log (f j θ.1 u)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u : 𝒮, |p_emp m ω' j u| * C := Finset.sum_le_sum fun u _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hC_bdd θ.1 θ.2 j u) (abs_nonneg _)
            _ = C * ∑ u : 𝒮, |p_emp m ω' j u| := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsum_p_le1 hC_pos.le
            _ = C := mul_one C
        have hω_le1 : |ω j| ≤ 1 := by
          rw [abs_of_nonneg (hreg.ω_nonneg j)]
          calc ω j ≤ ∑ j' : Fin J, ω j' :=
                Finset.single_le_sum (fun j' _ ↦ hreg.ω_nonneg j') (Finset.mem_univ j)
            _ = 1 := hreg.ω_sum
        have hterm2 : |ω j| * |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)| ≤
            C * ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u| := by
          have hsub : |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)| ≤
              C * ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u| := by
            calc |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)|
                ≤ ∑ u : 𝒮, |(p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u| * C := Finset.sum_le_sum fun u _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (hC_bdd θ.1 θ.2 j u) (abs_nonneg _)
              _ = C * ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u| := by rw [← Finset.sum_mul, mul_comm]
          calc |ω j| * |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)|
              ≤ 1 * |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)| :=
                mul_le_mul_of_nonneg_right hω_le1 (abs_nonneg _)
            _ = |∑ u : 𝒮, (p_emp m ω' j u - f j θ₀ u) * Real.log (f j θ.1 u)| := one_mul _
            _ ≤ C * ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u| := hsub
        rw [mul_add]
        have h1' : |w_emp m j - ω j| * |∑ u : 𝒮, p_emp m ω' j u * Real.log (f j θ.1 u)| ≤
            C * |w_emp m j - ω j| := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left hterm1 (abs_nonneg _)
        exact add_le_add h1' hterm2
  have hU_tend :
      ∀ c : ℝ, 0 < c → Tendsto (fun m ↦ (P m).real {ω' | c ≤ U_env m ω'}) atTop (𝓝 0) := by
    intro c hc
    by_cases hJ : J = 0
    · subst hJ
      have hemp : ∀ m, {ω' : Ω m | c ≤ U_env m ω'} = ∅ := fun m ↦
        Set.eq_empty_of_forall_notMem fun ω' hω' ↦ by
          simp only [Set.mem_ofPred_eq, U_env, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
            at hω'
          linarith
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds
    · by_cases hS : IsEmpty 𝒮
      · have h_lim_w : ∀ j : Fin J, Tendsto (fun m ↦ |w_emp m j - ω j|) atTop (𝓝 0) := fun j ↦ by
          simpa only [sub_self, abs_zero] using ((hN_prop j).sub_const (ω j)).abs
        have h_sum_lim : Tendsto (fun m ↦ C * ∑ j : Fin J, |w_emp m j - ω j|) atTop (𝓝 0) := by
          have hs : Tendsto (fun m ↦ ∑ j : Fin J, |w_emp m j - ω j|) atTop (𝓝 0) := by
            simpa only [Finset.sum_const, nsmul_zero] using
              tendsto_finsetSum Finset.univ fun j _ ↦ h_lim_w j
          simpa only [mul_zero] using hs.const_mul C
        have hev : ∀ᶠ m in atTop, C * ∑ j : Fin J, |w_emp m j - ω j| < c :=
          h_sum_lim.eventually (gt_mem_nhds hc)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
          (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        filter_upwards [hev] with m hm
        have hemp : {ω' : Ω m | c ≤ U_env m ω'} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω' hω' ↦ by
            have heq : U_env m ω' = C * ∑ j : Fin J, |w_emp m j - ω j| := by
              dsimp [U_env]; simp
            rw [Set.mem_ofPred_eq, heq] at hω'
            linarith
        rw [hemp, measureReal_empty]
      · have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hJ)
        have : Nonempty 𝒮 := not_isEmpty_iff.mp hS
        let M_terms : ℕ := J * (Fintype.card 𝒮 + 1)
        have hM_pos : (0 : ℝ) < M_terms := by
          dsimp [M_terms]
          exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hJ) (Nat.succ_pos _))
        let δ : ℝ := c / (2 * C * M_terms)
        have hδ_pos : 0 < δ := by positivity
        have h_w_ev : ∀ j : Fin J, ∀ᶠ m in atTop, |w_emp m j - ω j| < δ := fun j ↦ by
          have ht : Tendsto (fun m ↦ |w_emp m j - ω j|) atTop (𝓝 0) := by
            simpa only [sub_self, abs_zero] using ((hN_prop j).sub_const (ω j)).abs
          exact ht.eventually (gt_mem_nhds hδ_pos)
        have h_all_w : ∀ᶠ m in atTop, ∀ j : Fin J, |w_emp m j - ω j| < δ :=
          eventually_all.mpr h_w_ev
        have h_p_tend : ∀ p : Fin J × 𝒮,
            Tendsto (fun m ↦ (P m).real {ω' : Ω m | δ ≤ |p_emp m ω' p.1 p.2 - f p.1 θ₀ p.2|})
              atTop (𝓝 0) := fun p ↦
          tendsto_cellFreq_sub_pmf U hU_meas hU_law hU_indep (fun j u ↦
            hreg.pos j θ₀ (interior_subset hreg.mem_interior) u) (hN_atTop p.1) p.2 hδ_pos
        have h_sum_p_tend :
            Tendsto (fun m ↦ ∑ p : Fin J × 𝒮,
              (P m).real {ω' : Ω m | δ ≤ |p_emp m ω' p.1 p.2 - f p.1 θ₀ p.2|}) atTop (𝓝 0) := by
          simpa only [Finset.sum_const, nsmul_zero] using
            tendsto_finsetSum Finset.univ fun p _ ↦ h_p_tend p
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_sum_p_tend
        filter_upwards [h_all_w] with m hm_w
        have hsub : {ω' : Ω m | c ≤ U_env m ω'} ⊆
            ⋃ p : Fin J × 𝒮, {ω' : Ω m | δ ≤ |p_emp m ω' p.1 p.2 - f p.1 θ₀ p.2|} := by
          intro ω' hω'
          rw [Set.mem_iUnion]
          by_contra! hlt
          have h_sum_lt : ∑ j : Fin J, (|w_emp m j - ω j| + ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u|) ≤
              (M_terms : ℝ) * δ := by
            calc ∑ j : Fin J, (|w_emp m j - ω j| + ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u|)
                ≤ ∑ _ : Fin J, (δ + ∑ _ : 𝒮, δ) := by
                  refine Finset.sum_le_sum fun j _ ↦ add_le_add (hm_w j).le ?_
                  exact Finset.sum_le_sum fun u _ ↦ (not_le.mp (hlt (j, u))).le
              _ = (M_terms : ℝ) * δ := by
                  dsimp [M_terms]
                  simp [Finset.sum_const, nsmul_eq_mul]
                  ring
          have hU_lt : U_env m ω' < c := by
            dsimp [U_env]
            calc C * ∑ j : Fin J, (|w_emp m j - ω j| + ∑ u : 𝒮, |p_emp m ω' j u - f j θ₀ u|)
                ≤ C * ((M_terms : ℝ) * δ) := mul_le_mul_of_nonneg_left h_sum_lt hC_pos.le
              _ = c / 2 := by dsimp [δ]; field_simp [hC_pos.ne', hM_pos.ne']
              _ < c := half_lt_self hc
          exact not_le_of_gt hU_lt hω'
        exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  exact tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hθ_max hU_meas_env hU_bound hU_tend hε

/-- **Global compact-domain weak consistency**: specialization of
`robustMLE_tendstoInProbability` to global approximate maximizers over `Θ` when `Θ` is compact. -/
theorem robustMLE_tendstoInProbability_of_isCompact {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    (hΘ : IsCompact Θ)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m))
    {θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d)}
    (hθ_mem : ∀ m ω', θ_hat m ω' ∈ Θ)
    (hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : Θ) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, interior_subset hreg.mem_interior⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem m ω'⟩))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) :=
  robustMLE_tendstoInProbability hreg hΘ Subset.rfl (interior_subset hreg.mem_interior)
    hN_atTop hN_prop U hU_meas hU_law hU_indep hθ_mem hθ_max hε

/-- **Existence of a consistent local multi-quantizer MLE (Casella–Berger Theorem 10.1.6)**:
under `MultiQuantizerRegularity` on an arbitrary (possibly unbounded) parameter set `Θ`, there
exists a measurable sequence of estimators `θ_hat m : Ω m → EuclideanSpace ℝ (Fin d)` taking values
in `Θ` that converges in probability to `θ₀` and satisfies the score equation
`∇_θ l̄_m(θ_hat m) = 0` (at an unconstrained local maximum in `interior Θ`) with probability
tending to `1`. -/
theorem exists_consistent_localRobustMLE {d J : ℕ} {𝒮 : Type*} [Fintype 𝒮]
    [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin J → EuclideanSpace ℝ (Fin d) → 𝒮 → ℝ} {ω : Fin J → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hreg : MultiQuantizerRegularity Θ f ω θ₀)
    {N : ℕ → Fin J → ℕ} (hN_atTop : ∀ j, Tendsto (fun m ↦ N m j) atTop atTop)
    (hN_prop : ∀ j, Tendsto (fun m ↦ (N m j : ℝ) / ((∑ j', N m j' : ℕ) : ℝ)) atTop (𝓝 (ω j)))
    (U : ∀ m (j : Fin J), Ω m → Fin (N m j) → 𝒮)
    (hU_meas : ∀ m j n u, MeasurableSet {ω' : Ω m | U m j ω' n = u})
    (hU_law : ∀ m j n u, (P m) {ω' : Ω m | U m j ω' n = u} = ENNReal.ofReal (f j θ₀ u))
    (hU_indep : ∀ m (j : Fin J), iIndepFun (fun n (ω' : Ω m) ↦ U m j ω' n) (P m)) :
    ∃ θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d),
      (∀ m, Measurable (θ_hat m)) ∧
      (∀ m ω', θ_hat m ω' ∈ Θ) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0)) ∧
      Tendsto (fun m ↦ (P m).real {ω' : Ω m |
        ∃ a : Fin d, partialDeriv a (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω'))
          (θ_hat m ω') ≠ 0}) atTop (𝓝 0) := by
  classical
  obtain ⟨r, hr_pos, _, hball_sub, _⟩ := hreg.thirdDeriv_bound
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall θ₀ r₀
  have hK_comp : IsCompact K := isCompact_closedBall θ₀ r₀
  have hK_sub_int : K ⊆ interior Θ :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
  have hK_sub : K ⊆ Θ := hK_sub_int.trans interior_subset
  have hθ₀_K : θ₀ ∈ K := Metric.mem_closedBall_self hr₀_pos.le
  obtain ⟨U_open, _, hU_sub, hU_cd⟩ := hreg.contDiff
  have h_cont : ∀ m (u_all : ∀ j : Fin J, Fin (N m j) → 𝒮),
      ContinuousOn (avgMultiLogLikelihood f (N m) u_all) K := by
    intro m u_all
    rw [show avgMultiLogLikelihood f (N m) u_all =
        fun θ ↦ ((∑ j : Fin J, N m j : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin J, ∑ n : Fin (N m j), Real.log (f j θ (u_all j n)) from by
      ext θ; simp [avgMultiLogLikelihood_def, multiLogLikelihood_def, singleLogLikelihood_def]]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_finsetSum Finset.univ fun n _ ↦ ?_)
    exact ContinuousOn.log ((hU_cd j (u_all j n)).continuousOn.mono (hK_sub.trans hU_sub))
      fun θ hθ ↦ (hreg.pos j θ (hK_sub hθ) _).ne'
  have h_argmax : ∀ m (u_all : ∀ j : Fin J, Fin (N m j) → 𝒮),
      ∃ θ_star ∈ K, IsMaxOn (avgMultiLogLikelihood f (N m) u_all) K θ_star :=
    fun m u_all ↦ hK_comp.exists_isMaxOn ⟨θ₀, hθ₀_K⟩ (h_cont m u_all)
  choose θ_star hθ_star_mem hθ_star_max using h_argmax
  let θ_hat : ∀ m, Ω m → EuclideanSpace ℝ (Fin d) :=
    fun m ω' ↦ θ_star m (fun j n ↦ U m j ω' n)
  have hU_all_meas : ∀ m,
      Measurable (fun (ω' : Ω m) (j : Fin J) (n : Fin (N m j)) ↦ U m j ω' n) := by
    intro m
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun n ↦ ?_
    intro s _
    have hs_eq : (fun ω' : Ω m ↦ U m j ω' n) ⁻¹' s =
        ⋃ u ∈ s, {ω' : Ω m | U m j ω' n = u} := by ext ω'; simp
    rw [hs_eq]
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦ hU_meas m j n u
  have hθ_meas : ∀ m, Measurable (θ_hat m) := fun m ↦
    (measurable_of_finite (θ_star m)).comp (hU_all_meas m)
  have hθ_mem_K : ∀ m ω', θ_hat m ω' ∈ K := fun m ω' ↦ hθ_star_mem m (fun j n ↦ U m j ω' n)
  have hθ_max : IsApproxMaximizer atTop P
      (fun m ω' (θ : K) ↦ avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω') θ.1)
      ⟨θ₀, hθ₀_K⟩
      (fun m ω' ↦ ⟨θ_hat m ω', hθ_mem_K m ω'⟩) := by
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun c hc ↦ ?_,
      fun m ω' ↦ ?_⟩
    · have hemp : ∀ m : ℕ, {ω' : Ω m | c ≤ (0 : ℝ)} = ∅ := fun _ ↦
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h hc
      simp [hemp]
    · simpa using (hθ_star_max m (fun j n ↦ U m j ω' n)) hθ₀_K
  have hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω' : Ω m | ε ≤ dist (θ_hat m ω') θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ robustMLE_tendstoInProbability hreg hK_comp hK_sub hθ₀_K hN_atTop hN_prop
      U hU_meas hU_law hU_indep hθ_mem_K hθ_max hε
  refine ⟨θ_hat, hθ_meas, fun m ω' ↦ hK_sub (hθ_mem_K m ω'), hcons, ?_⟩
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono ?_)
    (hcons r₀ hr₀_pos)
  intro ω' hω'
  simp only [Set.mem_ofPred_eq] at hω' ⊢
  by_contra! hlt
  have hball : θ_hat m ω' ∈ Metric.ball θ₀ r₀ := Metric.mem_ball.mpr hlt
  have hloc : IsLocalMax (avgMultiLogLikelihood f (N m) (fun j ↦ U m j ω')) (θ_hat m ω') :=
    (hθ_star_max m (fun j n ↦ U m j ω' n)).isLocalMax
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hball) Metric.ball_subset_closedBall)
  obtain ⟨a, ha⟩ := hω'
  exact ha (by rw [partialDeriv_def, hloc.fderiv_eq_zero, zero_apply])

end Papers.arxiv_1208_4161

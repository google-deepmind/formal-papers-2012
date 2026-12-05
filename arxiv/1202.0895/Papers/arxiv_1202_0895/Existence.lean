module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Charalambos D.
   Charalambous, Christos K. Kourtellaris, "Causal Rate Distortion Function on Abstract
   Alphabets: Optimal Reconstruction and Properties", arXiv:1202.0895 (v1),
   https://arxiv.org/abs/1202.0895. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1202_0895.CausalMarkov
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Weak Compactness and Existence of Optimal Causal Reconstruction (Section 3)

This module formalizes Section 3 of Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

* **Induced joint-measure spaces**: `causalJointMeasures` and `feasibleJointMeasures`, embedding
  causal channels and distortion-feasible causal channels into the space of joint probability
  measures `ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)` equipped with the topology of
  weak convergence.
* **Lemma 3.1** (`weak_compactness`):
  1. `isClosed_causalJointMeasures` and `isCompact_causalJointMeasures`: weak compactness of the
     causal joint-measure family when $\mathcal{X}_t$ are Polish and $\mathcal{Y}_t$ are compact
     Polish (together with fiber compactness `isCompact_causalJointMeasures_fiber`).
  2. `isClosed_feasibleJointMeasures` and `isCompact_feasibleJointMeasures`: weak closedness and
     compactness of the distortion-feasible subset $\overrightarrow{Q}_{0,n}(D)$ when
     $d_{0,n}(x^n, \cdot)$ is continuous on $\mathcal{Y}_{0,n}$.
* **Theorem 3.2** (`existence_rd`): `exists_optimal_causalKernel` and
  `exists_optimal_causalKernelSeq`, proving by lower semicontinuity of relative entropy and
  Weierstrass's theorem that the infimum $R_{0,n}^c(D)$ is attained by a feasible causal
  convolution kernel.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_1202_0895

section JointMeasureSets

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- The set of joint probability measures $P_{0,n} = \mu_{0,n} \otimes_m \overrightarrow{q}_{0,n}$
induced by causal product channels $\overrightarrow{q}_{0,n} \in
\overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})$ for a fixed source
distribution $\mu_{0,n}$. -/
def causalJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) :
    Set (ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
  {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) |
    ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n,
      (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ}

theorem causalJointMeasures_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) :
    causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ =
      {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) |
        ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n,
          (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ} := by
  unfold causalJointMeasures
  rfl

@[simp]
theorem mem_causalJointMeasures_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)} :
    P ∈ causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ↔
      ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n,
        (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ :=
  Iff.rfl

/-- The set of joint probability measures $P_{0,n} = \mu_{0,n} \otimes_m \overrightarrow{q}_{0,n}$
induced by distortion-feasible causal channels
$\overrightarrow{q}_{0,n} \in \overrightarrow{Q}_{0,n}(D)$. -/
def feasibleJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    Set (ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
  {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) |
    ∃ κ ∈ feasibleCausalKernels μ ρ D,
      (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ}

theorem feasibleJointMeasures_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D =
      {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) |
        ∃ κ ∈ feasibleCausalKernels μ ρ D,
          (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ} := by
  unfold feasibleJointMeasures
  rfl

@[simp]
theorem mem_feasibleJointMeasures_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {ρ : DistortionSeq 𝒳 𝒴 n} {D : ℝ}
    {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)} :
    P ∈ feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D ↔
      ∃ κ ∈ feasibleCausalKernels μ ρ D,
        (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = jointMeasure μ κ :=
  Iff.rfl

theorem feasibleJointMeasures_subset_causalJointMeasures {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D ⊆
      causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ := by
  intro P hP
  rcases (mem_feasibleJointMeasures_iff).mp hP with ⟨κ, hκ, hPeq⟩
  exact (mem_causalJointMeasures_iff).mpr ⟨κ, ((mem_feasibleCausalKernels_iff).mp hκ).1, hPeq⟩

theorem toProbabilityMeasure_jointMeasure_mem_causalJointMeasures {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    {κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ : κ ∈ CausalChannelSet 𝒳 𝒴 n) :
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ
    (jointMeasure μ κ).toProbabilityMeasure ∈ causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ := by
  have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ
  exact (mem_causalJointMeasures_iff).mpr ⟨κ, hκ, Measure.coe_toProbabilityMeasure _⟩

theorem toProbabilityMeasure_jointMeasure_mem_feasibleJointMeasures {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    {ρ : DistortionSeq 𝒳 𝒴 n} {D : ℝ}
    {κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ : κ ∈ feasibleCausalKernels μ ρ D) :
    have : IsMarkovKernel κ :=
      isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
    (jointMeasure μ κ).toProbabilityMeasure ∈
      feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D := by
  have : IsMarkovKernel κ :=
    isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
  exact (mem_feasibleJointMeasures_iff).mpr ⟨κ, hκ, Measure.coe_toProbabilityMeasure _⟩

theorem feasibleJointMeasures_nonempty_iff {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) :
    (feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D).Nonempty ↔
      (feasibleCausalKernels μ ρ D).Nonempty := by
  constructor
  · rintro ⟨P, hP⟩
    rcases (mem_feasibleJointMeasures_iff).mp hP with ⟨κ, hκ, _⟩
    exact ⟨κ, hκ⟩
  · rintro ⟨κ, hκ⟩
    have : IsMarkovKernel κ :=
      isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
    exact ⟨(jointMeasure μ κ).toProbabilityMeasure,
      toProbabilityMeasure_jointMeasure_mem_feasibleJointMeasures μ hκ⟩

theorem feasibleJointMeasures_eq_empty_of_lt_zero {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ)
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) (hD : D < 0) :
    feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  rcases (mem_feasibleJointMeasures_iff).mp hP with ⟨κ, hκ, _⟩
  rw [mem_feasibleCausalKernels_iff] at hκ
  have hnonneg : 0 ≤ expectedDistortion μ κ ρ := by
    rw [expectedDistortion_def]
    refine integral_nonneg fun z => ?_
    rw [avgDistortion_def, totalDistortion_def]
    refine div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  linarith [hκ.2.2]

end JointMeasureSets

section StepHelpers

private def stepU {𝒳 𝒴 : ℕ → Type*} {n : ℕ} (i : Fin n)
    (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) : PrefixSpace 𝒳 i.val :=
  prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1

private def stepV {𝒳 𝒴 : ℕ → Type*} {n : ℕ} (i : Fin n)
    (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) : PrefixSpace 𝒴 i.val :=
  prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2

private def stepW {𝒳 𝒴 : ℕ → Type*} {n : ℕ} (i : Fin n)
    (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) : 𝒳 (i.val + 1) :=
  z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private noncomputable def stepKappaX {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ] (i : Fin n) :
    Kernel (PrefixSpace 𝒳 i.val) (𝒳 (i.val + 1)) :=
  condDistrib (fun x : PrefixSpace 𝒳 n => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    (prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt))) μ

private instance instIsMarkovKernel_stepKappaX {𝒳 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (i : Fin n) : IsMarkovKernel (stepKappaX (𝒳 := 𝒳) μ i) := by
  dsimp only [stepKappaX]; infer_instance

private lemma measurable_stepU {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Measurable (stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i) :=
  (measurable_prefixTrunc _).comp measurable_fst

private lemma measurable_stepV {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Measurable (stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i) :=
  (measurable_prefixTrunc _).comp measurable_snd

private lemma measurable_stepW {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Measurable (stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i) :=
  (measurable_pi_apply _).comp measurable_fst

private lemma continuous_stepU {𝒳 𝒴 : ℕ → Type*} [∀ t, TopologicalSpace (𝒳 t)]
    [∀ t, TopologicalSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Continuous (stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i) := by
  have h : stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i = fun z (j : Fin (i.val + 1)) =>
      z.1 ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.isLt)
        (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)))⟩ := by
    ext z j; exact prefixTrunc_apply _ z.1 j
  rw [h]
  exact (continuous_pi fun j => continuous_apply _).comp continuous_fst

private lemma continuous_stepV {𝒳 𝒴 : ℕ → Type*} [∀ t, TopologicalSpace (𝒳 t)]
    [∀ t, TopologicalSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Continuous (stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i) := by
  have h : stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i = fun z (j : Fin (i.val + 1)) =>
      z.2 ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ j.isLt)
        (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)))⟩ := by
    ext z j; exact prefixTrunc_apply _ z.2 j
  rw [h]
  exact (continuous_pi fun j => continuous_apply _).comp continuous_snd

private lemma continuous_stepW {𝒳 𝒴 : ℕ → Type*} [∀ t, TopologicalSpace (𝒳 t)]
    [∀ t, TopologicalSpace (𝒴 t)] {n : ℕ} (i : Fin n) :
    Continuous (stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i) :=
  (continuous_apply _).comp continuous_fst

end StepHelpers

section WeakCompactness

variable {𝒳 𝒴 : ℕ → Type*}
  [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)]
  [∀ t, MeasurableSpace (𝒳 t)] [∀ t, BorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
  [∀ t, TopologicalSpace (𝒴 t)] [∀ t, PolishSpace (𝒴 t)] [∀ t, CompactSpace (𝒴 t)]
  [∀ t, MeasurableSpace (𝒴 t)] [∀ t, BorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)]

private def fixedSourceMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) :
    Set (ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
  {P | (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ}

omit [∀ t, Nonempty (𝒳 t)] [∀ t, CompactSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)] in
private lemma isClosed_fixedSourceMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] :
    IsClosed (fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) := by
  have hcont : Continuous (fun P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) =>
      P.map Prod.fst) :=
    ProbabilityMeasure.continuous_map continuous_fst
  have hset : fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ =
      (fun P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) => P.map Prod.fst) ⁻¹'
        {μ.toProbabilityMeasure} := by
    ext P
    simp only [fixedSourceMeasures, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hfst
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      exact hfst
    · intro hmap
      have h := congrArg
        (fun Q : ProbabilityMeasure (PrefixSpace 𝒳 n) => (Q : Measure (PrefixSpace 𝒳 n))) hmap
      rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] at h
      exact h
  rw [hset]
  exact isClosed_singleton.preimage hcont

omit [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)] in
private lemma isCompact_fixedSourceMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] :
    IsCompact (fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) := by
  let S : Set (Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
    {((P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :
        Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) |
      P ∈ fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ}
  have htight_fst : IsTightMeasureSet (Measure.fst '' S) := by
    refine (MeasureTheory.isTightMeasureSet_singleton (μ := μ)).subset ?_
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact hP
  have htight_snd : IsTightMeasureSet (Measure.snd '' S) :=
    IsTightMeasureSet.of_compactSpace
  have htight : IsTightMeasureSet S := IsTightMeasureSet.prodMk htight_fst htight_snd
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  rwa [(isClosed_fixedSourceMeasures μ).closure_eq] at hcomp

omit [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒳 t)]
  [∀ t, BorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
  [∀ t, TopologicalSpace (𝒴 t)] [∀ t, PolishSpace (𝒴 t)] [∀ t, CompactSpace (𝒴 t)]
  [∀ t, MeasurableSpace (𝒴 t)] [∀ t, BorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)] in
private lemma condMutualInfoRV_congr_measure {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] (h : P₁ = P₂) :
    condMutualInfoRV X Y Z P₁ = condMutualInfoRV X Y Z P₂ := by
  subst h; rfl

omit [∀ t, CompactSpace (𝒴 t)] in
private lemma map_step_eq_compProd_of_condMutualInfoRV_eq_zero
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure M]
    (hfst : M.fst = μ) (i : Fin n)
    (h0 : condMutualInfoRV
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
      M = 0) :
    M.map (fun z => ((stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i z, stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i z),
        stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i z)) =
      (M.map (fun z => (stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i z, stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i z))) ⊗ₘ
        ((stepKappaX (𝒳 := 𝒳) μ i).comap Prod.fst measurable_fst) := by
  let hi : i.val ≤ n := Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)
  let u := stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let v := stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let w := stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let κX := stepKappaX (𝒳 := 𝒳) μ i
  change M.map (fun z => ((u z, v z), w z)) =
    (M.map (fun z => (u z, v z))) ⊗ₘ (κX.comap Prod.fst measurable_fst)
  have hu : Measurable u := measurable_stepU i
  have hv : Measurable v := measurable_stepV i
  have hw : Measurable w := measurable_stepW i
  let ρ := M.map fun z => (u z, (v z, w z))
  have hρ_meas : Measurable fun z => (u z, (v z, w z)) := hu.prodMk (hv.prodMk hw)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hρ_meas.aemeasurable).mpr inferInstance
  have hmeas_mi : Measurable fun a : PrefixSpace 𝒳 i.val => mutualInfo (ρ.condKernel a) := by
    have heq : (fun a => mutualInfo (ρ.condKernel a)) =
        fun a => klDiv (ρ.condKernel a)
          (Kernel.prod (Kernel.fst ρ.condKernel) (Kernel.snd ρ.condKernel) a) := by
      ext a
      rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      rfl
    rw [heq]
    exact Kernel.measurable_klDiv _ _
  rw [condMutualInfoRV_def] at h0
  change (∫⁻ a, mutualInfo (ρ.condKernel a) ∂ρ.fst) = 0 at h0
  have hae_prod : ∀ᵐ a ∂ρ.fst,
      ρ.condKernel a = (ρ.condKernel a).fst.prod (ρ.condKernel a).snd := by
    refine ((lintegral_eq_zero_iff hmeas_mi).mp h0).mono fun a ha => ?_
    exact (mutualInfo_eq_zero_iff (ρ := ρ.condKernel a)).mp ha
  have hρ_fst : ρ.fst = μ.map (prefixTrunc hi) := by
    rw [Measure.fst, Measure.map_map measurable_fst hρ_meas, ← hfst, Measure.fst,
      Measure.map_map (measurable_prefixTrunc hi) measurable_fst]
    rfl
  have hMuw_1 : M.map (fun z => (u z, w z)) = ρ.fst ⊗ₘ κX := by
    have hcomp : M.map (fun z => (u z, w z)) =
        μ.map (fun x => (prefixTrunc hi x, x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      rw [← hfst, Measure.fst, Measure.map_map
        ((measurable_prefixTrunc hi).prodMk (measurable_pi_apply _)) measurable_fst]
      rfl
    rw [hcomp, hρ_fst]
    dsimp only [κX, stepKappaX]
    exact (compProd_map_condDistrib (μ := μ)
      (measurable_prefixTrunc hi).aemeasurable (measurable_pi_apply _).aemeasurable).symm
  have hMuw_2 : M.map (fun z => (u z, w z)) = ρ.fst ⊗ₘ Kernel.snd ρ.condKernel := by
    have hm : M.map (fun z => (u z, w z)) = ρ.map (Prod.map id Prod.snd) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_snd) hρ_meas]; rfl
    rw [hm]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_snd) hs,
      Measure.compProd_apply hs, Measure.compProd_apply ((measurable_id.prodMap measurable_snd) hs)]
    refine lintegral_congr fun a => ?_
    rw [Kernel.snd_apply, Measure.map_apply measurable_snd (measurable_prodMk_left hs)]
    rfl
  have hae_snd : Kernel.snd ρ.condKernel =ᵐ[ρ.fst] κX := by
    set Muw := M.map (fun z => (u z, w z))
    have : IsProbabilityMeasure Muw :=
      (Measure.isProbabilityMeasure_map_iff (hu.prodMk hw).aemeasurable).mpr inferInstance
    have hMuw_fst : Muw.fst = ρ.fst := by
      rw [show Muw = ρ.fst ⊗ₘ κX from hMuw_1, Measure.fst_compProd]
    have hae1 := eq_condKernel_of_measure_eq_compProd (Kernel.snd ρ.condKernel)
      (by rw [hMuw_fst]; exact hMuw_2)
    have hae2 := eq_condKernel_of_measure_eq_compProd κX (by rw [hMuw_fst]; exact hMuw_1)
    rw [← hMuw_fst]
    filter_upwards [hae1, hae2] with a h1 h2
    exact h1.trans h2.symm
  have hMuv : M.map (fun z => (u z, v z)) = ρ.fst ⊗ₘ Kernel.fst ρ.condKernel := by
    have hm : M.map (fun z => (u z, v z)) = ρ.map (Prod.map id Prod.fst) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) hρ_meas]; rfl
    rw [hm]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
      Measure.compProd_apply hs, Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs)]
    refine lintegral_congr fun a => ?_
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
    rfl
  have hperm : Measurable (fun t : PrefixSpace 𝒳 i.val × (PrefixSpace 𝒴 i.val × 𝒳 (i.val + 1)) =>
      ((t.1, t.2.1), t.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hLHS : M.map (fun z => ((u z, v z), w z)) =
      ρ.map (fun t => ((t.1, t.2.1), t.2.2)) := by
    rw [Measure.map_map hperm hρ_meas]; rfl
  rw [hLHS, hMuv]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  ext s hs
  rw [Measure.map_apply hperm hs, Measure.compProd_apply (hperm hs),
    Measure.compProd_apply hs, Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_prod, hae_snd] with a hprod hsnd
  have hprod' : ρ.condKernel a = (Kernel.fst ρ.condKernel a).prod (κX a) := by
    rw [hprod]
    exact congrArg ((ρ.condKernel a).fst.prod ·) hsnd
  rw [hprod', Measure.prod_apply ((hperm hs).preimage measurable_prodMk_left)]
  refine lintegral_congr fun b => ?_
  rw [Kernel.comap_apply]
  rfl

omit [∀ t, CompactSpace (𝒴 t)] in
private lemma condMutualInfoRV_eq_zero_of_map_step_eq_compProd
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure M]
    (i : Fin n)
    (heq :
      M.map (fun z => ((stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i z, stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i z),
          stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i z)) =
        (M.map (fun z => (stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i z, stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i z))) ⊗ₘ
          ((stepKappaX (𝒳 := 𝒳) μ i).comap Prod.fst measurable_fst)) :
    condMutualInfoRV
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
      M = 0 := by
  let u := stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let v := stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let w := stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i
  let κX := stepKappaX (𝒳 := 𝒳) μ i
  change M.map (fun z => ((u z, v z), w z)) =
    (M.map (fun z => (u z, v z))) ⊗ₘ (κX.comap Prod.fst measurable_fst) at heq
  have hu : Measurable u := measurable_stepU i
  have hv : Measurable v := measurable_stepV i
  have hw : Measurable w := measurable_stepW i
  let ρ := M.map fun z => (u z, (v z, w z))
  have hρ_meas : Measurable fun z => (u z, (v z, w z)) := hu.prodMk (hv.prodMk hw)
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hρ_meas.aemeasurable).mpr inferInstance
  let κY : Kernel (PrefixSpace 𝒳 i.val) (PrefixSpace 𝒴 i.val) := Kernel.fst ρ.condKernel
  have hMuv : M.map (fun z => (u z, v z)) = ρ.fst ⊗ₘ κY := by
    have hm : M.map (fun z => (u z, v z)) = ρ.map (Prod.map id Prod.fst) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) hρ_meas]; rfl
    rw [hm]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) hs,
      Measure.compProd_apply hs, Measure.compProd_apply ((measurable_id.prodMap measurable_fst) hs)]
    refine lintegral_congr fun a => ?_
    rw [Kernel.fst_apply, Measure.map_apply measurable_fst (measurable_prodMk_left hs)]
    rfl
  have hperm : Measurable
      (fun q : (PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val) × 𝒳 (i.val + 1) =>
        (q.1.1, (q.1.2, q.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hρ_arr : ρ = (M.map (fun z => ((u z, v z), w z))).map
      (fun q => (q.1.1, (q.1.2, q.2))) := by
    rw [Measure.map_map hperm ((hu.prodMk hv).prodMk hw)]; rfl
  have hρ_comp : ρ = ρ.fst ⊗ₘ (κY.prod κX) := by
    conv_lhs => rw [hρ_arr, heq, hMuv]
    ext s hs
    rw [Measure.map_apply hperm hs, Measure.compProd_apply (hperm hs),
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hperm hs)),
      Measure.compProd_apply hs]
    refine lintegral_congr fun a => ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun b => ?_
    rw [Kernel.comap_apply]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd (κY.prod κX) hρ_comp
  rw [condMutualInfoRV_def]
  change (∫⁻ a, mutualInfo (ρ.condKernel a) ∂ρ.fst) = 0
  have hae0 : ∀ᵐ a ∂ρ.fst, mutualInfo (ρ.condKernel a) = 0 := by
    filter_upwards [hae] with a ha
    rw [← ha, Kernel.prod_apply, mutualInfo_prod]
  simp [lintegral_congr_ae hae0]

private lemma eq_of_forall_bcf_mul_integral_eq_metric
    {α β : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ₁ μ₂ : Measure (α × β)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (g : α →ᵇ ℝ) (k : β →ᵇ ℝ),
      ∫ q, g q.1 * k q.2 ∂μ₁ = ∫ q, g q.1 * k q.2 ∂μ₂) :
    μ₁ = μ₂ := by
  let S₁ : Set (Set α) := {E | IsClosed E}
  let S₂ : Set (Set β) := {F | IsClosed F}
  let C_rect : Set (Set (α × β)) := Set.image2 (· ×ˢ ·) S₁ S₂
  have hspan₁ : IsCountablySpanning S₁ :=
    ⟨fun _ => Set.univ, fun _ => isClosed_univ, Set.iUnion_const _⟩
  have hspan₂ : IsCountablySpanning S₂ :=
    ⟨fun _ => Set.univ, fun _ => isClosed_univ, Set.iUnion_const _⟩
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (α × β)) =
      MeasurableSpace.generateFrom C_rect := by
    have hA : ‹MeasurableSpace α› = MeasurableSpace.generateFrom S₁ :=
      BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    have hB : ‹MeasurableSpace β› = MeasurableSpace.generateFrom S₂ :=
      BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    rw [hA, hB]
    exact generateFrom_prod_eq hspan₁ hspan₂
  have hpi : IsPiSystem C_rect := by
    rintro _ ⟨E₁, hE₁, F₁, hF₁, rfl⟩ _ ⟨E₂, hE₂, F₂, hF₂, rfl⟩ _
    refine ⟨E₁ ∩ E₂, hE₁.inter hE₂, F₁ ∩ F₂, hF₁.inter hF₂, ?_⟩
    exact Set.prod_inter_prod.symm
  refine MeasureTheory.ext_of_generate_finite C_rect hgen hpi ?_ (by simp [measure_univ])
  rintro _ ⟨E, hE, F, hF, rfl⟩
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  let φ : ℕ → α →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => max 0 (1 - (n : ℝ) * Metric.infDist x E),
        continuous_const.max (continuous_const.sub (continuous_const.mul
          (Metric.continuous_infDist_pt E)))⟩
      1 fun x y => by
        have hx0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x E) := le_max_left _ _
        have hx1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x E) ≤ 1 :=
          max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        have hy0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist y E) := le_max_left _ _
        have hy1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist y E) ≤ 1 :=
          max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
        constructor <;> linarith
  let ψ : ℕ → β →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => max 0 (1 - (n : ℝ) * Metric.infDist y F),
        continuous_const.max (continuous_const.sub (continuous_const.mul
          (Metric.continuous_infDist_pt F)))⟩
      1 fun x y => by
        have hx0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x F) := le_max_left _ _
        have hx1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist x F) ≤ 1 :=
          max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        have hy0 : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist y F) := le_max_left _ _
        have hy1 : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist y F) ≤ 1 :=
          max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
        simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
        constructor <;> linarith
  have hφ_lim : ∀ x : α,
      Tendsto (fun n => φ n x) atTop (𝓝 (E.indicator (1 : α → ℝ) x)) := by
    intro x
    by_cases hx : x ∈ E
    · simp only [φ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one,
        Set.indicator_of_mem hx, Pi.one_apply, tendsto_const_nhds]
    · have hpos : 0 < Metric.infDist x E := by
        rw [← hE.closure_eq] at hx
        exact (Metric.infDist_pos_iff_notMem_closure hEne).mp hx
      simp only [Set.indicator_of_notMem hx]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x E)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : 1 ≤ (n : ℝ) * Metric.infDist x E := by
        have h1 : 1 / Metric.infDist x E < n := hN.trans_le (Nat.cast_le.mpr hn)
        exact (div_lt_iff₀ hpos).mp h1 |>.le
      simp only [φ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact max_eq_left (sub_nonpos.mpr hn')
  have hψ_lim : ∀ y : β,
      Tendsto (fun n => ψ n y) atTop (𝓝 (F.indicator (1 : β → ℝ) y)) := by
    intro y
    by_cases hy : y ∈ F
    · simp only [ψ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        Metric.infDist_zero_of_mem hy, mul_zero, sub_zero, max_eq_right zero_le_one,
        Set.indicator_of_mem hy, Pi.one_apply, tendsto_const_nhds]
    · have hpos : 0 < Metric.infDist y F := by
        rw [← hF.closure_eq] at hy
        exact (Metric.infDist_pos_iff_notMem_closure hFne).mp hy
      simp only [Set.indicator_of_notMem hy]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y F)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : 1 ≤ (n : ℝ) * Metric.infDist y F := by
        have h1 : 1 / Metric.infDist y F < n := hN.trans_le (Nat.cast_le.mpr hn)
        exact (div_lt_iff₀ hpos).mp h1 |>.le
      simp only [ψ, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact max_eq_left (sub_nonpos.mpr hn')
  have hlim_prod : ∀ q : α × β,
      Tendsto (fun n => φ n q.1 * ψ n q.2) atTop
        (𝓝 ((E ×ˢ F).indicator (1 : α × β → ℝ) q)) := by
    intro q
    have hmul := (hφ_lim q.1).mul (hψ_lim q.2)
    have hind : E.indicator (1 : α → ℝ) q.1 * F.indicator (1 : β → ℝ) q.2 =
        (E ×ˢ F).indicator (1 : α × β → ℝ) q := by
      by_cases h1 : q.1 ∈ E <;> by_cases h2 : q.2 ∈ F <;> simp [h1, h2]
    rwa [hind] at hmul
  have hbound : ∀ (n : ℕ) (q : α × β), ‖φ n q.1 * ψ n q.2‖ ≤ (1 : ℝ) := by
    intro n q
    have hφ0 : 0 ≤ φ n q.1 := le_max_left _ _
    have hφ1 : φ n q.1 ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
    have hψ0 : 0 ≤ ψ n q.2 := le_max_left _ _
    have hψ1 : ψ n q.2 ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hφ0 hψ0)]
    exact (mul_le_mul hφ1 hψ1 hψ0 zero_le_one).trans_eq (one_mul 1)
  have hmeas_seq : ∀ n : ℕ,
      AEStronglyMeasurable (fun q : α × β => φ n q.1 * ψ n q.2) μ₁ := fun n =>
    (((φ n).continuous.measurable.comp measurable_fst).mul
      ((ψ n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have hmeas_seq₂ : ∀ n : ℕ,
      AEStronglyMeasurable (fun q : α × β => φ n q.1 * ψ n q.2) μ₂ := fun n =>
    (((φ n).continuous.measurable.comp measurable_fst).mul
      ((ψ n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have ht₁ := tendsto_integral_of_dominated_convergence (μ := μ₁) (fun _ => (1 : ℝ))
    hmeas_seq (integrable_const 1) (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hlim_prod)
  have ht₂ := tendsto_integral_of_dominated_convergence (μ := μ₂) (fun _ => (1 : ℝ))
    hmeas_seq₂ (integrable_const 1) (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hlim_prod)
  have heq_seq : (fun n => ∫ q, φ n q.1 * ψ n q.2 ∂μ₁) =
      fun n => ∫ q, φ n q.1 * ψ n q.2 ∂μ₂ :=
    funext fun n => h (φ n) (ψ n)
  rw [heq_seq] at ht₁
  have hint_eq := tendsto_nhds_unique ht₁ ht₂
  rw [integral_indicator_one (hE.measurableSet.prod hF.measurableSet),
    integral_indicator_one (hE.measurableSet.prod hF.measurableSet)] at hint_eq
  rw [← ofReal_measureReal (measure_ne_top μ₁ (E ×ˢ F)),
    ← ofReal_measureReal (measure_ne_top μ₂ (E ×ˢ F)), hint_eq]

private lemma eq_of_forall_bcf_mul_integral_eq
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace.MetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    {μ₁ μ₂ : Measure (α × β)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (g : α →ᵇ ℝ) (k : β →ᵇ ℝ),
      ∫ q, g q.1 * k q.2 ∂μ₁ = ∫ q, g q.1 * k q.2 ∂μ₂) :
    μ₁ = μ₂ := by
  let mα : MetricSpace α := TopologicalSpace.metrizableSpaceMetric α
  let mβ : MetricSpace β := TopologicalSpace.metrizableSpaceMetric β
  exact @eq_of_forall_bcf_mul_integral_eq_metric α β mα _ _ mβ _ _ μ₁ μ₂ _ _ h

omit [∀ t, CompactSpace (𝒴 t)] in
private lemma mem_causalJointMeasures_of_mem_closure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)}
    (hP : P ∈ closure (causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ)) :
    P ∈ causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ := by
  have hsub : causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ⊆
      fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ := by
    intro Q hQ
    rcases (mem_causalJointMeasures_iff).mp hQ with ⟨κ, hκ, hQeq⟩
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ
    change (Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ
    rw [hQeq, jointMeasure_fst]
  have hP_fixed : P ∈ fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ :=
    (isClosed_fixedSourceMeasures μ).closure_subset_iff.mpr hsub hP
  have hP_fst : (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ := hP_fixed
  have hstep : ∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
        (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = 0 := by
    intro i
    let hi : i.val ≤ n := Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)
    let u := stepU (𝒳 := 𝒳) (𝒴 := 𝒴) i
    let v := stepV (𝒳 := 𝒳) (𝒴 := 𝒴) i
    let w := stepW (𝒳 := 𝒳) (𝒴 := 𝒴) i
    let κX := stepKappaX (𝒳 := 𝒳) μ i
    have hu_cont : Continuous u := continuous_stepU i
    have hv_cont : Continuous v := continuous_stepV i
    have hw_cont : Continuous w := continuous_stepW i
    have hu_meas : Measurable u := measurable_stepU i
    have hv_meas : Measurable v := measurable_stepV i
    have hw_meas : Measurable w := measurable_stepW i
    have hint_eq :
        ∀ (g : (PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val) →ᵇ ℝ) (h : 𝒳 (i.val + 1) →ᵇ ℝ),
          ∫ q, g q.1 * h q.2 ∂((P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map
            (fun z => ((u z, v z), w z))) =
          ∫ q, g q.1 * h q.2 ∂(((P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map
            (fun z => (u z, v z))) ⊗ₘ (κX.comap Prod.fst measurable_fst)) := by
      intro g h
      let hbar : PrefixSpace 𝒳 i.val → ℝ := fun a => ∫ c, h c ∂(κX a)
      let μX : Measure (PrefixSpace 𝒳 i.val) := μ.map (prefixTrunc hi)
      have hμX_prob : IsProbabilityMeasure μX :=
        (Measure.isProbabilityMeasure_map_iff (measurable_prefixTrunc hi).aemeasurable).mpr
          inferInstance
      have hμX_reg : μX.WeaklyRegular :=
        MeasureTheory.Measure.InnerRegularWRT.weaklyRegular_of_finite μX
          ((MeasureTheory.innerRegularWRT_isCompact_isClosed_isOpen μX).mono
            (fun _ => id) (fun _ hs => hs.2))
      have hbar_meas : StronglyMeasurable hbar :=
        h.continuous.measurable.stronglyMeasurable.integral_kernel
      have hbar_bound : ∀ a, ‖hbar a‖ ≤ ‖h‖ := fun a => by
        calc ‖∫ c, h c ∂(κX a)‖
            ≤ ∫ c, ‖h c‖ ∂(κX a) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : 𝒳 (i.val + 1), ‖h‖ ∂(κX a) :=
              integral_mono (h.integrable (μ := κX a)).norm (integrable_const _) fun c =>
                h.norm_coe_le_norm c
          _ = ‖h‖ := by simp [probReal_univ]
      have hbar_int : Integrable hbar μX :=
        Integrable.of_bound hbar_meas.aestronglyMeasurable ‖h‖
          (Eventually.of_forall hbar_bound)
      let uvMap : ContinuousMap (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)
          (PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val) :=
        ⟨fun z => (u z, v z), hu_cont.prodMk hv_cont⟩
      let uMap : ContinuousMap (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (PrefixSpace 𝒳 i.val) :=
        ⟨u, hu_cont⟩
      let wMap : ContinuousMap (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) (𝒳 (i.val + 1)) :=
        ⟨w, hw_cont⟩
      let gh_bcf : (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) →ᵇ ℝ :=
        (g.compContinuous uvMap) * (h.compContinuous wMap)
      have h_lhs : ∀ (M : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)),
          ∫ q, g q.1 * h q.2 ∂((M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map
            (fun z => ((u z, v z), w z))) =
            ∫ z, gh_bcf z ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := fun M => by
        have hcont : Continuous (fun q : (PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val) ×
            𝒳 (i.val + 1) => g q.1 * h q.2) :=
          (g.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)
        rw [integral_map ((hu_meas.prodMk hv_meas).prodMk hw_meas).aemeasurable
          hcont.measurable.aestronglyMeasurable]
        rfl
      have h_rhs : ∀ (M : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)),
          ∫ q, g q.1 * h q.2 ∂(((M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map
              (fun z => (u z, v z))) ⊗ₘ (κX.comap Prod.fst measurable_fst)) =
            ∫ z, g (u z, v z) * hbar (u z)
              ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := fun M => by
        let νM := (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map (fun z => (u z, v z))
        let gh_prod : ((PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val) × 𝒳 (i.val + 1)) →ᵇ ℝ :=
          (g.compContinuous ContinuousMap.fst) * (h.compContinuous ContinuousMap.snd)
        have hνM_prob : IsProbabilityMeasure νM :=
          (Measure.isProbabilityMeasure_map_iff (hu_meas.prodMk hv_meas).aemeasurable).mpr
            inferInstance
        have hcomp_prob : IsProbabilityMeasure (νM ⊗ₘ (κX.comap Prod.fst measurable_fst)) := by
          dsimp only [κX]
          infer_instance
        have hint_prod : Integrable (fun q => g q.1 * h q.2)
            (νM ⊗ₘ (κX.comap Prod.fst measurable_fst)) :=
          gh_prod.integrable (μ := νM ⊗ₘ (κX.comap Prod.fst measurable_fst))
        rw [Measure.integral_compProd hint_prod]
        trans ∫ a : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val, g a * hbar a.1 ∂νM
        · refine integral_congr_ae (ae_of_all _ fun a => ?_)
          dsimp only
          rw [Kernel.comap_apply, integral_const_mul]
        have hm_ghbar : Measurable (fun p : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
            g p * hbar p.1) :=
          g.continuous.measurable.mul (hbar_meas.measurable.comp measurable_fst)
        rw [integral_map (hu_meas.prodMk hv_meas).aemeasurable hm_ghbar.aestronglyMeasurable]
      have h_approx_err : ∀ (ε : ℝ), 0 < ε → ∃ f : PrefixSpace 𝒳 i.val →ᵇ ℝ,
          ∀ (M : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)),
            (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ →
            |∫ z, g (u z, v z) * hbar (u z)
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) -
              ∫ z, (g.compContinuous uvMap * f.compContinuous uMap) z
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))| ≤
              ε := by
        intro ε hε
        let Cg : ℝ := max ‖g‖ 1
        have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hCg_bound : ∀ p, ‖g p‖ ≤ Cg := fun p =>
          (g.norm_coe_le_norm p).trans (le_max_left _ _)
        obtain ⟨f, hf_sub, _⟩ := hbar_int.exists_boundedContinuous_integral_sub_le
          (div_pos hε hCg_pos)
        refine ⟨f, fun M hM_fst => ?_⟩
        let gf_bcf : (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) →ᵇ ℝ :=
          g.compContinuous uvMap * f.compContinuous uMap
        have hm_lhs : Integrable (fun z => g (u z, v z) * hbar (u z))
            (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
          ((g.continuous.measurable.comp (hu_meas.prodMk hv_meas)).mul
            (hbar_meas.measurable.comp hu_meas)).aestronglyMeasurable |> fun hm =>
              Integrable.of_bound hm (Cg * ‖h‖) (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hCg_bound _) (hbar_bound _) (abs_nonneg _) hCg_pos.le)
        have hMu : (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map u = μX := by
          have hcomp : u = prefixTrunc hi ∘ Prod.fst := rfl
          rw [hcomp, ← Measure.map_map (measurable_prefixTrunc hi) measurable_fst,
            ← Measure.fst, hM_fst]
        have hm_abs_prod : Integrable (fun z => |g (u z, v z)| * |hbar (u z) - f (u z)|)
            (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
          Integrable.of_bound
            ((continuous_abs.measurable.comp
                (g.continuous.measurable.comp (hu_meas.prodMk hv_meas))).mul
              (continuous_abs.measurable.comp
                ((hbar_meas.measurable.sub f.continuous.measurable).comp
                  hu_meas))).aestronglyMeasurable
            (Cg * (‖h‖ + ‖f‖)) (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
              refine mul_le_mul (hCg_bound _) ?_ (abs_nonneg _) hCg_pos.le
              exact (abs_sub _ _).trans (add_le_add (hbar_bound _) (f.norm_coe_le_norm _)))
        have hm_norm_comp : Integrable (fun z => Cg * ‖hbar (u z) - f (u z)‖)
            (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
          ((hMu ▸ (hbar_int.sub (f.integrable (μ := μX))).norm).comp_measurable
            hu_meas).const_mul Cg
        calc |∫ z, g (u z, v z) * hbar (u z)
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) -
              ∫ z, gf_bcf z ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))|
            = |∫ z, (g (u z, v z) * hbar (u z) - gf_bcf z)
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))| := by
                rw [integral_sub hm_lhs
                  (gf_bcf.integrable (μ := (M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))))]
          _ ≤ ∫ z, |g (u z, v z) * hbar (u z) - gf_bcf z|
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
                abs_integral_le_integral_abs
          _ = ∫ z, |g (u z, v z)| * |hbar (u z) - f (u z)|
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := by
                refine integral_congr_ae (Eventually.of_forall fun z => ?_)
                simp only [gf_bcf, FunLike.coe_mul, Pi.mul_apply,
                  BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, uvMap,
                  uMap, ← mul_sub, abs_mul]
          _ ≤ ∫ z, Cg * ‖hbar (u z) - f (u z)‖
                ∂(M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := by
                refine integral_mono hm_abs_prod hm_norm_comp fun z => ?_
                rw [Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hCg_bound _) (abs_nonneg _)
          _ = Cg * ∫ a, ‖hbar a - f a‖ ∂μX := by
                have hm_diff : AEStronglyMeasurable (fun a => ‖hbar a - f a‖)
                    ((M : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).map u) :=
                  (hbar_meas.measurable.sub f.continuous.measurable).norm.aestronglyMeasurable
                rw [integral_const_mul, ← hMu, integral_map hu_meas.aemeasurable hm_diff]
          _ ≤ Cg * (ε / Cg) := mul_le_mul_of_nonneg_left hf_sub hCg_pos.le
          _ = ε := mul_div_cancel₀ ε hCg_pos.ne'
      refine eq_of_forall_dist_le fun ε hε => ?_
      have hε5 : 0 < ε / 5 := by linarith
      obtain ⟨f, hf_err⟩ := h_approx_err (ε / 5) hε5
      let gf_bcf : (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) →ᵇ ℝ :=
        g.compContinuous uvMap * f.compContinuous uMap
      have hcont_gh :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction gh_bcf
      have hcont_gf :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction gf_bcf
      let U₁ : Set (ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
        (fun M => ∫ z, gh_bcf z ∂(M : Measure _)) ⁻¹'
          Metric.ball (∫ z, gh_bcf z ∂(P : Measure _)) (ε / 5)
      let U₂ : Set (ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :=
        (fun M => ∫ z, gf_bcf z ∂(M : Measure _)) ⁻¹'
          Metric.ball (∫ z, gf_bcf z ∂(P : Measure _)) (ε / 5)
      have hU_mem : U₁ ∩ U₂ ∈ 𝓝 P :=
        Filter.inter_mem
          ((Metric.isOpen_ball.preimage hcont_gh).mem_nhds (Metric.mem_ball_self hε5))
          ((Metric.isOpen_ball.preimage hcont_gf).mem_nhds (Metric.mem_ball_self hε5))
      obtain ⟨Q, hQU, hQ_mem⟩ := (mem_closure_iff_nhds).mp hP (U₁ ∩ U₂) hU_mem
      have hQ_fst : (Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ := hsub hQ_mem
      have hQ_eq : ∫ z, gh_bcf z ∂(Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) =
          ∫ z, g (u z, v z) * hbar (u z)
            ∂(Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := by
        rw [← h_lhs Q, ← h_rhs Q]
        rcases (mem_causalJointMeasures_iff).mp hQ_mem with ⟨κ, hκ, hQκ⟩
        rw [mem_causalChannelSet_iff] at hκ
        rcases hκ with ⟨q, hq, rfl⟩
        have hcmi : condMutualInfoRV
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
            (Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) = 0 := by
          rw [condMutualInfoRV_congr_measure hQκ]
          have h_equiv : (∃ q' : CausalKernelSeq 𝒳 𝒴 n, (∀ j, IsMarkovKernel (q' j)) ∧
                ∀ᵐ x ∂μ, causalConvolve q x = causalConvolve q' x) ↔
              (∀ j : Fin n,
                condMutualInfoRV
                  (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                    prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)) z.2)
                  (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨j.val + 1, by omega⟩)
                  (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                    prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)) z.1)
                  (jointMeasure μ (causalConvolve q)) = 0) :=
            (causalChannel_equiv_uncond μ (causalConvolve q)).1.out 1 3
          exact (h_equiv.mp ⟨q, hq, Eventually.of_forall fun _ => rfl⟩) i
        have hmapQ := map_step_eq_compProd_of_condMutualInfoRV_eq_zero
          μ (Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) hQ_fst i hcmi
        rw [hmapQ]
      set a1 := ∫ z, gh_bcf z ∂(P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      set a2 := ∫ z, gh_bcf z ∂(Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      set a3 := ∫ z, g (u z, v z) * hbar (u z)
        ∂(Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      set a4 := ∫ z, gf_bcf z ∂(Q : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      set a5 := ∫ z, gf_bcf z ∂(P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      set a6 := ∫ z, g (u z, v z) * hbar (u z)
        ∂(P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
      have h1 : |a1 - a2| < ε / 5 := by
        rw [abs_sub_comm]
        exact (Real.dist_eq _ _).symm ▸ Metric.mem_ball.mp hQU.1
      have h2 : |a4 - a5| < ε / 5 := (Real.dist_eq _ _).symm ▸ Metric.mem_ball.mp hQU.2
      have h3 : |a3 - a4| ≤ ε / 5 := hf_err Q hQ_fst
      have h4 : |a6 - a5| ≤ ε / 5 := hf_err P hP_fst
      rw [h_lhs P, h_rhs P, Real.dist_eq]
      change |a1 - a6| ≤ ε
      have hid : a1 - a6 = ((a1 - a2) + (a3 - a4) + (a4 - a5)) - (a6 - a5) := by
        rw [hQ_eq]; ring
      rw [hid]
      linarith [abs_sub ((a1 - a2) + (a3 - a4) + (a4 - a5)) (a6 - a5),
        abs_add_le ((a1 - a2) + (a3 - a4)) (a4 - a5), abs_add_le (a1 - a2) (a3 - a4)]
    have hmap_eq := eq_of_forall_bcf_mul_integral_eq hint_eq
    exact condMutualInfoRV_eq_zero_of_map_step_eq_compProd μ
      (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) i hmap_eq
  let q0n : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n) :=
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).condKernel
  have hdis : jointMeasure μ q0n = (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) := by
    rw [jointMeasure_def, ← hP_fst, Measure.disintegrate]
  have hstep' : ∀ i : Fin n,
      condMutualInfoRV
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => z.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
        (jointMeasure μ q0n) = 0 := by
    intro i
    rw [condMutualInfoRV_congr_measure hdis]
    exact hstep i
  have h1 := ((causalChannel_equiv_uncond μ q0n).1.out 3 1).mp hstep'
  rcases h1 with ⟨q, hq, hae⟩
  have hjoint := (ae_eq_causalConvolve_iff_jointMeasure_eq μ q0n q).mp hae
  refine (mem_causalJointMeasures_iff).mpr ⟨causalConvolve q,
    causalConvolve_mem_causalChannelSet q, (hdis.symm.trans hjoint)⟩

omit [∀ t, CompactSpace (𝒴 t)] in
/-- **Lemma 3.1(1) (weak closedness)**: The set of causal joint probability measures
$\{\mu_{0,n} \otimes_m \overrightarrow{q}_{0,n} : \overrightarrow{q}_{0,n} \in
\overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})\}$ is weakly closed in
`ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)`. -/
theorem isClosed_causalJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] :
    IsClosed (causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) :=
  closure_subset_iff_isClosed.mp fun _ hP => mem_causalJointMeasures_of_mem_closure μ hP

/-- **Lemma 3.1(1)**: For a fixed source probability measure
$\mu_{0,n}$ on a Polish product space $\mathcal{X}_{0,n}$ and compact Polish reconstruction space
$\mathcal{Y}_{0,n}$, the induced family of causal joint probability measures
$\{\mu_{0,n} \otimes_m \overrightarrow{q}_{0,n} : \overrightarrow{q}_{0,n} \in
\overrightarrow{\mathcal{Q}}(\mathcal{Y}_{0,n}; \mathcal{X}_{0,n})\}$ is weakly compact. -/
theorem isCompact_causalJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] :
    IsCompact (causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) := by
  refine (isCompact_fixedSourceMeasures μ).of_isClosed_subset
    (isClosed_causalJointMeasures μ) fun P hP => ?_
  rcases (mem_causalJointMeasures_iff).mp hP with ⟨κ, hκ, hPeq⟩
  have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ
  change (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ
  rw [hPeq, jointMeasure_fst]

omit [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)]
  [∀ t, BorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
  [∀ t, TopologicalSpace (𝒴 t)] [∀ t, PolishSpace (𝒴 t)]
  [∀ t, BorelSpace (𝒴 t)] [∀ t, CompactSpace (𝒴 t)] in
/-- Any probability measure $\nu$ on $\mathcal{Y}_{0,n}$ is realized identically as the causal
convolution of a source-independent Markov causal kernel sequence on standard Borel alphabets. -/
theorem exists_causalKernelSeq_causalConvolve_eq [∀ t, StandardBorelSpace (𝒴 t)] {n : ℕ}
    (ν : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure ν] :
    ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
      ∀ x : PrefixSpace 𝒳 n, causalConvolve q x = ν := by
  let π : ∀ i : Fin (n + 1), PrefixSpace 𝒴 n → PastSpace 𝒴 i.val :=
    fun i y k => y ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩
  have hπ_meas : ∀ i : Fin (n + 1), Measurable (π i) := fun i =>
    Measurable.of_eval fun k => measurable_pi_apply _
  let q : CausalKernelSeq 𝒳 𝒴 n := fun i =>
    (condDistrib (fun y : PrefixSpace 𝒴 n => y i) (π i) ν).comap Prod.fst measurable_fst
  have hq : ∀ i, IsMarkovKernel (q i) := fun i => by
    dsimp only [q]; infer_instance
  have haux : ∀ (m : ℕ) (hm : m ≤ n) (x : PrefixSpace 𝒳 m),
      causalConvolveAux q m hm x = ν.map (prefixTrunc hm) := by
    intro m
    induction m with
    | zero =>
      intro hm x
      rw [causalConvolveAux_zero]
      let f0 : 𝒴 0 → PrefixSpace 𝒴 0 := fun y₀ k => (Fin.eq_zero k) ▸ y₀
      have hf0 : Measurable f0 := by
        refine Measurable.of_eval fun k => ?_
        rcases Fin.eq_zero k with rfl
        exact measurable_id
      rw [Kernel.map_apply _ hf0, Kernel.comap_apply]
      dsimp only [q]
      rw [Kernel.comap_apply]
      let u₀ : PastSpace 𝒴 0 := fun k => Fin.elim0 k
      let idx0 : Fin (n + 1) := ⟨0, Nat.lt_succ_of_le hm⟩
      have hcd : condDistrib (fun y : PrefixSpace 𝒴 n => y idx0)
          (π idx0) ν (fun k => Fin.elim0 k) =
          ν.map (fun y => y idx0) := by
        have hcomp := (compProd_map_condDistrib (μ := ν)
          (X := π idx0) (Y := fun y : PrefixSpace 𝒴 n => y idx0)
          (hπ_meas idx0).aemeasurable
          (measurable_pi_apply idx0).aemeasurable).symm
        have hfst : ν.map (π idx0) = Measure.dirac u₀ := by
          refine Measure.ext fun s hs => ?_
          rw [Measure.map_apply (hπ_meas _) hs, Measure.dirac_apply' _ hs]
          have hsub : ∀ p : PastSpace 𝒴 0, p = u₀ := fun p => funext fun k => Fin.elim0 k
          by_cases hu : u₀ ∈ s
          · rw [Set.indicator_of_mem hu, Pi.one_apply,
              show (π idx0) ⁻¹' s = Set.univ from
                Set.eq_univ_iff_forall.mpr fun y => by simpa [hsub _],
              measure_univ]
          · rw [Set.indicator_of_notMem hu,
              show (π idx0) ⁻¹' s = ∅ from
                Set.eq_empty_iff_forall_notMem.mpr fun y hy => hu (by simpa [hsub _] using hy),
              measure_empty]
        rw [hfst] at hcomp
        have hsnd : (ν.map (fun y => (π idx0 y, y idx0))).snd =
            ν.map (fun y => y idx0) := by
          rw [Measure.snd, Measure.map_map measurable_snd
            ((hπ_meas idx0).prodMk (measurable_pi_apply idx0))]; rfl
        have hsub : (fun k : Fin 0 => Fin.elim0 k) = u₀ := funext fun k => Fin.elim0 k
        rw [hsub]
        calc condDistrib (fun y : PrefixSpace 𝒴 n => y idx0) (π idx0) ν u₀
            = ((condDistrib (fun y : PrefixSpace 𝒴 n => y idx0) (π idx0) ν) ∘ₘ
                Measure.dirac u₀) := by
                  ext s hs
                  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac]
          _ = (Measure.dirac u₀ ⊗ₘ
                condDistrib (fun y : PrefixSpace 𝒴 n => y idx0) (π idx0) ν).snd :=
                  (Measure.snd_compProd _ _).symm
          _ = (ν.map (fun y => (π idx0 y, y idx0))).snd := by rw [← hcomp]
          _ = ν.map (fun y => y idx0) := hsnd
      have hfun_eq : (fun k : Fin 0 => Fin.elim0 k) = u₀ := funext fun k => Fin.elim0 k
      rw [hfun_eq, hcd, Measure.map_map hf0 (measurable_pi_apply idx0)]
      congr 1
      ext y k
      rcases Fin.eq_zero k with rfl
      simp [f0, prefixTrunc_apply, idx0]
      rfl
    | succ m ih =>
      intro hm x
      rw [causalConvolveAux_succ, Kernel.map_apply _ measurable_snocPrefix]
      let prevK : Kernel (PrefixSpace 𝒳 (m + 1)) (PrefixSpace 𝒴 m) :=
        (causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
          (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev
      let stepK : Kernel (PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m) (𝒴 (m + 1)) :=
        (q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
          (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) measurable_swap
      have hprev : prevK x = ν.map (prefixTrunc (Nat.le_of_succ_le hm)) := by
        dsimp only [prevK]
        rw [Kernel.comap_apply]
        exact ih (Nat.le_of_succ_le hm) (prefixPrev x)
      have hπ_eq : π ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          prefixTrunc (Nat.le_of_succ_le hm) := by
        ext y k; rw [prefixTrunc_apply]
      have hstep : ∀ p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m,
          stepK p = condDistrib (fun y : PrefixSpace 𝒴 n => y ⟨m + 1, Nat.lt_succ_of_le hm⟩)
            (prefixTrunc (Nat.le_of_succ_le hm)) ν p.2 := fun p => by
        dsimp only [stepK, q]
        rw [Kernel.comap_apply, Kernel.comap_apply]
        dsimp only
        rw [hπ_eq]
      have hcomp_eq : (prevK ⊗ₖ stepK) x =
          (ν.map (prefixTrunc (Nat.le_of_succ_le hm))) ⊗ₘ
            condDistrib (fun y : PrefixSpace 𝒴 n => y ⟨m + 1, Nat.lt_succ_of_le hm⟩)
              (prefixTrunc (Nat.le_of_succ_le hm)) ν := by
        ext s hs
        rw [Kernel.compProd_apply hs, Measure.compProd_apply hs, hprev]
        refine lintegral_congr fun y' => ?_
        rw [hstep (x, y')]
      have hcd_m := compProd_map_condDistrib (μ := ν)
        (X := prefixTrunc (Nat.le_of_succ_le hm))
        (Y := fun y : PrefixSpace 𝒴 n => y ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        (measurable_prefixTrunc (Nat.le_of_succ_le hm)).aemeasurable
        (measurable_pi_apply _).aemeasurable
      rw [hcomp_eq, hcd_m, Measure.map_map measurable_snocPrefix
          ((measurable_prefixTrunc (Nat.le_of_succ_le hm)).prodMk (measurable_pi_apply _))]
      congr 1
      ext y k
      refine Fin.lastCases ?_ ?_ k
      · simp [snocPrefix_apply_last, prefixTrunc_apply]
      · intro j
        simp [snocPrefix_apply_castSucc, prefixTrunc_apply]
  refine ⟨q, hq, fun x => ?_⟩
  rw [causalConvolve_def, haux n le_rfl x]
  have hid : prefixTrunc (𝒳 := 𝒴) (le_refl n) = id := by
    ext y k; simp [prefixTrunc_apply]
  rw [hid, Measure.map_id]

omit [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)] [∀ t, BorelSpace (𝒳 t)] in
/-- **Lemma 3.1(1) (fiber compactness)**: Since $\mathcal{Y}_{0,n}$ is compact Polish, the family
of fiber conditional probability measures $\{\overrightarrow{q}_{0,n}(\cdot; x^n) :
\overrightarrow{q}_{0,n} \in \overrightarrow{\mathcal{Q}},\, x^n \in \mathcal{X}_{0,n}\}$ is
weakly compact in `ProbabilityMeasure (PrefixSpace 𝒴 n)`. -/
theorem isCompact_causalJointMeasures_fiber (n : ℕ) :
    IsCompact
      {ν : ProbabilityMeasure (PrefixSpace 𝒴 n) |
        ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n, ∃ x : PrefixSpace 𝒳 n,
          (ν : Measure (PrefixSpace 𝒴 n)) = κ x} := by
  have h_eq :
      {ν : ProbabilityMeasure (PrefixSpace 𝒴 n) |
        ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n, ∃ x : PrefixSpace 𝒳 n,
          (ν : Measure (PrefixSpace 𝒴 n)) = κ x} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro ν
    obtain ⟨q, hq, hconv⟩ :=
      exists_causalKernelSeq_causalConvolve_eq (𝒳 := 𝒳) (ν : Measure (PrefixSpace 𝒴 n))
    let x₀ : PrefixSpace 𝒳 n := fun t => Classical.arbitrary (𝒳 t.val)
    exact ⟨causalConvolve q, causalConvolve_mem_causalChannelSet q, x₀, (hconv x₀).symm⟩
  rw [h_eq]
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (PrefixSpace 𝒴 n)) : Measure (PrefixSpace 𝒴 n)) |
        ν ∈ (Set.univ : Set (ProbabilityMeasure (PrefixSpace 𝒴 n)))} :=
    IsTightMeasureSet.of_compactSpace
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  rwa [closure_univ] at hcomp

/-- **Lemma 3.1(2)**: When $\mathcal{Y}_t$ are compact Polish spaces,
$\mathcal{X}_t$ are Polish spaces, $\rho_i$ are nonnegative and jointly measurable, and
$d_{0,n}(x^n, \cdot)$ is continuous on $\mathcal{Y}_{0,n}$ for each $x^n$, the distortion-feasible
causal joint-measure family is weakly closed in
`ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)`. -/
theorem isClosed_feasibleJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    (D : ℝ) :
    IsClosed (feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D) := by
  rcases lt_or_ge D 0 with hD_neg | hD_nonneg
  · rw [feasibleJointMeasures_eq_empty_of_lt_zero μ ρ D hρ_nonneg hD_neg]
    exact isClosed_empty
  have hd_meas :
      Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => (∑ i : Fin (n + 1), Function.uncurry (ρ i)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
            prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) / (n + 1 : ℝ) := by
      ext z; rw [avgDistortion_def, totalDistortion_def]; rfl
    rw [hfn]
    refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
    exact (hρ_meas i).comp (((measurable_prefixTrunc _).comp measurable_fst).prodMk
      ((measurable_prefixTrunc _).comp measurable_snd))
  have hd_nonneg : ∀ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, 0 ≤ avgDistortion ρ z.1 z.2 :=
    fun z => by
      rw [avgDistortion_def, totalDistortion_def]
      exact div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  let dMap : PrefixSpace 𝒳 n → C(PrefixSpace 𝒴 n, ℝ) := fun x =>
    ⟨avgDistortion ρ x, hd_cont x⟩
  have hdMap_meas : Measurable dMap := by
    rw [ContinuousMap.measurable_iff_eval]
    intro y
    exact hd_meas.comp (measurable_id.prodMk measurable_const)
  let Φ : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n → C(PrefixSpace 𝒴 n, ℝ) × PrefixSpace 𝒴 n :=
    fun z => (dMap z.1, z.2)
  let h : C(PrefixSpace 𝒴 n, ℝ) × PrefixSpace 𝒴 n → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (p.1 p.2)
  have hh_lsc : LowerSemicontinuous h :=
    (ENNReal.continuous_ofReal.comp (continuous_fst.eval continuous_snd)).lowerSemicontinuous
  let : MetricSpace (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
    TopologicalSpace.metrizableSpaceMetric (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)
  have : μ.WeaklyRegular :=
    MeasureTheory.Measure.InnerRegularWRT.weaklyRegular_of_finite μ
      ((MeasureTheory.innerRegularWRT_isCompact_isClosed_isOpen μ).mono
        (fun _ => id) (fun _ hs => hs.2))
  have hlsc : LowerSemicontinuousOn
      (fun P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) =>
        ∫⁻ z, h (Φ z) ∂(P : Measure _))
      (fixedSourceMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) := by
    refine TauCeti.lowerSemicontinuousOn_lintegral_comp
      (Ω := PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)
      (W := C(PrefixSpace 𝒴 n, ℝ) × PrefixSpace 𝒴 n) hh_lsc fun ε hε => ?_
    obtain ⟨CX, -, hCX_closed, hCX_lt, hCX_cont⟩ :=
      hdMap_meas.exists_isClosed_measure_sdiff_lt_continuousOn MeasurableSet.univ
        (measure_ne_top μ Set.univ) hε
    refine ⟨CX ×ˢ (Set.univ : Set (PrefixSpace 𝒴 n)), hCX_closed.prod isClosed_univ, ?_,
        fun P hP => ?_⟩
    · exact (hCX_cont.comp continuousOn_fst
        (fun _ (hz : _ ∈ CX ×ˢ (Set.univ : Set (PrefixSpace 𝒴 n))) => hz.1)).prodMk
        continuousOn_snd
    · have hP_fst : (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ := hP
      have hcompl : (CX ×ˢ (Set.univ : Set (PrefixSpace 𝒴 n)))ᶜ =
          Prod.fst ⁻¹' (Set.univ \ CX) := by
        ext ⟨x, y⟩; simp
      rw [hcompl, ← Measure.fst_apply (MeasurableSet.univ.diff hCX_closed.measurableSet), hP_fst]
      exact hCX_lt.le
  let L : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) → ℝ≥0∞ :=
    fun P => ∫⁻ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
      ENNReal.ofReal (avgDistortion ρ z.1 z.2)
      ∂(P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
  have hlsc_c : LowerSemicontinuousOn L (causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ) := by
    refine hlsc.mono fun P hP => ?_
    rcases (mem_causalJointMeasures_iff).mp hP with ⟨κ, hκ, hPeq⟩
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ
    change (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)).fst = μ
    rw [hPeq, jointMeasure_fst]
  have hset_eq : feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D =
      causalJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ∩
        L ⁻¹' Set.Iic (ENNReal.ofReal D) := by
    ext P
    simp only [mem_feasibleJointMeasures_iff, mem_causalJointMeasures_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_Iic, L]
    constructor
    · rintro ⟨κ, hκ, hPeq⟩
      rw [mem_feasibleCausalKernels_iff] at hκ
      refine ⟨⟨κ, hκ.1, hPeq⟩, ?_⟩
      rw [hPeq, ← ofReal_integral_eq_lintegral_ofReal hκ.2.1 (Eventually.of_forall hd_nonneg),
        ← expectedDistortion_def]
      exact ENNReal.ofReal_le_ofReal hκ.2.2
    · rintro ⟨⟨κ, hκ_chan, hPeq⟩, hL_le⟩
      have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ_chan
      have hne_top : ∫⁻ z, ENNReal.ofReal (avgDistortion ρ z.1 z.2) ∂(jointMeasure μ κ) ≠ ∞ :=
        by rw [← hPeq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
      have hint : Integrable (fun z => avgDistortion ρ z.1 z.2) (jointMeasure μ κ) :=
        (lintegral_ofReal_ne_top_iff_integrable hd_meas.aestronglyMeasurable
          (Eventually.of_forall hd_nonneg)).mp hne_top
      have hexp_le : expectedDistortion μ κ ρ ≤ D := by
        rw [expectedDistortion_def, ← ENNReal.ofReal_le_ofReal_iff hD_nonneg,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hd_nonneg), ← hPeq]
        exact hL_le
      exact ⟨κ, (mem_feasibleCausalKernels_iff).mpr ⟨hκ_chan, hint, hexp_le⟩, hPeq⟩
  rw [hset_eq]
  obtain ⟨v, hv_closed, hv_eq⟩ :=
    lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc_c (ENNReal.ofReal D)
  rw [hv_eq]
  exact (isClosed_causalJointMeasures μ).inter hv_closed

/-- **Lemma 3.1(2)** (`\label{weak_compactness}`, compactness): Under the hypotheses of
`isClosed_feasibleJointMeasures`, the distortion-feasible causal joint-measure family is weakly
compact. -/
theorem isCompact_feasibleJointMeasures {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    (D : ℝ) :
    IsCompact (feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D) :=
  (isCompact_causalJointMeasures μ).of_isClosed_subset
    (isClosed_feasibleJointMeasures μ ρ hρ_meas hρ_nonneg hd_cont D)
    (feasibleJointMeasures_subset_causalJointMeasures μ ρ D)

/-- **Theorem 3.2**: When $\mathcal{Y}_t$ are compact Polish spaces,
$\mathcal{X}_t$ are Polish spaces, $\rho_i$ are nonnegative and jointly measurable,
$d_{0,n}(x^n, \cdot)$ is continuous on $\mathcal{Y}_{0,n}$, and $\overrightarrow{Q}_{0,n}(D)$
is nonempty, the finite-horizon causal information rate-distortion infimum $R_{0,n}^c(D)$ is
attained by a feasible causal channel $\kappa^* \in \overrightarrow{Q}_{0,n}(D)$. -/
theorem exists_optimal_causalKernel {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    (D : ℝ) (hne : (feasibleCausalKernels μ ρ D).Nonempty) :
    ∃ κ ∈ feasibleCausalKernels μ ρ D,
      causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) = causalInfoRateDistortion μ ρ D := by
  let S := feasibleJointMeasures (𝒳 := 𝒳) (𝒴 := 𝒴) μ ρ D
  have hS_ne : S.Nonempty := (feasibleJointMeasures_nonempty_iff μ ρ D).mpr hne
  have hS_comp : IsCompact S :=
    isCompact_feasibleJointMeasures μ ρ hρ_meas hρ_nonneg hd_cont D
  let g : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) →
      ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) ×
        ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
    fun P => (P, μ.toProbabilityMeasure.prod (P.map Prod.snd))
  have hg_cont : Continuous g :=
    continuous_id.prodMk (ProbabilityMeasure.continuous_prod.comp
      (continuous_const.prodMk (ProbabilityMeasure.continuous_map continuous_snd)))
  let G : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) → ℝ≥0∞ :=
    fun P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) =>
      klDiv (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
        ((μ.toProbabilityMeasure.prod (P.map Prod.snd) :
          ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) :
          Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n))
  have hG_lsc : LowerSemicontinuous G :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp hg_cont
  obtain ⟨P_min, hP_mem, hP_isMin⟩ :=
    (hG_lsc.lowerSemicontinuousOn S).exists_isMinOn hS_ne hS_comp
  have hG_eq : ∀ {P : ProbabilityMeasure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)}
      {κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)},
      κ ∈ feasibleCausalKernels μ ρ D → (P : Measure _) = jointMeasure μ κ →
      G P = causalMutualInfo μ κ := by
    intro P κ hκ hPeq
    have : IsMarkovKernel κ :=
      isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
    dsimp only [G]
    rw [causalMutualInfo_def, productMeasure_def, hPeq]
    congr 1
    rw [ProbabilityMeasure.toMeasure_prod, Measure.coe_toProbabilityMeasure,
      ProbabilityMeasure.toMeasure_map, hPeq]
    change μ.prod (jointMeasure μ κ).snd = μ.prod (marginalMeasure μ κ)
    rw [jointMeasure_snd]
  rcases (mem_feasibleJointMeasures_iff).mp hP_mem with ⟨κ_star, hκ_star, hP_eq⟩
  refine ⟨κ_star, hκ_star, le_antisymm ?_ ?_⟩
  · rw [causalInfoRateDistortion_def]
    refine le_iInf fun κ => le_iInf fun hκ => ?_
    have : IsMarkovKernel κ :=
      isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
    have hPκ_mem : (jointMeasure μ κ).toProbabilityMeasure ∈ S :=
      toProbabilityMeasure_jointMeasure_mem_feasibleJointMeasures μ hκ
    rw [← hG_eq hκ_star hP_eq,
      ← hG_eq hκ (Measure.coe_toProbabilityMeasure (jointMeasure μ κ))]
    exact ENNReal.div_le_div_right (hP_isMin hPκ_mem) (n + 1 : ℝ≥0∞)
  · rw [causalInfoRateDistortion_def]
    exact iInf_le_of_le κ_star (iInf_le_of_le hκ_star le_rfl)

/-- **Theorem 3.2 (causal kernel sequence form)**: Under the hypotheses of
`exists_optimal_causalKernel`, there exists a Markov causal kernel sequence
`q* : CausalKernelSeq 𝒳 𝒴 n` whose convolution `causalConvolve q*` belongs to
$\overrightarrow{Q}_{0,n}(D)$ and attains $R_{0,n}^c(D)$. -/
theorem exists_optimal_causalKernelSeq {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    (D : ℝ) (hne : (feasibleCausalKernels μ ρ D).Nonempty) :
    ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
      causalConvolve q ∈ feasibleCausalKernels μ ρ D ∧
      causalMutualInfo μ (causalConvolve q) / (n + 1 : ℝ≥0∞) =
        causalInfoRateDistortion μ ρ D := by
  obtain ⟨κ, hκ, hopt⟩ :=
    exists_optimal_causalKernel μ ρ hρ_meas hρ_nonneg hd_cont D hne
  obtain ⟨q, hq, rfl⟩ := (mem_causalChannelSet_iff).mp ((mem_feasibleCausalKernels_iff).mp hκ).1
  exact ⟨q, hq, hκ, hopt⟩

end WeakCompactness

end Papers.arxiv_1202_0895

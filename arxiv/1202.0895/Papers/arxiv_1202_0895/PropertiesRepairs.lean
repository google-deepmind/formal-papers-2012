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

public import Papers.arxiv_1202_0895.BellmanRecursion
public import Papers.arxiv_1202_0895.Existence
public import Papers.arxiv_1202_0895.Properties

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Theorem 4.4 Extensions, Compact-Continuous Repair, and Unbounded Counterexample

This module completes the formalization of Theorem 4.4 (`\label{prop1}`, Section 4.2) of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

1. **Theorem 4.4(2) for general (possibly correlated) output marginals**:
   - `causalPastExpectedDistortion`,
     `causalInfoRateDistortion_eq_zero_of_ge_causalPastExpectedDistortion`,
     and `antitoneOn_causalInfoRateDistortion_Icc_causalPast` for arbitrary causal past-kernel
     families $\nu_i(dy_i; y^{i-1})$ over `[MeasurableSpace]`.
   - `marginalProdExpectedDistortion`,
     `causalInfoRateDistortion_eq_zero_of_ge_marginalProdExpectedDistortion`, and
     `antitoneOn_causalInfoRateDistortion_Icc_marginalProd` for arbitrary probability measures
     $\nu_{0,n} \in \mathcal{M}_1(\mathcal{Y}_{0,n})$ via
     `exists_causalKernelSeq_causalConvolve_eq`.
2. **Section 3 repair of Theorem 4.4(3) without uniform distortion boundedness**:
   `causalInfoRateDistortion_pos_of_compact_continuous` establishes $R_{0,n}^c(D) > 0$ for
   $D < D_{\max}$ under compact Polish $\mathcal{Y}_t$, Polish $\mathcal{X}_t$, and continuous
   $d_{0,n}(x^n, \cdot)$ without assuming $\rho_i \le K$.
3. **Counterexample to unguarded Theorem 4.4(3) under Section 2 assumptions**:
   `exists_unbounded_distortion_zero_rate_witness` and
   `causalInfoRateDistortion_pos_of_lt_min_unbounded_false` construct a Polish-alphabet
   ($\mathcal{X}_t = \mathcal{Y}_t = \mathbb{N}$), nonnegative integrable-distortion witness where
   $D_{\max} = 1$ is attained everywhere while $R_{0,0}^c(D) = 0$ for every $D > 0$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section GeneralOutputMarginalTheorem4_4_2

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private lemma integrable_finset_sum_repairs {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (∑ i ∈ s, f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_repairs {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i) x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.sum_apply, integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_repairs s fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    congr 1
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma prod_map_prefixTrunc_repairs {n m : ℕ} (hm : m ≤ n)
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (η : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure η] :
    (μ.prod η).map (Prod.map (prefixTrunc (𝒳 := 𝒳) hm) (prefixTrunc (𝒳 := 𝒴) hm)) =
      (μ.map (prefixTrunc hm)).prod (η.map (prefixTrunc hm)) := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply ((measurable_prefixTrunc hm).prodMap (measurable_prefixTrunc hm))
      (hs.prod ht),
    Measure.prod_prod, Measure.map_apply (measurable_prefixTrunc hm) hs,
    Measure.map_apply (measurable_prefixTrunc hm) ht]
  have hpre :
      (Prod.map (prefixTrunc (𝒳 := 𝒳) hm) (prefixTrunc (𝒳 := 𝒴) hm)) ⁻¹' (s ×ˢ t) =
        (prefixTrunc hm ⁻¹' s) ×ˢ (prefixTrunc hm ⁻¹' t) := by
    ext ⟨x, y⟩
    simp
  rw [hpre, Measure.prod_prod]

/-- Expected normalized distortion under the product measure $\mu_{0,n} \times \nu_0$ for an
arbitrary marginal probability measure $\nu_0 \in \mathcal{M}_1(\mathcal{Y}_{0,n})$. -/
noncomputable def marginalProdExpectedDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν₀ : Measure (PrefixSpace 𝒴 n)) (ρ : DistortionSeq 𝒳 𝒴 n) : ℝ :=
  (∑ i : Fin (n + 1),
    ∫ z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val, ρ i z.1 z.2
      ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        (ν₀.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) / (n + 1 : ℝ)

theorem marginalProdExpectedDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν₀ : Measure (PrefixSpace 𝒴 n)) (ρ : DistortionSeq 𝒳 𝒴 n) :
    marginalProdExpectedDistortion μ ν₀ ρ =
      (∑ i : Fin (n + 1),
        ∫ z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val, ρ i z.1 z.2
          ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
            (ν₀.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) / (n + 1 : ℝ) := by
  unfold marginalProdExpectedDistortion
  rfl

/-- Expected normalized distortion under the product measure $\mu_{0,n} \times P_\nu$ induced by a
causal reference kernel sequence $\nu_i(dy_i; y^{i-1})$. -/
noncomputable def causalPastExpectedDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (ρ : DistortionSeq 𝒳 𝒴 n) : ℝ :=
  marginalProdExpectedDistortion μ (causalPastMeasure ν) ρ

theorem causalPastExpectedDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    causalPastExpectedDistortion μ ν ρ =
      marginalProdExpectedDistortion μ (causalPastMeasure ν) ρ := by
  unfold causalPastExpectedDistortion
  rfl

private lemma expectedDistortion_eq_marginalProdExpectedDistortion_of_joint {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (η : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure η]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hjoint : jointMeasure μ κ = μ.prod η)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        (η.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) :
    Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
      (jointMeasure μ κ) ∧
    expectedDistortion μ κ ρ = marginalProdExpectedDistortion μ η ρ := by
  have hstep_int : ∀ i : Fin (n + 1),
      Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2))
        (jointMeasure μ κ) := by
    intro i
    rw [hjoint]
    have hmap := prod_map_prefixTrunc_repairs (Nat.le_of_lt_succ i.isLt) μ η
    have hi := hρ i
    rw [← hmap] at hi
    exact hi.comp_measurable
      ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMap
        (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)))
  have htot_int : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      totalDistortion ρ z.1 z.2) (jointMeasure μ κ) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => totalDistortion ρ z.1 z.2) =
        ∑ i : Fin (n + 1), fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) := by
      ext z
      rw [totalDistortion_def, Finset.sum_apply]
    rw [hfn]
    exact integrable_finset_sum_repairs Finset.univ fun i _ => hstep_int i
  have havg_int : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      avgDistortion ρ z.1 z.2) (jointMeasure μ κ) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => totalDistortion ρ z.1 z.2 / (n + 1 : ℝ) := by
      ext z
      rw [avgDistortion_def]
    rw [hfn]
    exact htot_int.div_const (n + 1 : ℝ)
  refine ⟨havg_int, ?_⟩
  rw [expectedDistortion_def, marginalProdExpectedDistortion_def]
  have havg_eq :
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2
        ∂(jointMeasure μ κ)) =
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, totalDistortion ρ z.1 z.2
        ∂(jointMeasure μ κ)) / (n + 1 : ℝ) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => totalDistortion ρ z.1 z.2 / (n + 1 : ℝ) := by
      ext z
      rw [avgDistortion_def]
    rw [hfn, integral_div]
  rw [havg_eq]
  congr 1
  have htot_eq :
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, totalDistortion ρ z.1 z.2
        ∂(jointMeasure μ κ)) =
      ∑ i : Fin (n + 1),
        ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)
          ∂(jointMeasure μ κ) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => totalDistortion ρ z.1 z.2) =
        ∑ i : Fin (n + 1), fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) := by
      ext z
      rw [totalDistortion_def, Finset.sum_apply]
    rw [hfn, integral_finset_sum_repairs Finset.univ fun i _ => hstep_int i]
  rw [htot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod_eq := prod_map_prefixTrunc_repairs (Nat.le_of_lt_succ i.isLt) μ η
  have hmeas_i : AEStronglyMeasurable
      (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val => ρ i z.1 z.2)
      ((μ.prod η).map (Prod.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))
        (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) := by
    rw [hprod_eq]
    exact (hρ i).aestronglyMeasurable
  rw [hjoint, ← hprod_eq,
    integral_map
      ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMap
        (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt))).aemeasurable
      hmeas_i]
  rfl

/-- Causal mutual information vanishes for any source-independent causal reference kernel sequence
`pastCausalKernelSeq ν`. -/
theorem causalMutualInfo_causalConvolve_pastCausalKernelSeq {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    causalMutualInfo μ (causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν)) = 0 := by
  have : IsProbabilityMeasure (causalPastMeasure ν) :=
    instIsProbabilityMeasure_causalPastMeasure ν
  have hjoint := jointMeasure_pastCausalKernelSeq μ ν
  have hmarg :
      marginalMeasure μ (causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν)) =
        causalPastMeasure ν := by
    rw [← jointMeasure_snd μ (causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν)), hjoint,
      Measure.snd_prod]
  rw [causalMutualInfo_def, hjoint, productMeasure_def, hmarg]
  exact InformationTheory.klDiv_self _

/-- **Theorem 4.4(2b, causal output law)**: For any source-independent Markov
reference kernel family $\nu_i(dy_i; y^{i-1})$ and $D \ge \frac{1}{n+1}\sum_{i=0}^n
\mathbb{E}_{\pi_i}[\rho_i]$ (with $\rho_i \in L^1(\pi_i)$), we have $R_{0,n}^c(D) = 0$. -/
theorem causalInfoRateDistortion_eq_zero_of_ge_causalPastExpectedDistortion {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((causalPastMeasure ν).map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))))
    {D : ℝ} (hD : causalPastExpectedDistortion μ ν ρ ≤ D) :
    causalInfoRateDistortion μ ρ D = 0 := by
  have : IsProbabilityMeasure (causalPastMeasure ν) :=
    instIsProbabilityMeasure_causalPastMeasure ν
  rcases expectedDistortion_eq_marginalProdExpectedDistortion_of_joint
      μ (causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν)) (causalPastMeasure ν) ρ
      (jointMeasure_pastCausalKernelSeq μ ν) hρ with ⟨hint, hexp⟩
  have hfeas : causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν) ∈
      feasibleCausalKernels μ ρ D := by
    rw [mem_feasibleCausalKernels_iff]
    exact ⟨causalConvolve_mem_causalChannelSet _, hint,
      hexp.le.trans (causalPastExpectedDistortion_def μ ν ρ ▸ hD)⟩
  rw [← nonpos_iff_eq_zero, causalInfoRateDistortion_def]
  calc
    (⨅ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ / (n + 1 : ℝ≥0∞))
      ≤ causalMutualInfo μ (causalConvolve (pastCausalKernelSeq ν)) / (n + 1 : ℝ≥0∞) :=
        iInf_le_of_le (causalConvolve (pastCausalKernelSeq ν)) (iInf_le_of_le hfeas le_rfl)
    _ = 0 := by
        rw [causalMutualInfo_causalConvolve_pastCausalKernelSeq, ENNReal.zero_div]

/-- **Theorem 4.4(2a, causal output law)**: Evaluation at exact threshold
$D = \frac{1}{n+1}\sum_{i=0}^n \mathbb{E}_{\pi_i}[\rho_i]$. -/
theorem causalInfoRateDistortion_eq_zero_of_causalPastExpectedDistortion {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((causalPastMeasure ν).map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) :
    causalInfoRateDistortion μ ρ (causalPastExpectedDistortion μ ν ρ) = 0 :=
  causalInfoRateDistortion_eq_zero_of_ge_causalPastExpectedDistortion μ ν ρ hρ le_rfl

/-- **Theorem 4.4(2b, causal output law)**: Antitonicity on $[0, D_{\max}]$
for an arbitrary causal reference kernel sequence. -/
theorem antitoneOn_causalInfoRateDistortion_Icc_causalPast {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n))
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    AntitoneOn (causalInfoRateDistortion μ ρ)
      (Set.Icc 0 (causalPastExpectedDistortion μ ν ρ)) :=
  (causalInfoRateDistortion_antitone μ ρ).antitoneOn _

/-- **Theorem 4.4(2b, arbitrary marginal $\nu_{0,n}$)**: For any general
(possibly correlated) output probability measure $\nu_{0,n} \in \mathcal{M}_1(\mathcal{Y}_{0,n})$
on standard Borel nonempty alphabets with $\rho_i \in L^1(\pi_i)$ and
$D \ge \frac{1}{n+1}\sum_{i=0}^n \mathbb{E}_{\pi_i}[\rho_i]$, we have $R_{0,n}^c(D) = 0$. -/
theorem causalInfoRateDistortion_eq_zero_of_ge_marginalProdExpectedDistortion
    [∀ t, StandardBorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν₀ : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure ν₀]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        (ν₀.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))))
    {D : ℝ} (hD : marginalProdExpectedDistortion μ ν₀ ρ ≤ D) :
    causalInfoRateDistortion μ ρ D = 0 := by
  obtain ⟨q, hq, hconv⟩ := exists_causalKernelSeq_causalConvolve_eq (𝒳 := 𝒳) ν₀
  have hconst : causalConvolve q = Kernel.const (PrefixSpace 𝒳 n) ν₀ := by
    ext x s hs
    rw [hconv x, Kernel.const_apply]
  have hjoint : jointMeasure μ (causalConvolve q) = μ.prod ν₀ := by
    rw [jointMeasure_def, hconst, Measure.compProd_const]
  have hmarg : marginalMeasure μ (causalConvolve q) = ν₀ := by
    rw [← jointMeasure_snd μ (causalConvolve q), hjoint, Measure.snd_prod]
  have hmi : causalMutualInfo μ (causalConvolve q) = 0 := by
    rw [causalMutualInfo_def, hjoint, productMeasure_def, hmarg]
    exact InformationTheory.klDiv_self _
  rcases expectedDistortion_eq_marginalProdExpectedDistortion_of_joint
      μ (causalConvolve q) ν₀ ρ hjoint hρ with ⟨hint, hexp⟩
  have hfeas : causalConvolve q ∈ feasibleCausalKernels μ ρ D := by
    rw [mem_feasibleCausalKernels_iff]
    exact ⟨causalConvolve_mem_causalChannelSet q, hint, hexp.le.trans hD⟩
  rw [← nonpos_iff_eq_zero, causalInfoRateDistortion_def]
  calc
    (⨅ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ / (n + 1 : ℝ≥0∞))
      ≤ causalMutualInfo μ (causalConvolve q) / (n + 1 : ℝ≥0∞) :=
        iInf_le_of_le (causalConvolve q) (iInf_le_of_le hfeas le_rfl)
    _ = 0 := by rw [hmi, ENNReal.zero_div]

/-- **Theorem 4.4(2a, arbitrary marginal $\nu_{0,n}$)**: Exact threshold
evaluation $R_{0,n}^c(\frac{1}{n+1}\sum_{i=0}^n \mathbb{E}_{\pi_i}[\rho_i]) = 0$. -/
theorem causalInfoRateDistortion_eq_zero_of_marginalProdExpectedDistortion
    [∀ t, StandardBorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν₀ : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure ν₀]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        (ν₀.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) :
    causalInfoRateDistortion μ ρ (marginalProdExpectedDistortion μ ν₀ ρ) = 0 :=
  causalInfoRateDistortion_eq_zero_of_ge_marginalProdExpectedDistortion μ ν₀ ρ hρ le_rfl

/-- **Theorem 4.4(2b, arbitrary marginal $\nu_{0,n}$)**: Antitonicity on
$[0, D_{\max}]$ for an arbitrary output probability measure $\nu_{0,n}$. -/
theorem antitoneOn_causalInfoRateDistortion_Icc_marginalProd {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) (ν₀ : Measure (PrefixSpace 𝒴 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    AntitoneOn (causalInfoRateDistortion μ ρ)
      (Set.Icc 0 (marginalProdExpectedDistortion μ ν₀ ρ)) :=
  (causalInfoRateDistortion_antitone μ ρ).antitoneOn _

end GeneralOutputMarginalTheorem4_4_2

section CompactContinuousTheorem4_4_3

variable {𝒳 𝒴 : ℕ → Type*}
  [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)]
  [∀ t, MeasurableSpace (𝒳 t)] [∀ t, BorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
  [∀ t, TopologicalSpace (𝒴 t)] [∀ t, PolishSpace (𝒴 t)] [∀ t, CompactSpace (𝒴 t)]
  [∀ t, MeasurableSpace (𝒴 t)] [∀ t, BorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)]

/-- **Theorem 4.4(3b, Section 3 repair)**: Under Section 3's hypotheses
(Polish $\mathcal{X}_t$, compact Polish $\mathcal{Y}_t$, measurable nonnegative $\rho_i$, and
continuous $d_{0,n}(x^n, \cdot)$), $R_{0,n}^c(D) > 0$ holds for every $D < D_{\max}$ **without**
any uniform boundedness assumption $\rho_i \le K$. Here `hmin` is guarded by integrability of the
slice distortion at $y$. -/
theorem causalInfoRateDistortion_pos_of_compact_continuous {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    {D_max D : ℝ}
    (hmin : ∀ y : PrefixSpace 𝒴 n,
      (∀ i : Fin (n + 1),
        Integrable (fun x : PrefixSpace 𝒳 i.val =>
          ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
          (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) →
      D_max ≤ detExpectedDistortion μ ρ y)
    (hD : D < D_max) :
    0 < causalInfoRateDistortion μ ρ D := by
  by_cases hne : (feasibleCausalKernels μ ρ D).Nonempty
  · obtain ⟨κ, hκ, hopt⟩ :=
      exists_optimal_causalKernel μ ρ hρ_meas hρ_nonneg hd_cont D hne
    by_contra hnot
    have hzero : causalInfoRateDistortion μ ρ D = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    rw [hzero, ENNReal.div_eq_zero_iff] at hopt
    have hmi0 : causalMutualInfo μ κ = 0 := by
      rcases hopt with h0 | htop
      · exact h0
      · exfalso
        exact ENNReal.natCast_ne_top (n + 1) (by simp at htop)
    have hκ_mem := (mem_feasibleCausalKernels_iff).mp hκ
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ_mem.1
    have hjoint : jointMeasure μ κ = productMeasure μ κ :=
      (causalMutualInfo_eq_zero_iff μ κ).mp hmi0
    let ν : Measure (PrefixSpace 𝒴 n) := marginalMeasure μ κ
    have hν_prob : IsProbabilityMeasure ν := by
      dsimp only [ν]
      rw [marginalMeasure_def]
      infer_instance
    have hint_prod : Integrable
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
        (μ.prod ν) := by
      simpa only [hjoint, productMeasure_def, ν] using hκ_mem.2.1
    have hexp_le :
        (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂(μ.prod ν)) ≤ D := by
      have hexp := hκ_mem.2.2
      rw [expectedDistortion_def, hjoint, productMeasure_def] at hexp
      exact hexp
    have hae_int : ∀ᵐ y ∂ν, Integrable (fun x : PrefixSpace 𝒳 n => avgDistortion ρ x y) μ :=
      hint_prod.prod_left_ae
    have hae_ge : ∀ᵐ y ∂ν, D_max ≤ ∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ := by
      filter_upwards [hae_int] with y hy_int
      have hstep_int : ∀ i : Fin (n + 1),
          Integrable (fun x : PrefixSpace 𝒳 n =>
            ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
              (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) μ := by
        intro i
        have hmeas_i : Measurable (fun x : PrefixSpace 𝒳 n =>
            ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
              (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) :=
          (hρ_meas i).comp
            ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMk measurable_const)
        refine (hy_int.const_mul (n + 1 : ℝ)).mono' hmeas_i.aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        have hnonneg_i := hρ_nonneg i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)
        rw [Real.norm_of_nonneg hnonneg_i, avgDistortion_def, totalDistortion_def,
          mul_div_cancel₀ _ (by positivity)]
        exact Finset.single_le_sum (fun j _ => hρ_nonneg j
          (prefixTrunc (Nat.le_of_lt_succ j.isLt) x)
          (prefixTrunc (Nat.le_of_lt_succ j.isLt) y)) (Finset.mem_univ i)
      have hy_slice_int : ∀ i : Fin (n + 1),
          Integrable (fun x : PrefixSpace 𝒳 i.val =>
            ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
            (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) := by
        intro i
        have hmeas_xi : Measurable (fun x : PrefixSpace 𝒳 i.val =>
            ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) :=
          (hρ_meas i).comp (measurable_id.prodMk measurable_const)
        rw [integrable_map_measure hmeas_xi.aestronglyMeasurable
          (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).aemeasurable]
        exact hstep_int i
      have havg_eq_det :
          (∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ) = detExpectedDistortion μ ρ y := by
        have hfn : (fun x : PrefixSpace 𝒳 n => avgDistortion ρ x y) =
            fun x => (∑ i : Fin (n + 1),
              ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
                (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) / (n + 1 : ℝ) := by
          ext x
          rw [avgDistortion_def, totalDistortion_def]
        have hsum_fn :
            (fun x : PrefixSpace 𝒳 n => ∑ i : Fin (n + 1),
              ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
                (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) =
            ∑ i : Fin (n + 1), fun x : PrefixSpace 𝒳 n =>
              ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
                (prefixTrunc (Nat.le_of_lt_succ i.isLt) y) := by
          ext x
          rw [Finset.sum_apply]
        rw [hfn, integral_div, hsum_fn, integral_finset_sum_repairs Finset.univ fun i _ =>
            hstep_int i, detExpectedDistortion_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmeas_xi : Measurable (fun x : PrefixSpace 𝒳 i.val =>
            ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) :=
          (hρ_meas i).comp (measurable_id.prodMk measurable_const)
        rw [integral_map (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).aemeasurable
          hmeas_xi.aestronglyMeasurable]
      rw [havg_eq_det]
      exact hmin y hy_slice_int
    have hint_y : Integrable (fun y : PrefixSpace 𝒴 n =>
        ∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ) ν :=
      hint_prod.integral_prod_right
    have hDmax_le : D_max ≤ D := by
      calc D_max
          = ∫ _y : PrefixSpace 𝒴 n, D_max ∂ν := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ y : PrefixSpace 𝒴 n, (∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ) ∂ν :=
            integral_mono_ae (integrable_const D_max) hint_y hae_ge
        _ = ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂(μ.prod ν) :=
            (integral_prod_symm _ hint_prod).symm
        _ ≤ D := hexp_le
    linarith
  · have hempty : feasibleCausalKernels μ ρ D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [causalInfoRateDistortion_def, hempty]
    simp

/-- **Theorem 4.4(3b, unguarded-hypotheses form)**: Section 3 strict
positivity assuming `D_max ≤ detExpectedDistortion μ ρ y` unconditionally for all $y$. -/
theorem causalInfoRateDistortion_pos_of_compact_continuous_of_forall {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      0 ≤ ρ i x y)
    (hd_cont : ∀ x : PrefixSpace 𝒳 n, Continuous (avgDistortion ρ x))
    {D_max D : ℝ}
    (hmin : ∀ y : PrefixSpace 𝒴 n, D_max ≤ detExpectedDistortion μ ρ y)
    (hD : D < D_max) :
    0 < causalInfoRateDistortion μ ρ D :=
  causalInfoRateDistortion_pos_of_compact_continuous μ ρ hρ_meas hρ_nonneg hd_cont
    (fun y _ => hmin y) hD

end CompactContinuousTheorem4_4_3

section UnboundedTheorem4_4_3Counterexample

private noncomputable def natGeomProb (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private noncomputable def natGeomMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (natGeomProb k) • Measure.dirac k

private lemma natGeomMeasure_singleton (k : ℕ) :
    natGeomMeasure {k} = ENNReal.ofReal (natGeomProb k) := by
  rw [natGeomMeasure, Measure.sum_apply _ (measurableSet_singleton k)]
  have hfn : (fun j : ℕ => (ENNReal.ofReal (natGeomProb j) • Measure.dirac j) {k}) =
      fun j : ℕ => if j = k then ENNReal.ofReal (natGeomProb j) else 0 := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton j)]
    · simp [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k), hjk]
  rw [hfn]
  simp

private lemma isProbabilityMeasure_natGeomMeasure : IsProbabilityMeasure natGeomMeasure := by
  refine ⟨?_⟩
  rw [natGeomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun k : ℕ => (ENNReal.ofReal (natGeomProb k) • Measure.dirac k) Set.univ) =
      fun k : ℕ => (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k := by
    ext k
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one, natGeomProb,
      pow_succ', ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    simp [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by norm_num) (by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h1, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private def toNatPrefix0 (k : ℕ) : PrefixSpace (fun _ : ℕ => ℕ) 0 := fun _ => k

private lemma measurable_toNatPrefix0 : Measurable toNatPrefix0 :=
  Measurable.of_discrete

private noncomputable def natPrefixGeomMeasure : Measure (PrefixSpace (fun _ : ℕ => ℕ) 0) :=
  natGeomMeasure.map toNatPrefix0

private instance instIsProbabilityMeasure_natPrefixGeomMeasure :
    IsProbabilityMeasure natPrefixGeomMeasure := by
  have : IsProbabilityMeasure natGeomMeasure := isProbabilityMeasure_natGeomMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_toNatPrefix0.aemeasurable).mpr
    inferInstance

private lemma natPrefixGeomMeasure_singleton (x : PrefixSpace (fun _ : ℕ => ℕ) 0) :
    natPrefixGeomMeasure {x} = ENNReal.ofReal (natGeomProb (x 0)) := by
  rw [natPrefixGeomMeasure, Measure.map_apply measurable_toNatPrefix0 (measurableSet_singleton x)]
  have hpre : toNatPrefix0 ⁻¹' {x} = {x 0} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h => ?_, fun hk => funext fun i => ?_⟩
    · exact congrFun h 0
    · rcases Fin.eq_zero i with rfl
      exact hk
  rw [hpre, natGeomMeasure_singleton]

private lemma natPrefixGeomMeasure_real_singleton (x : PrefixSpace (fun _ : ℕ => ℕ) 0) :
    natPrefixGeomMeasure.real {x} = natGeomProb (x 0) := by
  rw [Measure.real_def, natPrefixGeomMeasure_singleton, ENNReal.toReal_ofReal (by
    dsimp only [natGeomProb]; positivity)]

private noncomputable def unboundedCounterDistortion :
    DistortionSeq (fun _ : ℕ => ℕ) (fun _ : ℕ => ℕ) 0 :=
  fun _ x y => if y 0 = 0 then (1 : ℝ) else if y 0 = x 0 + 1 then (2 : ℝ) ^ (x 0 + 1) else 0

private lemma unboundedCounterDistortion_detExpectedDistortion
    (y : PrefixSpace (fun _ : ℕ => ℕ) 0) :
    (∀ i : Fin 1,
      Integrable (fun x : PrefixSpace (fun _ : ℕ => ℕ) i.val =>
        unboundedCounterDistortion i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
        (natPrefixGeomMeasure.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) ∧
    detExpectedDistortion natPrefixGeomMeasure unboundedCounterDistortion y = 1 := by
  have hmap_id : natPrefixGeomMeasure.map (prefixTrunc (𝒳 := fun _ : ℕ => ℕ) (le_refl 0)) =
      natPrefixGeomMeasure := by
    have hid : prefixTrunc (𝒳 := fun _ : ℕ => ℕ) (le_refl 0) = id := by
      ext x i
      simp [prefixTrunc_apply]
    rw [hid, Measure.map_id]
  have hint : ∀ i : Fin 1,
      Integrable (fun x : PrefixSpace (fun _ : ℕ => ℕ) i.val =>
        unboundedCounterDistortion i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
        (natPrefixGeomMeasure.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) := by
    intro i
    rcases Fin.eq_zero i with rfl
    rw [hmap_id]
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max (1 : ℝ) ((2 : ℝ) ^ (y 0))) (ae_of_all _ fun x => ?_)
    have hnonneg : 0 ≤ unboundedCounterDistortion 0 x (prefixTrunc (le_refl 0) y) := by
      dsimp only [unboundedCounterDistortion]
      split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnonneg]
    dsimp only [unboundedCounterDistortion]
    rw [prefixTrunc_apply]
    split_ifs with h0 h1
    · exact le_max_left _ _
    · rw [← h1]
      exact le_max_right _ _
    · positivity
  refine ⟨hint, ?_⟩
  rw [detExpectedDistortion_def, Fin.sum_univ_one,
    show ((0 : ℕ) + 1 : ℝ) = 1 by norm_num, div_one]
  change (∫ x : PrefixSpace (fun _ : ℕ => ℕ) 0,
      unboundedCounterDistortion 0 x (prefixTrunc (le_refl 0) y)
      ∂(natPrefixGeomMeasure.map (prefixTrunc (le_refl 0)))) = 1
  rw [hmap_id]
  by_cases hy0 : y 0 = 0
  · have hfn : (fun x : PrefixSpace (fun _ : ℕ => ℕ) 0 =>
        unboundedCounterDistortion 0 x (prefixTrunc (le_refl 0) y)) = fun _ => (1 : ℝ) := by
      ext x
      dsimp only [unboundedCounterDistortion]
      rw [prefixTrunc_apply]
      simp [hy0]
    rw [hfn, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hy0
    let x₀ : PrefixSpace (fun _ : ℕ => ℕ) 0 := toNatPrefix0 k
    have hfn : (fun x : PrefixSpace (fun _ : ℕ => ℕ) 0 =>
        unboundedCounterDistortion 0 x (prefixTrunc (le_refl 0) y)) =
        ({x₀} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0)).indicator (fun _ => (2 : ℝ) ^ (k + 1)) := by
      ext x
      dsimp only [unboundedCounterDistortion]
      rw [prefixTrunc_apply]
      by_cases hx : x = x₀
      · subst hx
        have hxeq : x₀ 0 = k := rfl
        rw [Set.indicator_of_mem (Set.mem_singleton x₀)]
        simp [hk, hxeq]
      · have hxne : x 0 ≠ k := fun h =>
          hx (funext fun i => by rcases Fin.eq_zero i with rfl; exact h)
        rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
        simp [hk, hxne.symm]
    rw [hfn, integral_indicator_const _ (measurableSet_singleton x₀), smul_eq_mul,
      natPrefixGeomMeasure_real_singleton x₀]
    change natGeomProb k * (2 : ℝ) ^ (k + 1) = 1
    dsimp only [natGeomProb]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]

private lemma causalInfoRateDistortion_unboundedCounter_eq_zero {D : ℝ} (hD : 0 < D) :
    causalInfoRateDistortion natPrefixGeomMeasure unboundedCounterDistortion D = 0 := by
  refine eq_bot_iff.mpr ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hε_top => ?_
  simp only [bot_eq_zero, zero_add]
  let p : ℕ → ℝ := fun m => natGeomProb m
  let hBin : ℕ → ℝ := fun m => -(p m * Real.log (p m)) - (1 - p m) * Real.log (1 - p m)
  have hp_tendsto : Tendsto p atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have h1p_tendsto : Tendsto (fun m => 1 - p m) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hp_tendsto
  have hm1_tendsto : Tendsto (fun m => p m * Real.log (p m)) atTop (nhds 0) := by
    have h := Real.continuous_mul_log.continuousAt.tendsto.comp hp_tendsto
    simpa [Function.comp_def] using h
  have hm2_tendsto : Tendsto (fun m => (1 - p m) * Real.log (1 - p m)) atTop (nhds 0) := by
    have h := Real.continuous_mul_log.continuousAt.tendsto.comp h1p_tendsto
    simpa [Function.comp_def] using h
  have hBin_tendsto : Tendsto hBin atTop (nhds 0) := by
    simpa [hBin] using (hm1_tendsto.neg.sub hm2_tendsto)
  have hev_p : ∀ᶠ m : ℕ in atTop, p m ≤ D := hp_tendsto.eventually_le_const hD
  have hev_h : ∀ᶠ m : ℕ in atTop, hBin m ≤ (ε : ℝ) :=
    hBin_tendsto.eventually_le_const (NNReal.coe_pos.mpr hε)
  obtain ⟨m, hm_p, hm_h⟩ := (hev_p.and hev_h).exists
  have hp_pos : 0 < p m := by dsimp only [p, natGeomProb]; positivity
  have hp_lt_one : p m < 1 := by
    dsimp only [p, natGeomProb]
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 := by norm_num
  have h1p_pos : 0 < 1 - p m := sub_pos.mpr hp_lt_one
  let x_m : PrefixSpace (fun _ : ℕ => ℕ) 0 := toNatPrefix0 m
  let g : PrefixSpace (fun _ : ℕ => ℕ) 0 → Bool := fun x => decide (x 0 = m)
  let φ : Bool → PrefixSpace (fun _ : ℕ => ℕ) 0 := fun b _ => if b then 0 else m + 1
  have hg_meas : Measurable g := Measurable.of_discrete
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let q_m : CausalKernelSeq (fun _ : ℕ => ℕ) (fun _ : ℕ => ℕ) 0 := fun i =>
    Kernel.deterministic (fun q : PastSpace (fun _ : ℕ => ℕ) i.val ×
        PrefixSpace (fun _ : ℕ => ℕ) i.val =>
      if q.2 ⟨0, Nat.zero_lt_succ _⟩ = m then 0 else m + 1) Measurable.of_discrete
  have hq_markov : ∀ i : Fin 1, IsMarkovKernel (q_m i) := fun _ => inferInstance
  let κ_m := causalConvolve q_m
  have hκ_det : κ_m = Kernel.deterministic (φ ∘ g) (hφ_meas.comp hg_meas) := by
    ext x s hs
    dsimp only [κ_m]
    rw [causalConvolve_def, causalConvolveAux_zero, Kernel.map_apply' _ Measurable.of_discrete _ hs,
      Kernel.comap_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]
    have heq : (fun k : Fin 1 => (Fin.eq_zero k) ▸ (if x 0 = m then 0 else m + 1)) =
        φ (g x) := by
      ext k
      rcases Fin.eq_zero k with rfl
      dsimp only [φ, g]
      by_cases hxm : x 0 = m <;> simp [hxm]
    rw [Measure.dirac_apply' _ (Measurable.of_discrete hs), Measure.dirac_apply' _ hs]
    change Set.indicator s 1 (fun k : Fin 1 => (Fin.eq_zero k) ▸ (if x 0 = m then 0 else m + 1)) =
      Set.indicator s 1 (φ (g x))
    rw [heq]
  have hjoint_map :
      jointMeasure natPrefixGeomMeasure κ_m =
        natPrefixGeomMeasure.map (fun x => (x, φ (g x))) := by
    rw [jointMeasure_def, hκ_det, Measure.compProd_deterministic (hφ_meas.comp hg_meas)]
    rfl
  have havg_ind :
      (fun x : PrefixSpace (fun _ : ℕ => ℕ) 0 =>
        avgDistortion unboundedCounterDistortion x (φ (g x))) =
        ({x_m} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0)).indicator 1 := by
    ext x
    rw [avgDistortion_def, totalDistortion_def, Fin.sum_univ_one,
      show ((0 : ℕ) + 1 : ℝ) = 1 by norm_num, div_one]
    dsimp only [unboundedCounterDistortion]
    rw [prefixTrunc_apply, prefixTrunc_apply]
    by_cases hx : x = x_m
    · subst hx
      have hxg : g x_m = true := by simp [g, x_m, toNatPrefix0]
      rw [Set.indicator_of_mem (Set.mem_singleton x_m), hxg]
      simp [φ]
    · have hx0 : x 0 ≠ m := fun h =>
        hx (funext fun i => by rcases Fin.eq_zero i with rfl; exact h)
      have hxg : g x = false := by simp [g, hx0]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx), hxg]
      dsimp only [φ]
      simp [hx0.symm]
  have hint_avg :
      Integrable (fun z : PrefixSpace (fun _ : ℕ => ℕ) 0 × PrefixSpace (fun _ : ℕ => ℕ) 0 =>
        avgDistortion unboundedCounterDistortion z.1 z.2)
        (jointMeasure natPrefixGeomMeasure κ_m) := by
    rw [hjoint_map, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    change Integrable
      (fun x => avgDistortion unboundedCounterDistortion x (φ (g x))) natPrefixGeomMeasure
    rw [havg_ind]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x_m)
  have hexp_eq : expectedDistortion natPrefixGeomMeasure κ_m unboundedCounterDistortion = p m := by
    rw [expectedDistortion_def, hjoint_map,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    change ∫ x, avgDistortion unboundedCounterDistortion x (φ (g x)) ∂natPrefixGeomMeasure = p m
    rw [havg_ind, integral_indicator_one (measurableSet_singleton x_m),
      natPrefixGeomMeasure_real_singleton x_m]
    rfl
  have hfeas : κ_m ∈ feasibleCausalKernels natPrefixGeomMeasure unboundedCounterDistortion D := by
    rw [mem_feasibleCausalKernels_iff]
    exact ⟨causalConvolve_mem_causalChannelSet q_m, hint_avg, hexp_eq.le.trans hm_p⟩
  let κ_b : Kernel (PrefixSpace (fun _ : ℕ => ℕ) 0) Bool := Kernel.deterministic g hg_meas
  let P_b := natPrefixGeomMeasure ⊗ₘ κ_b
  let ν_b := natPrefixGeomMeasure.map g
  let π_b := natPrefixGeomMeasure.prod ν_b
  have hcomp_b : κ_b ∘ₘ natPrefixGeomMeasure = ν_b := by
    dsimp only [κ_b, ν_b]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hg_meas hs,
      ← lintegral_indicator_one (hg_meas hs)]
    refine lintegral_congr fun x => ?_
    simp only [Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
    rfl
  have hjoint_push : jointMeasure natPrefixGeomMeasure κ_m = P_b.map (Prod.map id φ) := by
    rw [hjoint_map]
    dsimp only [P_b, κ_b]
    rw [Measure.compProd_deterministic hg_meas,
      Measure.map_map (measurable_id.prodMap hφ_meas) (by fun_prop)]
    rfl
  have hmarg_push : marginalMeasure natPrefixGeomMeasure κ_m = ν_b.map φ := by
    rw [marginalMeasure_def, hκ_det, ← hcomp_b]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply hφ_meas hs,
      Measure.bind_apply (hφ_meas hs) (Kernel.aemeasurable _)]
    refine lintegral_congr fun x => ?_
    simp only [Kernel.deterministic_apply, Function.comp_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hφ_meas hs), κ_b]
    rfl
  have hprod_push : productMeasure natPrefixGeomMeasure κ_m = π_b.map (Prod.map id φ) := by
    rw [productMeasure_def, hmarg_push]
    dsimp only [π_b]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.prod_prod, Measure.map_apply (measurable_id.prodMap hφ_meas) (hs.prod ht)]
    have hpre : (Prod.map id φ) ⁻¹' (s ×ˢ t) = s ×ˢ (φ ⁻¹' t) := by
      ext ⟨x, b⟩; simp
    rw [hpre, Measure.prod_prod, Measure.map_apply hφ_meas ht]
  have hmi_le_b : causalMutualInfo natPrefixGeomMeasure κ_m ≤ klDiv P_b π_b := by
    rw [causalMutualInfo_def, hjoint_push, hprod_push]
    exact InformationTheory.klDiv_map_le P_b π_b (measurable_id.prodMap hφ_meas)
  have hν_b_true : ν_b {true} = ENNReal.ofReal (p m) := by
    dsimp only [ν_b]
    rw [Measure.map_apply hg_meas (measurableSet_singleton true)]
    have hpre : g ⁻¹' {true} = {x_m} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, decide_eq_true_eq]
      refine ⟨fun h => funext fun i => by rcases Fin.eq_zero i with rfl; exact h,
        fun h => by subst h; rfl⟩
    rw [hpre, natPrefixGeomMeasure_singleton x_m]
    rfl
  have hν_b_false : ν_b {false} = ENNReal.ofReal (1 - p m) := by
    dsimp only [ν_b]
    rw [Measure.map_apply hg_meas (measurableSet_singleton false)]
    have hpre : g ⁻¹' {false} = ({x_m} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, g,
        decide_eq_false_iff_not]
      refine ⟨fun hx h => hx (congrFun h 0),
        fun h hx => h (funext fun i => by rcases Fin.eq_zero i with rfl; exact hx)⟩
    rw [hpre, measure_compl (measurableSet_singleton x_m) (measure_ne_top _ _), measure_univ,
      natPrefixGeomMeasure_singleton x_m]
    change 1 - ENNReal.ofReal (p m) = ENNReal.ofReal (1 - p m)
    rw [ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]
  have hν_b_pos : ∀ b : Bool, ν_b {b} ≠ 0 := by
    intro b
    cases b
    · rw [hν_b_false]; exact ENNReal.ofReal_pos.mpr h1p_pos |>.ne'
    · rw [hν_b_true]; exact ENNReal.ofReal_pos.mpr hp_pos |>.ne'
  have hν_b_prob : IsProbabilityMeasure ν_b := by
    dsimp only [ν_b]
    exact (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hkl_dirac : ∀ b : Bool,
      klDiv (Measure.dirac b) ν_b =
        ENNReal.ofReal (if b then -Real.log (p m) else -Real.log (1 - p m)) := by
    intro b
    have hfin_d := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := Measure.dirac b)
      (ν := ν_b) hν_b_pos
    rw [hfin_d]
    congr 1
    have huniv : ν_b.real Set.univ = 1 := probReal_univ
    have hdir_univ : ∀ c : Bool, (Measure.dirac c).real Set.univ = 1 := fun _ => probReal_univ
    cases b
    · have hsum_f : (∑ x : Bool, (Measure.dirac false).real {x} *
          Real.log ((Measure.dirac false).real {x} / ν_b.real {x})) = -Real.log (1 - p m) := by
        rw [Fintype.sum_bool]
        simp [Measure.real_def, hν_b_false, ENNReal.toReal_ofReal h1p_pos.le, Real.log_inv]
      rw [hsum_f, huniv, hdir_univ false]
      simp
    · have hsum_t : (∑ x : Bool, (Measure.dirac true).real {x} *
          Real.log ((Measure.dirac true).real {x} / ν_b.real {x})) = -Real.log (p m) := by
        rw [Fintype.sum_bool]
        simp [Measure.real_def, hν_b_true, ENNReal.toReal_ofReal hp_pos.le, Real.log_inv]
      rw [hsum_t, huniv, hdir_univ true]
      simp
  have hkl_b_eq : klDiv P_b π_b = ENNReal.ofReal (hBin m) := by
    have hchan : klDiv P_b π_b = channelMutualInfo natPrefixGeomMeasure κ_b := by
      dsimp only [P_b, π_b]
      rw [channelMutualInfo_eq_klDiv_compProd_prod, hcomp_b]
    rw [hchan, channelMutualInfo_eq_lintegral_klDiv]
    have hsplit := lintegral_add_compl (fun x => klDiv (κ_b x) (κ_b ∘ₘ natPrefixGeomMeasure))
      (measurableSet_singleton x_m) (μ := natPrefixGeomMeasure)
    have hleft : (∫⁻ x in ({x_m} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0)),
        klDiv (κ_b x) (κ_b ∘ₘ natPrefixGeomMeasure) ∂natPrefixGeomMeasure) =
        ENNReal.ofReal (-(p m * Real.log (p m))) := by
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
      have hg_xm : g x_m = true := by simp [g, x_m, toNatPrefix0]
      have hκ_xm : κ_b x_m = Measure.dirac true := by
        dsimp only [κ_b]; rw [Kernel.deterministic_apply, hg_xm]
      rw [hκ_xm, hcomp_b, hkl_dirac true,
        show (if (true : Bool) = true then -Real.log (p m) else -Real.log (1 - p m)) =
          -Real.log (p m) from rfl,
        natPrefixGeomMeasure_singleton x_m, smul_eq_mul,
        ← ENNReal.ofReal_mul (by dsimp only [natGeomProb]; positivity)]
      congr 1
      change p m * (-Real.log (p m)) = -(p m * Real.log (p m))
      ring
    have hright : (∫⁻ x in ({x_m} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0))ᶜ,
        klDiv (κ_b x) (κ_b ∘ₘ natPrefixGeomMeasure) ∂natPrefixGeomMeasure) =
        ENNReal.ofReal (-((1 - p m) * Real.log (1 - p m))) := by
      have hconst_on : ∀ x ∈ ({x_m} : Set (PrefixSpace (fun _ : ℕ => ℕ) 0))ᶜ,
          klDiv (κ_b x) (κ_b ∘ₘ natPrefixGeomMeasure) = ENNReal.ofReal (-Real.log (1 - p m)) := by
        intro x hx
        have hx0 : x 0 ≠ m := fun h =>
          hx (funext fun i => by rcases Fin.eq_zero i with rfl; exact h)
        have hg_x : g x = false := by simp [g, hx0]
        have hκ_x : κ_b x = Measure.dirac false := by
          dsimp only [κ_b]; rw [Kernel.deterministic_apply, hg_x]
        rw [hκ_x, hcomp_b, hkl_dirac false]
        simp only [Bool.false_eq_true, ite_false]
      rw [setLIntegral_congr_fun (measurableSet_singleton x_m).compl hconst_on,
        setLIntegral_const, measure_compl (measurableSet_singleton x_m) (measure_ne_top _ _),
        measure_univ, natPrefixGeomMeasure_singleton x_m,
        show 1 - ENNReal.ofReal (natGeomProb (x_m 0)) = ENNReal.ofReal (1 - p m) by
          rw [ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]; rfl,
        ← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos h1p_pos.le (by linarith)))]
      congr 1
      ring
    have hna : 0 ≤ -(p m * Real.log (p m)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp_pos.le
        (Real.log_nonpos hp_pos.le hp_lt_one.le))
    have hnb : 0 ≤ -((1 - p m) * Real.log (1 - p m)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1p_pos.le
        (Real.log_nonpos h1p_pos.le (by linarith)))
    rw [← hsplit, hleft, hright, ← ENNReal.ofReal_add hna hnb]
    congr 1
  have hmi_le : causalMutualInfo natPrefixGeomMeasure κ_m ≤ ENNReal.ofReal (hBin m) :=
    hmi_le_b.trans_eq hkl_b_eq
  calc causalInfoRateDistortion natPrefixGeomMeasure unboundedCounterDistortion D
      ≤ causalMutualInfo natPrefixGeomMeasure κ_m / ((0 : ℕ) + 1 : ℝ≥0∞) := by
          rw [causalInfoRateDistortion_def]
          exact iInf_le_of_le κ_m (iInf_le_of_le hfeas le_rfl)
    _ = causalMutualInfo natPrefixGeomMeasure κ_m := by norm_num
    _ ≤ ENNReal.ofReal (hBin m) := hmi_le
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hm_h
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- **Witness refuting unbounded Theorem 4.4(3)**: On the Polish alphabet
$\mathcal{X}_t = \mathcal{Y}_t = \mathbb{N}$ at horizon $n = 0$ with geometric source
$\mu(\{x\}) = 2^{-(x+1)}$ and nonnegative measurable distortion
$\rho_0(x, y) = 1$ ($y = 0$), $2^{x+1}$ ($y = x + 1$), $0$ (otherwise), every deterministic
reproduction $y$ is $\mu$-integrable with $\mathbb{E}_\mu[\rho_0(X, y)] = 1$ (so $D_{\max} = 1$
is attained everywhere), yet $R_{0,0}^c(D) = 0$ for every $D > 0$. -/
theorem exists_unbounded_distortion_zero_rate_witness :
    ∃ (μ : Measure (PrefixSpace (fun _ : ℕ => ℕ) 0))
      (ρ : DistortionSeq (fun _ : ℕ => ℕ) (fun _ : ℕ => ℕ) 0),
      IsProbabilityMeasure μ ∧
      (∀ i : Fin 1, Measurable (Function.uncurry (ρ i))) ∧
      (∀ i x y, 0 ≤ ρ i x y) ∧
      (∀ (y : PrefixSpace (fun _ : ℕ => ℕ) 0) (i : Fin 1),
        Integrable (fun x : PrefixSpace (fun _ : ℕ => ℕ) i.val =>
          ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
          (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) ∧
      (∀ y : PrefixSpace (fun _ : ℕ => ℕ) 0, detExpectedDistortion μ ρ y = 1) ∧
      (∀ D : ℝ, 0 < D → causalInfoRateDistortion μ ρ D = 0) :=
  ⟨natPrefixGeomMeasure, unboundedCounterDistortion, instIsProbabilityMeasure_natPrefixGeomMeasure,
    fun _ => Measurable.of_discrete, fun _ _ _ => by
      dsimp only [unboundedCounterDistortion]; split_ifs <;> positivity,
    fun y => (unboundedCounterDistortion_detExpectedDistortion y).1,
    fun y => (unboundedCounterDistortion_detExpectedDistortion y).2,
    fun _ hD => causalInfoRateDistortion_unboundedCounter_eq_zero hD⟩

/-- **Disproof of unguarded Theorem 4.4(3)** (`\label{prop1}`, item 3): Under Section 2's
standing assumptions (Polish alphabets, measurable nonnegative distortion $\rho_i$ that is
$\mu$-integrable for every deterministic $y$, and attained global minimum $D_{\max}$), it is
**false** that $R_{0,n}^c(D) > 0$ for all $0 < D < D_{\max}$ without an additional bound (such as
$\rho_i \le K$ in `causalInfoRateDistortion_pos_of_lt_min`) or compactness and continuity (as in
`causalInfoRateDistortion_pos_of_compact_continuous`). -/
theorem causalInfoRateDistortion_pos_of_lt_min_unbounded_false :
    ¬ (∀ (𝒳 𝒴 : ℕ → Type)
        [∀ t, TopologicalSpace (𝒳 t)] [∀ t, PolishSpace (𝒳 t)]
        [∀ t, MeasurableSpace (𝒳 t)] [∀ t, BorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
        [∀ t, TopologicalSpace (𝒴 t)] [∀ t, PolishSpace (𝒴 t)]
        [∀ t, MeasurableSpace (𝒴 t)] [∀ t, BorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)]
        {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
        (ρ : DistortionSeq 𝒳 𝒴 n),
        (∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i))) →
        (∀ i x y, 0 ≤ ρ i x y) →
        (∀ (y : PrefixSpace 𝒴 n) (i : Fin (n + 1)),
          Integrable (fun x : PrefixSpace 𝒳 i.val =>
            ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
            (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) →
        ∀ (yStar : PrefixSpace 𝒴 n) {D_max D : ℝ},
          detExpectedDistortion μ ρ yStar = D_max →
          (∀ y : PrefixSpace 𝒴 n, D_max ≤ detExpectedDistortion μ ρ y) →
          0 < D → D < D_max →
          0 < causalInfoRateDistortion μ ρ D) := by
  intro hclaim
  rcases exists_unbounded_distortion_zero_rate_witness with
    ⟨μ, ρ, hμ_prob, hρ_meas, hρ_nonneg, hρ_int, hdet_eq, hrate_zero⟩
  have _ : ∀ t : ℕ, PolishSpace ℕ := fun _ => inferInstance
  have _ : ∀ t : ℕ, BorelSpace ℕ := fun _ => inferInstance
  have hpos := hclaim (fun _ => ℕ) (fun _ => ℕ) μ ρ hρ_meas hρ_nonneg hρ_int
    (toNatPrefix0 0) (D_max := 1) (D := 1 / 2)
    (hdet_eq (toNatPrefix0 0)) (fun y => (hdet_eq y).ge) (by norm_num) (by norm_num)
  rw [hrate_zero (1 / 2) (by norm_num)] at hpos
  exact lt_irrefl 0 hpos

end UnboundedTheorem4_4_3Counterexample

end Papers.arxiv_1202_0895

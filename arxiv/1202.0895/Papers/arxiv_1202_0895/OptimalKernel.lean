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

public import Papers.arxiv_1202_0895.Defs
public import Papers.arxiv_1202_0895.Properties
public import PaperLib.Analysis.Calculus.Gateaux

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Optimal Causal Reconstruction Kernel, Gâteaux Derivative, and Lagrangian Duality

This module formalizes Theorem 4.2 (`th5`) and Equation (13) (`ex13`) from Section 4.1 of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

* **Theorem 4.2 (`th5`) counterexample and sharp Gâteaux repair**:
  - `th5_counterexample_witness`, `th5_gateaux_false`: even under Assumption 4.1
    (`IsStationaryCausalSeq`) and finite mutual information everywhere on
    `feasibleCausalKernels`, the unguarded Gâteaux differentiability claim fails at a boundary
    kernel (`n = 0`, binary Hamming source, noiseless vs. bit-flip kernel) where the right
    directional difference quotient diverges to `-∞`.
  - `causalMutualInfo_rightDeriv`, `causalMutualInfo_gateaux_of_boundedRatio`: sharp directional
    derivative of `t ↦ (mutualInfo ((1 - t) • P₀ + t • P₁)).toReal` at `t = 0⁺` under
    `P₀ ≪ μ × ν₀`, `klDiv P₀ (μ × ν₀) < ∞`, `P₁ ≪ P₀`, `klDiv P₁ (μ × ν₀) < ∞`, and
    `Integrable (llr P₀ (μ × ν₀)) P₁`, plus automatic discharge under bounded density ratio
    `P₁ ≤ C • P₀`.
* **Equation (13) (`ex13`) Lagrangian duality and complementary slackness**:
  - `causalLagrangian`, `causalLagrangianDomain`: real-valued causal rate-distortion Lagrangian.
  - `causalInfoRateDistortion_dual_le`, `causalInfoRateDistortion_eq_iSup_dual`,
    `exists_zero_mutualInfo_mem_causalLagrangianDomain`, `dual_neg_and_distortion_eq_of_pos`:
    weak and strong Lagrangian duality (with attained dual multiplier `s* ≤ 0` via 1D convexity)
    and complementary slackness (`s < 0` and active distortion constraint when
    `R_{0,n}^c(D) > 0`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section GateauxCounterexample


private lemma klDiv_fintype_eq_ofReal_sum_log {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal
      ((∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ) := by
  have hac_m : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs => by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx => hac x (measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs)
  rw [klDiv_of_ac_of_integrable hac_m Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  have hsum : (∑ x : α, μ.real {x} • llr μ ν x) =
      ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul, llr]
    by_cases hνx : ν {x} = 0
    · simp [Measure.real, hac x hνx]
    · rw [Measure.rnDeriv_eq_measure_singleton_div hνx (measure_ne_top ν _), ENNReal.toReal_div]
      rfl
  rw [hsum]

private noncomputable def th5Source : Measure (PrefixSpace (fun _ => Bool) 0) :=
  Measure.pi (fun _ : Fin 1 => InformationTheory.uniformBoolMeasure)

private instance instIsProbabilityMeasure_th5Source : IsProbabilityMeasure th5Source := by
  dsimp only [th5Source]; infer_instance

private lemma th5Source_singleton (x : PrefixSpace (fun _ => Bool) 0) :
    th5Source {x} = (2 : ℝ≥0∞)⁻¹ := by
  dsimp only [th5Source]
  rw [Measure.pi_singleton, Fin.prod_univ_one, InformationTheory.uniformBoolMeasure_singleton]

private def th5Distortion : DistortionSeq (fun _ => Bool) (fun _ => Bool) 0 :=
  fun _ x y => if x 0 = y 0 then 0 else 1

private noncomputable def th5MixKernelSeq (t : ℝ) :
    CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 0 :=
  fun _ =>
    { toFun := fun p =>
        ENNReal.ofReal (1 - t) • Measure.dirac (p.2 0) +
          ENNReal.ofReal t • Measure.dirac (!(p.2 0))
      measurable' := Measurable.of_discrete }

private lemma isMarkovKernel_th5MixKernelSeq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 1) : IsMarkovKernel (th5MixKernelSeq t i) := by
  refine ⟨fun p => ⟨?_⟩⟩
  simp only [th5MixKernelSeq, Kernel.coe_mk, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma th5MixKernelSeq_stationary {t : ℝ} :
    IsStationaryCausalSeq th5Source (th5MixKernelSeq t) := by
  rw [isStationaryCausalSeq_def]
  intro k m hk
  have hk0 : k = 0 := by omega
  have hm0 : m = 0 := by omega
  subst hk0; subst hm0
  have hslice : windowSlice (X₀ := Bool) 0 0 hk =
      prefixTrunc (Nat.le_trans (Nat.le_add_left 0 0) hk) := by
    ext x j
    simp only [windowSlice_apply, prefixTrunc_apply]
    exact congrArg x (Fin.ext (Nat.zero_add _))
  rw [hslice]

private lemma th5MixKernelSeq_convolve_singleton {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x y : PrefixSpace (fun _ => Bool) 0) :
    causalConvolve (th5MixKernelSeq t) x {y} =
      if x 0 = y 0 then ENNReal.ofReal (1 - t) else ENNReal.ofReal t := by
  have : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
  rw [causalConvolve_def, causalConvolveAux_zero,
    Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete, Kernel.comap_apply]
  dsimp only [th5MixKernelSeq, Kernel.coe_mk]
  have hpre :
      ((fun y₀ : Bool => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀) ⁻¹' {y}) = {y 0} := by
    ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => funext fun k => ?_⟩
    · have h0 := congrFun h 0; simpa using h0
    · rcases Fin.eq_zero k with rfl; exact h
  rw [hpre, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  change ENNReal.ofReal (1 - t) * Set.indicator {y 0} 1 (x 0) +
      ENNReal.ofReal t * Set.indicator {y 0} 1 (!(x 0)) = _
  cases hx : x 0 <;> cases hy : y 0 <;> simp

private lemma th5MixKernelSeq_joint_singleton {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (x y : PrefixSpace (fun _ => Bool) 0) :
    jointMeasure th5Source (causalConvolve (th5MixKernelSeq t)) {(x, y)} =
      if x 0 = y 0 then ENNReal.ofReal ((1 - t) / 2) else ENNReal.ofReal (t / 2) := by
  have : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
  rw [jointMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete, lintegral_fintype]
  have hterm : ∀ x' : PrefixSpace (fun _ => Bool) 0,
      causalConvolve (th5MixKernelSeq t) x' (Prod.mk x' ⁻¹' {(x, y)}) * th5Source {x'} =
        if x' = x then
          (if x 0 = y 0 then ENNReal.ofReal ((1 - t) / 2) else ENNReal.ofReal (t / 2)) else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      have hpre : Prod.mk x' ⁻¹' {(x', y)} =
          ({y} : Set (PrefixSpace (fun _ => Bool) 0)) := by
        ext z; simp [Prod.ext_iff]
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [hpre, th5MixKernelSeq_convolve_singleton ht x' y, th5Source_singleton, hhalf]
      simp only [↓reduceIte]
      split_ifs
      · rw [← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]; ring_nf
      · rw [← ENNReal.ofReal_mul ht.1]; ring_nf
    · have hpre : Prod.mk x' ⁻¹' {(x, y)} = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hx
      rw [hpre, measure_empty, zero_mul]
      simp only [hx, ↓reduceIte]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma th5MixKernelSeq_marginal_singleton {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : PrefixSpace (fun _ => Bool) 0) :
    marginalMeasure th5Source (causalConvolve (th5MixKernelSeq t)) {y} = (2 : ℝ≥0∞)⁻¹ := by
  have : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
  rw [← jointMeasure_snd, Measure.snd_apply MeasurableSet.of_discrete]
  let ny : PrefixSpace (fun _ => Bool) 0 := fun _ => !(y 0)
  have hne : ny ≠ y := by
    intro h; have h0 := congrFun h 0; cases hy : y 0 <;> simp [ny, hy] at h0
  have hpre : (Prod.snd ⁻¹' {y} :
        Set (PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0)) =
      ({(y, y)} : Set _) ∪ {(ny, y)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Prod.mk.injEq]
    constructor
    · intro hb; rw [hb]
      by_cases h : a 0 = y 0
      · left; exact ⟨funext fun k => by rcases Fin.eq_zero k with rfl; exact h, rfl⟩
      · right; refine ⟨funext fun k => ?_, rfl⟩
        rcases Fin.eq_zero k with rfl
        cases ha0 : a 0 <;> cases hy0 : y 0 <;> simp_all [ny]
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
  rw [hpre, measure_union (Set.disjoint_singleton.mpr (fun h => hne (congrArg Prod.fst h).symm))
      (measurableSet_singleton _),
    th5MixKernelSeq_joint_singleton ht y y, th5MixKernelSeq_joint_singleton ht ny y]
  have h2 : ny 0 ≠ y 0 := by cases hy : y 0 <;> simp [ny, hy]
  simp only [↓reduceIte, h2]
  rw [← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr ht.2) (by norm_num))
    (div_nonneg ht.1 (by norm_num)),
    show (1 - t) / 2 + t / 2 = 1 / 2 by ring, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma th5MixKernelSeq_feasible {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    causalConvolve (th5MixKernelSeq t) ∈ feasibleCausalKernels th5Source th5Distortion 1 := by
  have : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
  have : IsProbabilityMeasure (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))) := by
    rw [jointMeasure_def]; infer_instance
  refine (mem_feasibleCausalKernels_iff).mpr ⟨causalConvolve_mem_causalChannelSet _,
    Integrable.of_finite, ?_⟩
  rw [expectedDistortion_def, integral_fintype Integrable.of_finite]
  calc ∑ z : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0,
        (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} •
          avgDistortion th5Distortion z.1 z.2
      ≤ ∑ z : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0,
        (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} * 1 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [avgDistortion_def, totalDistortion_def, Fin.sum_univ_one]
        dsimp only [th5Distortion]
        norm_num; split_ifs <;> norm_num
    _ = 1 := by
        have hsum1 : ∑ z : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0,
            (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} = 1 := by
          have hint := integral_fintype
            (f := fun _ : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0 =>
              (1 : ℝ))
            (μ := jointMeasure th5Source (causalConvolve (th5MixKernelSeq t)))
            Integrable.of_finite
          simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at hint
          exact hint.symm
        simpa only [mul_one] using hsum1

private lemma th5_all_markov_finite_mutualInfo
    (κ : Kernel (PrefixSpace (fun _ => Bool) 0) (PrefixSpace (fun _ => Bool) 0))
    [IsMarkovKernel κ] :
    causalMutualInfo th5Source κ ≠ ∞ := by
  have h1 : IsProbabilityMeasure (jointMeasure th5Source κ) := by
    rw [jointMeasure_def]; infer_instance
  have h2 : IsProbabilityMeasure (productMeasure th5Source κ) := by
    rw [productMeasure_def, marginalMeasure_def]; infer_instance
  rw [causalMutualInfo_def, klDiv_fintype_eq_ofReal_sum_log]
  · exact ENNReal.ofReal_ne_top
  · intro z hz
    rw [productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      th5Source_singleton, mul_eq_zero] at hz
    have hm : marginalMeasure th5Source κ {z.2} = 0 := hz.resolve_left (by norm_num)
    rw [← jointMeasure_snd] at hm
    have hle : jointMeasure th5Source κ {z} ≤ (jointMeasure th5Source κ).snd {z.2} := by
      rw [Measure.snd_apply (measurableSet_singleton z.2)]
      exact measure_mono fun w hw => by simp_all
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hm)

private lemma th5MixKernelSeq_toReal_mutualInfo {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (causalMutualInfo th5Source (causalConvolve (th5MixKernelSeq t))).toReal =
      Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t) := by
  have : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
  have h1 : IsProbabilityMeasure (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))) := by
    rw [jointMeasure_def]; infer_instance
  have h2 : IsProbabilityMeasure
      (productMeasure th5Source (causalConvolve (th5MixKernelSeq t))) := by
    rw [productMeasure_def, marginalMeasure_def]; infer_instance
  rw [causalMutualInfo_def, klDiv_fintype_eq_ofReal_sum_log _ _ fun z hz => ?_]
  · simp_rw [probReal_univ, add_sub_cancel_right]
    have hsum_eq :
        (∑ z : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0,
          (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} *
            Real.log ((jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} /
              (productMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z})) =
          Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t) := by
      have hprod :
          ∀ z : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0,
            (productMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real {z} = 1 / 4 := by
        intro z
        rw [Measure.real, productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
          th5Source_singleton, th5MixKernelSeq_marginal_singleton ht z.2, ENNReal.toReal_mul]
        norm_num
      let heq_prefix : Equiv (PrefixSpace (fun _ => Bool) 0) Bool :=
        ⟨fun x => x 0, fun b _ => b, fun x => funext fun k => by rcases Fin.eq_zero k with rfl; rfl,
          fun _ => rfl⟩
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp heq_prefix.symm]
      simp_rw [← Equiv.sum_comp heq_prefix.symm, Fintype.sum_bool]
      have hval : ∀ a b : Bool,
          (jointMeasure th5Source (causalConvolve (th5MixKernelSeq t))).real
            {(heq_prefix.symm a, heq_prefix.symm b)} =
            if a = b then (1 - t) / 2 else t / 2 := fun a b => by
        rw [Measure.real, th5MixKernelSeq_joint_singleton ht]
        have h0 : ∀ a, heq_prefix.symm a 0 = a := fun _ => rfl
        simp_rw [h0]
        split_ifs
        · exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr ht.2) (by norm_num))
        · exact ENNReal.toReal_ofReal (div_nonneg ht.1 (by norm_num))
      simp_rw [hprod, hval]
      simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
      have hterm1 : ((1 - t) / 2) * Real.log (((1 - t) / 2) / (1 / 4)) =
          ((1 - t) / 2) * (Real.log 2 + Real.log (1 - t)) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h1t | h1t
        · simp [← h1t]
        · rw [show ((1 - t) / 2) / (1 / 4) = 2 * (1 - t) by ring,
            Real.log_mul (by norm_num) h1t.ne']
      have hterm2 : (t / 2) * Real.log ((t / 2) / (1 / 4)) =
          (t / 2) * (Real.log 2 + Real.log t) := by
        rcases eq_or_lt_of_le ht.1 with ht0 | ht0
        · simp [← ht0]
        · rw [show (t / 2) / (1 / 4) = 2 * t by ring, Real.log_mul (by norm_num) ht0.ne']
      rw [hterm1, hterm2]; ring
    rw [hsum_eq, ENNReal.toReal_ofReal]
    have hlog2 : 0 ≤ Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t) := by
      have hbin := Real.binEntropy_le_log_two (p := t)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hbin
      dsimp only at hbin
      linarith
    exact hlog2
  · rw [productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      th5Source_singleton, th5MixKernelSeq_marginal_singleton ht z.2] at hz
    norm_num at hz

/-- **Theorem 4.2 (`th5`) counterexample witness**: On the stationary binary source at `n = 0`
with Hamming distortion and `D = 1`, there exist `μ`, `ρ`, and a convex segment `q t` of Markov
causal kernel sequences satisfying `IsStationaryCausalSeq` and belonging to `feasibleCausalKernels`
while `causalMutualInfo` is finite on every Markov kernel, yet the right directional difference
quotient of `causalMutualInfo` along `q t` at `t = 0` diverges to `-∞`. -/
theorem th5_counterexample_witness :
    ∃ (μ : Measure (PrefixSpace (fun _ => Bool) 0))
      (ρ : DistortionSeq (fun _ => Bool) (fun _ => Bool) 0)
      (q : ℝ → CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 0),
      IsProbabilityMeasure μ ∧
      (∀ κ : Kernel (PrefixSpace (fun _ => Bool) 0) (PrefixSpace (fun _ => Bool) 0),
        IsMarkovKernel κ → causalMutualInfo μ κ ≠ ∞) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ i, IsMarkovKernel (q t i)) ∧
        IsStationaryCausalSeq μ (q t) ∧
        causalConvolve (q t) ∈ feasibleCausalKernels μ ρ 1 ∧
        jointMeasure μ (causalConvolve (q t)) =
          ENNReal.ofReal (1 - t) • jointMeasure μ (causalConvolve (q 0)) +
            ENNReal.ofReal t • jointMeasure μ (causalConvolve (q 1)) ∧
        (causalMutualInfo μ (causalConvolve (q t))).toReal -
          (causalMutualInfo μ (causalConvolve (q 0))).toReal =
          t * Real.log t + (1 - t) * Real.log (1 - t)) ∧
      Tendsto (fun t : ℝ =>
        ((causalMutualInfo μ (causalConvolve (q t))).toReal -
          (causalMutualInfo μ (causalConvolve (q 0))).toReal) / t)
        (𝓝[>] 0) atBot := by
  refine ⟨th5Source, th5Distortion, th5MixKernelSeq, inferInstance,
    fun κ _ => th5_all_markov_finite_mutualInfo κ, fun t ht => ?_, ?_⟩
  · have hmt : ∀ i, IsMarkovKernel (th5MixKernelSeq t i) := isMarkovKernel_th5MixKernelSeq ht
    have hm0 : ∀ i, IsMarkovKernel (th5MixKernelSeq 0 i) :=
      isMarkovKernel_th5MixKernelSeq ⟨le_rfl, zero_le_one⟩
    have hm1 : ∀ i, IsMarkovKernel (th5MixKernelSeq 1 i) :=
      isMarkovKernel_th5MixKernelSeq ⟨zero_le_one, le_rfl⟩
    refine ⟨hmt, th5MixKernelSeq_stationary, th5MixKernelSeq_feasible ht, ?_, ?_⟩
    · refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        th5MixKernelSeq_joint_singleton ht x y,
        th5MixKernelSeq_joint_singleton ⟨le_rfl, zero_le_one⟩ x y,
        th5MixKernelSeq_joint_singleton ⟨zero_le_one, le_rfl⟩ x y]
      split_ifs
      · rw [sub_self, zero_div, ENNReal.ofReal_zero, mul_zero, add_zero, sub_zero,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]
        ring_nf
      · rw [zero_div, ENNReal.ofReal_zero, mul_zero, zero_add,
          ← ENNReal.ofReal_mul ht.1]
        ring_nf
    · rw [th5MixKernelSeq_toReal_mutualInfo ht,
        th5MixKernelSeq_toReal_mutualInfo ⟨le_rfl, zero_le_one⟩]
      simp; ring
  · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    refine tendsto_atBot_mono' (𝓝[>] 0) (Eventually.mono hmem fun t ht => ?_)
      Real.tendsto_log_nhdsGT_zero
    dsimp only
    have hdiff := th5MixKernelSeq_toReal_mutualInfo ⟨ht.1.le, ht.2.le⟩
    have h0 := th5MixKernelSeq_toReal_mutualInfo ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero, sub_zero, Real.log_one, mul_zero] at h0
    rw [hdiff, h0, show Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t) - Real.log 2 =
      t * Real.log t + (1 - t) * Real.log (1 - t) by ring]
    have hle0 : (1 - t) * Real.log (1 - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le)
        (Real.log_nonpos (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]))
    rw [div_le_iff₀ ht.1]
    nlinarith [ht.1]

/-- **Disproof of Theorem 4.2 (`th5`)**: Even on homogeneous Polish alphabets, under
Assumption 4.1 (`IsStationaryCausalSeq`) along the entire segment, and when `causalMutualInfo` is
finite everywhere on `feasibleCausalKernels`, `causalMutualInfo` need not admit a finite right
directional (or Gâteaux) derivative at a feasible boundary kernel. -/
theorem th5_gateaux_false :
    ¬ (∀ (X₀ Y₀ : Type) [MeasurableSpace X₀] [MeasurableSpace Y₀]
      [TopologicalSpace X₀] [TopologicalSpace Y₀]
      [PolishSpace X₀] [PolishSpace Y₀] [BorelSpace X₀] [BorelSpace Y₀]
      (n : ℕ) (μ : Measure (PrefixSpace (fun _ => X₀) n)) [IsProbabilityMeasure μ]
      (ρ : DistortionSeq (fun _ => X₀) (fun _ => Y₀) n) (D : ℝ),
      (∀ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ ≠ ∞) →
      ∀ (q : ℝ → CausalKernelSeq (fun _ => X₀) (fun _ => Y₀) n),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∀ i, IsMarkovKernel (q t i)) ∧
          IsStationaryCausalSeq μ (q t) ∧
          causalConvolve (q t) ∈ feasibleCausalKernels μ ρ D ∧
          jointMeasure μ (causalConvolve (q t)) =
            ENNReal.ofReal (1 - t) • jointMeasure μ (causalConvolve (q 0)) +
              ENNReal.ofReal t • jointMeasure μ (causalConvolve (q 1))) →
        ∃ L : ℝ, Tendsto (fun t : ℝ =>
          ((causalMutualInfo μ (causalConvolve (q t))).toReal -
            (causalMutualInfo μ (causalConvolve (q 0))).toReal) / t)
          (𝓝[>] 0) (nhds L)) := by
  intro hthm
  rcases th5_counterexample_witness with ⟨μ, ρ, q, _, hfin, hmix, htend⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ i, IsMarkovKernel (q t i)) ∧
      IsStationaryCausalSeq μ (q t) ∧
      causalConvolve (q t) ∈ feasibleCausalKernels μ ρ 1 ∧
      jointMeasure μ (causalConvolve (q t)) =
        ENNReal.ofReal (1 - t) • jointMeasure μ (causalConvolve (q 0)) +
          ENNReal.ofReal t • jointMeasure μ (causalConvolve (q 1)) := fun t ht =>
    ⟨(hmix t ht).1, (hmix t ht).2.1, (hmix t ht).2.2.1, (hmix t ht).2.2.2.1⟩
  rcases hthm Bool Bool 0 μ ρ 1
    (fun κ hκ =>
      hfin κ (isMarkovKernel_of_mem_causalChannelSet (mem_feasibleCausalKernels_iff.mp hκ).1))
    q hseg with ⟨L, hL⟩
  exact not_tendsto_atBot_of_tendsto_nhds hL htend

end GateauxCounterexample

section GateauxRepair

private lemma isProbabilityMeasure_jointMix {γ : Type*} [MeasurableSpace γ]
    (P₀ P₁ : Measure γ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma map_jointMix {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (P₀ P₁ : Measure γ) {f : γ → δ} (hf : Measurable f) (t : ℝ) :
    (ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁).map f =
      ENNReal.ofReal (1 - t) • (P₀.map f) + ENNReal.ofReal t • (P₁.map f) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul] <;> exact hf.aemeasurable

private lemma klFun_tangent_ineq {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    klFun u + (w - u) * Real.log u ≤ klFun w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp only [klFun_apply, zero_sub, neg_mul]
    linarith
  · have hpos : 0 ≤ w / u := div_nonneg hw_pos.le hu.le
    have hnonneg := mul_nonneg hu.le (klFun_nonneg hpos)
    simp only [klFun_apply] at hnonneg ⊢
    rw [Real.log_div hw_pos.ne' hu.ne'] at hnonneg
    have hring : u * (w / u * (Real.log w - Real.log u) + 1 - w / u) =
        (w * Real.log w + 1 - w) - ((u * Real.log u + 1 - u) + (w - u) * Real.log u) := by
      field_simp [hu.ne']; ring
    linarith

private lemma klDiv_mixture_rightDeriv_zero {β : Type*} [MeasurableSpace β]
    (ν₀ ν₁ : Measure β) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hkl : klDiv ν₁ ν₀ ≠ ∞) :
    Tendsto (fun t : ℝ =>
      (klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀).toReal / t)
      (𝓝[>] 0) (nhds 0) := by
  rw [klDiv_ne_top_iff] at hkl
  rcases hkl with ⟨hac, hllr⟩
  have hint_kl : Integrable (fun y => klFun (ν₁.rnDeriv ν₀ y).toReal) ν₀ :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr
  let s : β → ℝ := fun y => (ν₁.rnDeriv ν₀ y).toReal
  let F : ℝ → β → ℝ := fun t y => klFun ((1 - t) + t * s y) / t
  have hconv_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y : β,
      0 ≤ F t y ∧ F t y ≤ klFun (s y) := by
    intro t ht y
    have hs0 : 0 ≤ s y := ENNReal.toReal_nonneg
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hmix_nonneg : 0 ≤ (1 - t) + t * s y := add_nonneg h1t (mul_nonneg ht.1.le hs0)
    have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hs0)
      h1t ht.1.le (by ring)
    simp only [smul_eq_mul, mul_one, klFun_one, mul_zero, zero_add] at hconv
    refine ⟨div_nonneg (klFun_nonneg hmix_nonneg) ht.1.le, ?_⟩
    dsimp only [F]
    rw [div_le_iff₀ ht.1]
    linarith
  have hF_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) ν₀ := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t _ => ?_
    exact ((continuous_klFun.measurable.comp ((measurable_const.add
      (measurable_const.mul (ν₁.measurable_rnDeriv ν₀).ennreal_toReal)))).div_const
      t).aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂ν₀, ‖F t y‖ ≤ klFun (s y) := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_
    refine Eventually.of_forall fun y => ?_
    rcases hconv_bound t ht y with ⟨h0, hle⟩
    rw [Real.norm_of_nonneg h0]
    exact hle
  have h_lim : ∀ᵐ y ∂ν₀, Tendsto (fun t => F t y) (𝓝[>] 0) (nhds 0) := by
    refine Eventually.of_forall fun y => ?_
    have hlin : HasDerivAt (fun t : ℝ => (1 - t) + t * s y) (s y - 1) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).add
        ((hasDerivAt_id 0).mul_const (s y))
      convert h using 1
      · ext t; simp
      · ring
    have hkl1 : HasDerivAt klFun (Real.log 1) ((1 - 0) + 0 * s y) := by
      convert hasDerivAt_klFun (x := (1 : ℝ)) one_ne_zero; simp
    have hcomp := hkl1.comp 0 hlin
    simp only [zero_mul, Real.log_one, Function.comp_def] at hcomp
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
      (hcomp.hasDerivWithinAt (s := Set.Ioi 0))
    rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at hslope
    refine hslope.congr' (Eventually.of_forall fun t => ?_)
    simp [F, slope_def_field, klFun_one]
  have htend_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀).toReal / t =
        ∫ y, F t y ∂ν₀ := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_
    have hprob : IsProbabilityMeasure (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) :=
      isProbabilityMeasure_jointMix ν₀ ν₁ ⟨ht.1.le, ht.2.le⟩
    have hc1 : ENNReal.ofReal (1 - t) • ν₀ = Real.toNNReal (1 - t) • ν₀ := rfl
    have hc2 : ENNReal.ofReal t • ν₁ = Real.toNNReal t • ν₁ := rfl
    have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • ν₀) := by rw [hc1]; infer_instance
    have : IsFiniteMeasure (ENNReal.ofReal t • ν₁) := by rw [hc2]; infer_instance
    have hac_t : ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁ ≪ ν₀ :=
      (Measure.AbsolutelyContinuous.rfl.smul_left _).add_left
        (hac.smul_left _)
    have hrn_t : (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁).rnDeriv ν₀ =ᵐ[ν₀]
        fun y => ENNReal.ofReal (1 - t) + ENNReal.ofReal t * ν₁.rnDeriv ν₀ y := by
      have h1 := Measure.rnDeriv_add (ENNReal.ofReal (1 - t) • ν₀) (ENNReal.ofReal t • ν₁) ν₀
      have h2 := hc1.symm ▸ Measure.rnDeriv_smul_left ν₀ ν₀ (Real.toNNReal (1 - t))
      have h3 := hc2.symm ▸ Measure.rnDeriv_smul_left ν₁ ν₀ (Real.toNNReal t)
      have h4 := Measure.rnDeriv_self ν₀
      filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
      rw [hy1, Pi.add_apply, hy2, hy3, Pi.smul_apply, Pi.smul_apply, hy4]
      change (Real.toNNReal (1 - t) : ℝ≥0∞) * 1 +
          (Real.toNNReal t : ℝ≥0∞) * ν₁.rnDeriv ν₀ y = _
      rw [mul_one]
      rfl
    rw [toReal_klDiv_eq_integral_klFun hac_t, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hrn_t, Measure.rnDeriv_lt_top ν₁ ν₀] with y hy hfin
    have htoReal : ((ENNReal.ofReal (1 - t) + ENNReal.ofReal t * ν₁.rnDeriv ν₀ y)).toReal =
        (1 - t) + t * s y := by
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le),
        ENNReal.toReal_ofReal ht.1.le]
    rw [hy, htoReal]
  have htend := tendsto_integral_filter_of_dominated_convergence (fun y => klFun (s y))
    hF_meas h_bound hint_kl h_lim
  simp only [integral_zero] at htend
  exact htend.congr' (htend_eq.mono fun t ht => ht.symm)

/-- **Sharp Repair of Theorem 4.2 (`th5`)**: For probability measures `P₀, P₁` on `α × β` with
common first marginal `μ`, if `P₀ ≪ μ × P₀.snd`, `klDiv P₀ (μ × P₀.snd) ≠ ∞`, `P₁ ≪ P₀`,
`klDiv P₁ (μ × P₀.snd) ≠ ∞`, and `Integrable (llr P₀ (μ × P₀.snd)) P₁`, then the right
directional derivative of `t ↦ (mutualInfo ((1 - t) • P₀ + t • P₁)).toReal` at `t = 0⁺` exists and
equals `∫ z, llr P₀ (μ × P₀.snd) z ∂P₁ - ∫ z, llr P₀ (μ × P₀.snd) z ∂P₀`. -/
theorem causalMutualInfo_rightDeriv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (P₀ P₁ : Measure (α × β)) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hfst₀ : P₀.fst = μ) (hfst₁ : P₁.fst = μ)
    (hkl₀ : klDiv P₀ (μ.prod P₀.snd) ≠ ∞)
    (hac₁₀ : P₁ ≪ P₀)
    (hkl₁ : klDiv P₁ (μ.prod P₀.snd) ≠ ∞)
    (hllr_int : Integrable (llr P₀ (μ.prod P₀.snd)) P₁) :
    Tendsto (fun t : ℝ =>
      ((mutualInfo (ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁)).toReal -
        (mutualInfo P₀).toReal) / t)
      (𝓝[>] 0)
      (nhds (∫ z, llr P₀ (μ.prod P₀.snd) z ∂P₁ - ∫ z, llr P₀ (μ.prod P₀.snd) z ∂P₀)) := by
  let ν₀ := P₀.snd
  let ν₁ := P₁.snd
  let π₀ := μ.prod ν₀
  let P_t : ℝ → Measure (α × β) := fun t => ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁
  have hkl₀' := (klDiv_ne_top_iff).mp hkl₀
  have hkl₁' := (klDiv_ne_top_iff).mp hkl₁
  have hkl_prod₁ : klDiv P₁ π₀ = mutualInfo P₁ + klDiv ν₁ ν₀ := by
    have h := klDiv_fst_prod_eq_mutualInfo_add P₁ ν₀
    rwa [hfst₁] at h
  have hkl_ν₁ : klDiv ν₁ ν₀ ≠ ∞ := by
    refine ne_top_of_le_ne_top hkl₁ ?_
    rw [hkl_prod₁]; exact le_add_self
  have hkl₀_mi : klDiv P₀ π₀ = mutualInfo P₀ := by
    have h := klDiv_fst_prod_eq_mutualInfo_add P₀ ν₀
    rw [hfst₀, klDiv_self, add_zero] at h
    exact h
  have hint_kl₀ : Integrable (fun z => klFun (P₀.rnDeriv π₀ z).toReal) π₀ :=
    (integrable_klFun_rnDeriv_iff hkl₀'.1).mpr hkl₀'.2
  have hint_kl₁ : Integrable (fun z => klFun (P₁.rnDeriv π₀ z).toReal) π₀ :=
    (integrable_klFun_rnDeriv_iff hkl₁'.1).mpr hkl₁'.2
  have hr₀_eq : ∀ᵐ z ∂π₀, (P₀.rnDeriv π₀ z).toReal = 0 → (P₁.rnDeriv π₀ z).toReal = 0 := by
    let S : Set (α × β) := {z | P₀.rnDeriv π₀ z = 0}
    have hS_meas : MeasurableSet S := (P₀.measurable_rnDeriv π₀) (measurableSet_singleton 0)
    have hP₀S : P₀ S = 0 := by
      rw [← Measure.setLIntegral_rnDeriv hkl₀'.1]
      exact setLIntegral_eq_zero_iff' hS_meas (P₀.measurable_rnDeriv π₀).aemeasurable |>.mpr
        (Eventually.of_forall fun z hz => hz)
    have hP₁S : P₁ S = 0 := hac₁₀ hP₀S
    rw [← Measure.setLIntegral_rnDeriv hkl₁'.1,
      setLIntegral_eq_zero_iff' hS_meas (P₁.measurable_rnDeriv π₀).aemeasurable] at hP₁S
    filter_upwards [hP₁S, Measure.rnDeriv_lt_top P₀ π₀, Measure.rnDeriv_lt_top P₁ π₀] with
      z hzS hfin₀ hfin₁ hz0
    have hz0' : P₀.rnDeriv π₀ z = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hz0).resolve_right hfin₀.ne
    rw [hzS hz0', ENNReal.toReal_zero]
  let r₀ : α × β → ℝ := fun z => (P₀.rnDeriv π₀ z).toReal
  let r₁ : α × β → ℝ := fun z => (P₁.rnDeriv π₀ z).toReal
  let L : α × β → ℝ := fun z => (r₁ z - r₀ z) * Real.log (r₀ z)
  let U : α × β → ℝ := fun z => klFun (r₁ z) - klFun (r₀ z)
  let Q : ℝ → α × β → ℝ := fun t z => (klFun ((1 - t) * r₀ z + t * r₁ z) - klFun (r₀ z)) / t
  have hint_r₁_log : Integrable (fun z => r₁ z * Real.log (r₀ z)) π₀ := by
    have h := (integrable_rnDeriv_smul_iff hkl₁'.1).mpr hllr_int
    simpa only [smul_eq_mul, llr_def] using h
  have hint_r₀_log : Integrable (fun z => r₀ z * Real.log (r₀ z)) π₀ := by
    have h := (integrable_rnDeriv_smul_iff hkl₀'.1).mpr hkl₀'.2
    simpa only [smul_eq_mul, llr_def] using h
  have hint_L : Integrable L π₀ := by
    have hL_eq : L = fun z => r₁ z * Real.log (r₀ z) - r₀ z * Real.log (r₀ z) := by
      ext z; ring
    rw [hL_eq]; exact hint_r₁_log.sub hint_r₀_log
  have hint_U : Integrable U π₀ := hint_kl₁.sub hint_kl₀
  have hQ_meas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (Q t) π₀ := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t _ => ?_
    exact (((continuous_klFun.measurable.comp ((measurable_const.mul
      (P₀.measurable_rnDeriv π₀).ennreal_toReal).add
      (measurable_const.mul (P₁.measurable_rnDeriv π₀).ennreal_toReal))).sub
      (continuous_klFun.measurable.comp (P₀.measurable_rnDeriv π₀).ennreal_toReal)).div_const
      t).aestronglyMeasurable
  have hQ_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂π₀, ‖Q t z‖ ≤ ‖L z‖ + ‖U z‖ := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_
    filter_upwards [hr₀_eq] with z hrz
    have h0 : 0 ≤ r₀ z := ENNReal.toReal_nonneg
    have h1 : 0 ≤ r₁ z := ENNReal.toReal_nonneg
    have hlo_hi : L z ≤ Q t z ∧ Q t z ≤ U z := by
      rcases eq_or_lt_of_le h0 with hr0 | hr0_pos
      · have hr1 : r₁ z = 0 := hrz hr0.symm
        simp [Q, L, U, hr0.symm, hr1]
      · have hmix_nonneg : 0 ≤ (1 - t) * r₀ z + t * r₁ z :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) h0) (mul_nonneg ht.1.le h1)
        have hlo_ineq := klFun_tangent_ineq hr0_pos hmix_nonneg
        have hlo : L z ≤ Q t z := by
          dsimp only [Q]
          rw [le_div_iff₀' ht.1]
          have hsub : ((1 - t) * r₀ z + t * r₁ z - r₀ z) * Real.log (r₀ z) = t * L z := by
            dsimp only [L]; ring
          linarith
        have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr h1)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul] at hconv
        have hhi : Q t z ≤ U z := by
          dsimp only [Q]
          rw [div_le_iff₀ ht.1]
          dsimp only [U]; linarith
        exact ⟨hlo, hhi⟩
    simp only [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (L z), le_abs_self (U z),
      abs_nonneg (L z), abs_nonneg (U z), hlo_hi.1, hlo_hi.2]
  have hQ_lim : ∀ᵐ z ∂π₀, Tendsto (fun t => Q t z) (𝓝[>] 0) (nhds (L z)) := by
    filter_upwards [hr₀_eq] with z hrz
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ r₀ z) with hr0 | hr0_pos
    · have hr0' : r₀ z = 0 := hr0.symm
      have hr1 : r₁ z = 0 := hrz hr0'
      simp [Q, L, hr0', hr1]
    · have hlin : HasDerivAt (fun t : ℝ => (1 - t) * r₀ z + t * r₁ z) (r₁ z - r₀ z) 0 := by
        have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const
          (r₀ z)).add ((hasDerivAt_id 0).mul_const (r₁ z))
        convert h using 1
        · ext t; simp
        · ring
      have hkl0 : HasDerivAt klFun (Real.log (r₀ z)) ((1 - 0) * r₀ z + 0 * r₁ z) := by
        dsimp only [r₀] at hr0_pos ⊢
        convert hasDerivAt_klFun hr0_pos.ne'; simp
      have hcomp := hkl0.comp 0 hlin
      simp only [Function.comp_def] at hcomp
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
        (hcomp.hasDerivWithinAt (s := Set.Ioi 0))
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl),
        show Real.log (r₀ z) * (r₁ z - r₀ z) = L z by dsimp only [L]; ring] at hslope
      refine hslope.congr' (Eventually.of_forall fun t => ?_)
      simp [Q, slope_def_field]
  have htend_B_aux := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖L z‖ + ‖U z‖) hQ_meas hQ_bound (hint_L.norm.add hint_U.norm) hQ_lim
  have hL_int_eq : ∫ z, L z ∂π₀ = ∫ z, llr P₀ π₀ z ∂P₁ - ∫ z, llr P₀ π₀ z ∂P₀ := by
    have hL_fn : L = fun z => r₁ z * Real.log (r₀ z) - r₀ z * Real.log (r₀ z) := by ext z; ring
    rw [hL_fn, integral_sub hint_r₁_log hint_r₀_log]
    congr 1
    · change ∫ z, ((P₁.rnDeriv (μ.prod P₀.snd) z).toReal) • Real.log (r₀ z) ∂(μ.prod P₀.snd) =
          ∫ z, llr P₀ (μ.prod P₀.snd) z ∂P₁
      exact integral_rnDeriv_smul hkl₁'.1
    · change ∫ z, ((P₀.rnDeriv (μ.prod P₀.snd) z).toReal) • Real.log (r₀ z) ∂(μ.prod P₀.snd) =
          ∫ z, llr P₀ (μ.prod P₀.snd) z ∂P₀
      exact integral_rnDeriv_smul hkl₀'.1
  have hsplit : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((mutualInfo (P_t t)).toReal - (mutualInfo P₀).toReal) / t =
        ∫ z, Q t z ∂π₀ -
          (klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀).toReal / t := by
    refine Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_
    have hprob : IsProbabilityMeasure (P_t t) :=
      isProbabilityMeasure_jointMix P₀ P₁ ⟨ht.1.le, ht.2.le⟩
    have hfst_t : (P_t t).fst = μ := by
      dsimp only [P_t]
      rw [Measure.fst, map_jointMix P₀ P₁ measurable_fst t, ← Measure.fst, ← Measure.fst,
        hfst₀, hfst₁, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2.le) ht.1.le,
        sub_add_cancel, ENNReal.ofReal_one, one_smul]
    have hsnd_t : (P_t t).snd = ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁ := by
      dsimp only [P_t, ν₀, ν₁]
      rw [Measure.snd, map_jointMix P₀ P₁ measurable_snd t]
      rfl
    have hkl_t_top : klDiv (P_t t) π₀ ≠ ∞ := by
      have hsum_nn : Real.toNNReal (1 - t) + Real.toNNReal t = 1 :=
        NNReal.eq (by
          rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2.le),
            Real.coe_toNNReal _ ht.1.le, NNReal.coe_one]
          ring)
      have hconv := klDiv_smul_add_smul_le_add (μ₁ := P₀) (μ₂ := P₁) (ν₁ := π₀) (ν₂ := π₀)
        (a := Real.toNNReal (1 - t)) (b := Real.toNNReal t) hsum_nn
      rw [← add_smul, hsum_nn, one_smul] at hconv
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₀,
         ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁⟩) hconv
    have hchain_t := klDiv_fst_prod_eq_mutualInfo_add (P_t t) ν₀
    rw [hfst_t, hsnd_t] at hchain_t
    have hmi_fin : mutualInfo (P_t t) ≠ ∞ :=
      ne_top_of_le_ne_top hkl_t_top (hchain_t ▸ le_self_add)
    have hnu_fin : klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀ ≠ ∞ :=
      ne_top_of_le_ne_top hkl_t_top (hchain_t ▸ le_add_self)
    have hreal_t : (klDiv (P_t t) π₀).toReal =
        (mutualInfo (P_t t)).toReal +
          (klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀).toReal := by
      rw [hchain_t, ENNReal.toReal_add hmi_fin hnu_fin]
    have hac_t : P_t t ≪ π₀ := (klDiv_ne_top_iff.mp hkl_t_top).1
    have hc1 : ENNReal.ofReal (1 - t) • P₀ = Real.toNNReal (1 - t) • P₀ := rfl
    have hc2 : ENNReal.ofReal t • P₁ = Real.toNNReal t • P₁ := rfl
    have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • P₀) := by rw [hc1]; infer_instance
    have : IsFiniteMeasure (ENNReal.ofReal t • P₁) := by rw [hc2]; infer_instance
    have hrn_t : (P_t t).rnDeriv π₀ =ᵐ[π₀]
        fun z => ENNReal.ofReal (1 - t) * P₀.rnDeriv π₀ z + ENNReal.ofReal t * P₁.rnDeriv π₀ z := by
      have h1 := Measure.rnDeriv_add (ENNReal.ofReal (1 - t) • P₀) (ENNReal.ofReal t • P₁) π₀
      have h2 := hc1.symm ▸ Measure.rnDeriv_smul_left P₀ π₀ (Real.toNNReal (1 - t))
      have h3 := hc2.symm ▸ Measure.rnDeriv_smul_left P₁ π₀ (Real.toNNReal t)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [hz1, Pi.add_apply, hz2, hz3, Pi.smul_apply, Pi.smul_apply]
      rfl
    have hkl_int_t : (klDiv (P_t t) π₀).toReal - (klDiv P₀ π₀).toReal =
        ∫ z, (klFun ((1 - t) * r₀ z + t * r₁ z) - klFun (r₀ z)) ∂π₀ := by
      rw [toReal_klDiv_eq_integral_klFun hac_t, toReal_klDiv_eq_integral_klFun hkl₀'.1]
      have hint_t : Integrable (fun z => klFun (((P_t t).rnDeriv π₀ z).toReal)) π₀ :=
        (integrable_klFun_rnDeriv_iff hac_t).mpr (klDiv_ne_top_iff.mp hkl_t_top).2
      rw [← integral_sub hint_t hint_kl₀]
      refine integral_congr_ae ?_
      filter_upwards [hrn_t, Measure.rnDeriv_lt_top P₀ π₀, Measure.rnDeriv_lt_top P₁ π₀] with
        z hz hfin₀ hfin₁
      rw [hz, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le), ENNReal.toReal_ofReal ht.1.le]
    rw [← hkl₀_mi, show (mutualInfo (P_t t)).toReal = (klDiv (P_t t) π₀).toReal -
      (klDiv (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) ν₀).toReal by linarith,
      sub_right_comm, sub_div, hkl_int_t, ← integral_div]
  rw [← hL_int_eq]
  have htend_full := htend_B_aux.sub (klDiv_mixture_rightDeriv_zero ν₀ ν₁ hkl_ν₁)
  rw [sub_zero] at htend_full
  exact htend_full.congr' (hsplit.mono fun t ht => ht.symm)

private lemma klFun_le_of_le_mul {x y M : ℝ} (hx : 0 ≤ x) (hM : 1 ≤ M) (hxy : x ≤ M * y) :
    klFun x ≤ 1 + M * klFun y + M * (Real.log M + 1) * y := by
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (hx.trans hxy) (by positivity)
  have hkl_y : 0 ≤ klFun y := klFun_nonneg hy
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  rcases le_or_gt x 1 with hx1 | hx1
  · have hklx : klFun x ≤ 1 - x := by
      have h := convexOn_klFun.2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr zero_le_one)
        (sub_nonneg.mpr hx1) hx (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, klFun_zero, klFun_one] at h
      convert h using 2; ring
    have hextra : 0 ≤ M * klFun y + M * (Real.log M + 1) * y := by positivity
    linarith
  · have hMy_pos : 1 < M * y := hx1.trans_le hxy
    have hy_pos : 0 < y := pos_of_mul_pos_right (zero_lt_one.trans hMy_pos) (by positivity)
    have hklx : klFun x ≤ x * Real.log (M * y) := by
      rw [klFun_apply]
      have hlog_le : Real.log x ≤ Real.log (M * y) := Real.log_le_log (zero_lt_one.trans hx1) hxy
      nlinarith [hx]
    have hlogMy_nn : 0 ≤ Real.log (M * y) := Real.log_nonneg hMy_pos.le
    have hxlog : x * Real.log (M * y) ≤ (M * y) * Real.log (M * y) :=
      mul_le_mul_of_nonneg_right hxy hlogMy_nn
    have hlogmul : (M * y) * Real.log (M * y) = (M * y) * (Real.log M + Real.log y) := by
      rw [Real.log_mul (by positivity) hy_pos.ne']
    have hylog : y * Real.log y = klFun y + y - 1 := by rw [klFun_apply]; ring
    have hbound : (M * y) * (Real.log M + Real.log y) =
        M * klFun y + M * Real.log M * y + M * y - M := by
      calc (M * y) * (Real.log M + Real.log y)
          = M * (y * Real.log y) + M * Real.log M * y := by ring
        _ = M * (klFun y + y - 1) + M * Real.log M * y := by rw [hylog]
        _ = M * klFun y + M * Real.log M * y + M * y - M := by ring
    calc klFun x ≤ x * Real.log (M * y) := hklx
      _ ≤ (M * y) * Real.log (M * y) := hxlog
      _ = (M * y) * (Real.log M + Real.log y) := hlogmul
      _ = M * klFun y + M * Real.log M * y + M * y - M := hbound
      _ ≤ 1 + M * klFun y + M * (Real.log M + 1) * y := by linarith

/-- **Bounded-ratio Gâteaux differentiability corollary**: When two Markov channels `κ₀, κ₁`
satisfy `causalMutualInfo μ κ₀ ≠ ∞` and the bounded Radon–Nikodym ratio condition
`jointMeasure μ κ₁ ≤ ENNReal.ofReal C • jointMeasure μ κ₀`, all auxiliary regularity hypotheses
(`P₁ ≪ P₀`, `klDiv P₁ π₀ ≠ ∞`, `Integrable (llr P₀ π₀) P₁`) are automatically discharged and
the directional derivative of `t ↦ (mutualInfo ((1 - t) • P₀ + t • P₁)).toReal` at `t = 0⁺`
equals `∫ z, llr P₀ (μ × ν₀) z ∂P₁ - (causalMutualInfo μ κ₀).toReal`. -/
theorem causalMutualInfo_gateaux_of_boundedRatio
    {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ₀ κ₁ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hfin₀ : causalMutualInfo μ κ₀ ≠ ∞)
    {C : ℝ} (_hC : 0 ≤ C) (hratio : jointMeasure μ κ₁ ≤ ENNReal.ofReal C • jointMeasure μ κ₀) :
    let P₀ := jointMeasure μ κ₀
    let P₁ := jointMeasure μ κ₁
    let π₀ := productMeasure μ κ₀
    Tendsto (fun t : ℝ =>
      ((mutualInfo (ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁)).toReal -
        (causalMutualInfo μ κ₀).toReal) / t)
      (𝓝[>] 0)
      (nhds (∫ z, llr P₀ π₀ z ∂P₁ - (causalMutualInfo μ κ₀).toReal)) := by
  intro P₀ P₁ π₀
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    dsimp only [P₀]; rw [jointMeasure_def]; infer_instance
  have hP₁_prob : IsProbabilityMeasure P₁ := by
    dsimp only [P₁]; rw [jointMeasure_def]; infer_instance
  have hfst₀ : P₀.fst = μ := jointMeasure_fst μ κ₀
  have hfst₁ : P₁.fst = μ := jointMeasure_fst μ κ₁
  have hπ₀_eq : π₀ = μ.prod P₀.snd := by
    dsimp only [π₀, P₀]; rw [productMeasure_def, jointMeasure_snd]
  have hkl₀ : klDiv P₀ (μ.prod P₀.snd) ≠ ∞ := by
    rw [← hπ₀_eq, ← causalMutualInfo_def]; exact hfin₀
  have hac₁₀ : P₁ ≪ P₀ := Measure.AbsolutelyContinuous.mk fun s _ hs => by
    have h := hratio s
    rw [smul_apply, hs, smul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  have hkl₀' := klDiv_ne_top_iff.mp hkl₀
  have hllr_int : Integrable (llr P₀ (μ.prod P₀.snd)) P₁ :=
    (hkl₀'.2.smul_measure ENNReal.ofReal_ne_top).mono_measure hratio
  have hac₁ : P₁ ≪ μ.prod P₀.snd := hac₁₀.trans hkl₀'.1
  have hkl₁ : klDiv P₁ (μ.prod P₀.snd) ≠ ∞ := by
    rw [klDiv_ne_top_iff]
    refine ⟨hac₁, (integrable_klFun_rnDeriv_iff hac₁).mp ?_⟩
    let M : ℝ := max C 1
    have hM1 : 1 ≤ M := le_max_right C 1
    have hint_kl₀ : Integrable (fun z => klFun (P₀.rnDeriv (μ.prod P₀.snd) z).toReal)
        (μ.prod P₀.snd) := (integrable_klFun_rnDeriv_iff hkl₀'.1).mpr hkl₀'.2
    have hint_r₀ : Integrable (fun z => (P₀.rnDeriv (μ.prod P₀.snd) z).toReal) (μ.prod P₀.snd) :=
      by simpa using (integrable_rnDeriv_smul_iff hkl₀'.1).mpr (integrable_const (1 : ℝ))
    have hint_bound : Integrable (fun z => 1 + M * klFun (P₀.rnDeriv (μ.prod P₀.snd) z).toReal +
        M * (Real.log M + 1) * (P₀.rnDeriv (μ.prod P₀.snd) z).toReal) (μ.prod P₀.snd) :=
      ((integrable_const 1).add (hint_kl₀.const_mul M)).add
        (hint_r₀.const_mul (M * (Real.log M + 1)))
    have hrn_le : P₁.rnDeriv (μ.prod P₀.snd) ≤ᵐ[μ.prod P₀.snd]
        ENNReal.ofReal M • P₀.rnDeriv (μ.prod P₀.snd) := by
      let E : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
        {z | ENNReal.ofReal M * P₀.rnDeriv (μ.prod P₀.snd) z < P₁.rnDeriv (μ.prod P₀.snd) z}
      have hE_meas : MeasurableSet E :=
        measurableSet_lt ((measurable_const.mul (P₀.measurable_rnDeriv _)))
          (P₁.measurable_rnDeriv _)
      have hle_M : P₁ ≤ ENNReal.ofReal M • P₀ :=
        Measure.le_iff'.mpr fun s => (hratio s).trans (by
          simp only [smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left C 1)) bot_le)
      have hle_int : ∫⁻ z in E, P₁.rnDeriv (μ.prod P₀.snd) z ∂(μ.prod P₀.snd) ≤
          ∫⁻ z in E, ENNReal.ofReal M * P₀.rnDeriv (μ.prod P₀.snd) z ∂(μ.prod P₀.snd) := by
        rw [Measure.setLIntegral_rnDeriv hac₁, lintegral_const_mul _ (P₀.measurable_rnDeriv _),
          Measure.setLIntegral_rnDeriv hkl₀'.1]
        exact hle_M E
      have hdiff_zero :
          ∫⁻ z in E, (P₁.rnDeriv (μ.prod P₀.snd) z -
            ENNReal.ofReal M * P₀.rnDeriv (μ.prod P₀.snd) z) ∂(μ.prod P₀.snd) = 0 := by
        have hfin_int :
            ∫⁻ z in E, ENNReal.ofReal M * P₀.rnDeriv (μ.prod P₀.snd) z ∂(μ.prod P₀.snd) ≠ ∞ := by
          rw [lintegral_const_mul _ (P₀.measurable_rnDeriv _),
            Measure.setLIntegral_rnDeriv hkl₀'.1]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
        rw [lintegral_sub (g := fun z => ENNReal.ofReal M * P₀.rnDeriv (μ.prod P₀.snd) z)
          (measurable_const.mul (P₀.measurable_rnDeriv _)) hfin_int
          ((ae_restrict_mem hE_meas).mono fun z hz => (hz : ENNReal.ofReal M * _ < _).le)]
        exact tsub_eq_zero_of_le hle_int
      have hdiff_ae := (setLIntegral_eq_zero_iff' hE_meas
        ((P₁.measurable_rnDeriv _).sub (measurable_const.mul
          (P₀.measurable_rnDeriv _))).aemeasurable).mp hdiff_zero
      filter_upwards [hdiff_ae] with z hz
      by_contra hlt
      push Not at hlt
      exact absurd (hz hlt) (tsub_pos_of_lt hlt).ne'
    refine hint_bound.mono' (continuous_klFun.measurable.comp
      (P₁.measurable_rnDeriv _).ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [hrn_le, Measure.rnDeriv_lt_top P₀ (μ.prod P₀.snd),
      Measure.rnDeriv_lt_top P₁ (μ.prod P₀.snd)] with z hz hfin₀' hfin₁'
    have hle_real : (P₁.rnDeriv (μ.prod P₀.snd) z).toReal ≤
        M * (P₀.rnDeriv (μ.prod P₀.snd) z).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀'.ne) hz
      simpa only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (le_trans zero_le_one hM1)] using h1
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact klFun_le_of_le_mul ENNReal.toReal_nonneg hM1 hle_real
  have hmain := causalMutualInfo_rightDeriv μ P₀ P₁ hfst₀ hfst₁ hkl₀ hac₁₀ hkl₁ hllr_int
  have hmi₀ : (mutualInfo P₀).toReal = (causalMutualInfo μ κ₀).toReal := by
    rw [causalMutualInfo_def, productMeasure_def, mutualInfo_def]
    rw [hfst₀, jointMeasure_snd μ κ₀]
  have hint_P₀ : ∫ z, llr P₀ π₀ z ∂P₀ = (causalMutualInfo μ κ₀).toReal := by
    rw [hπ₀_eq, ← hfst₀]
    have heq := toReal_klDiv (hfst₀.symm ▸ hkl₀'.1) (hfst₀.symm ▸ hkl₀'.2)
    simp only [probReal_univ, add_sub_cancel_right] at heq
    rw [← heq, causalMutualInfo_def, productMeasure_def, hfst₀, jointMeasure_snd μ κ₀]
  rw [← hπ₀_eq] at hmain
  rw [hmi₀, hint_P₀] at hmain
  exact hmain

end GateauxRepair

section LagrangianDuality

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- Real-valued **causal rate-distortion Lagrangian**
$\mathcal{L}(\mu, \rho, D, s, \kappa) = \frac{1}{n+1} \mathbb{I}(\mu, \kappa) -
s (\mathbb{E}[d_{0,n}(X^n, Y^n)] - D)$ (corresponding to Eq. (13), `ex13`). -/
noncomputable def causalLagrangian {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D s : ℝ)
    (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) : ℝ :=
  (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) - s * (expectedDistortion μ κ ρ - D)

theorem causalLagrangian_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D s : ℝ)
    (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :
    causalLagrangian μ ρ D s κ =
      (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) - s * (expectedDistortion μ κ ρ - D) := by
  unfold causalLagrangian; rfl

/-- Domain of well-defined finite-information and integrable-distortion causal channels
for Eq. (13). -/
def causalLagrangianDomain {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    Set (Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) :=
  {κ ∈ CausalChannelSet 𝒳 𝒴 n |
    causalMutualInfo μ κ ≠ ∞ ∧
    Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
      (jointMeasure μ κ)}

theorem mem_causalLagrangianDomain_iff {n : ℕ} {μ : Measure (PrefixSpace 𝒳 n)}
    {ρ : DistortionSeq 𝒳 𝒴 n} {κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)} :
    κ ∈ causalLagrangianDomain μ ρ ↔
      κ ∈ CausalChannelSet 𝒳 𝒴 n ∧
      causalMutualInfo μ κ ≠ ∞ ∧
      Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
        (jointMeasure μ κ) := by
  unfold causalLagrangianDomain; rfl

/-- Under nonnegative step distortions, `causalLagrangian μ ρ D s` is bounded below on
`causalLagrangianDomain μ ρ` for every `s ≤ 0`. -/
theorem bddBelow_causalLagrangian_of_nonneg {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ : ∀ i x y, 0 ≤ ρ i x y) (D : ℝ) {s : ℝ} (hs : s ≤ 0) :
    BddBelow (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) := by
  refine ⟨s * D, ?_⟩
  rintro _ ⟨κ, _, rfl⟩
  rw [causalLagrangian_def]
  have hmi : 0 ≤ (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hexp : 0 ≤ expectedDistortion μ κ ρ := by
    rw [expectedDistortion_def]
    simp_rw [avgDistortion_def]
    refine integral_nonneg fun z => div_nonneg ?_ (by positivity)
    rw [totalDistortion_def]
    exact Finset.sum_nonneg fun i _ => hρ i _ _
  nlinarith [mul_nonneg (neg_nonneg.mpr hs) hexp]

/-- **Weak Lagrangian duality (Eq. 13)**: For any `s ≤ 0` and any feasible kernel
`κ ∈ feasibleCausalKernels μ ρ D` with finite mutual information, the Lagrangian infimum over
`causalLagrangianDomain μ ρ` is at most `(causalMutualInfo μ κ).toReal / (n + 1 : ℝ)`. -/
theorem causalInfoRateDistortion_dual_le {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    {κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ : κ ∈ feasibleCausalKernels μ ρ D) (hfin : causalMutualInfo μ κ ≠ ∞) :
    sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) ≤
      (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) := by
  by_cases hbb : BddBelow (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ)
  · rw [mem_feasibleCausalKernels_iff] at hκ
    have hdom : κ ∈ causalLagrangianDomain μ ρ :=
      (mem_causalLagrangianDomain_iff).mpr ⟨hκ.1, hfin, hκ.2.1⟩
    refine (csInf_le hbb ⟨κ, hdom, rfl⟩).trans ?_
    rw [causalLagrangian_def]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hs) (sub_nonpos.mpr hκ.2.2)]
  · rw [Real.sInf_of_not_bddBelow hbb]
    exact div_nonneg ENNReal.toReal_nonneg (by positivity)

/-- **Strong Lagrangian duality and dual attainment (Eq. 13, `ex13`)**: On standard Borel
nonempty reproduction alphabets satisfying the Slater condition (some causal channel achieves
finite mutual information and strict distortion `< D`), we have
`(causalInfoRateDistortion μ ρ D).toReal = sup_{s ≤ 0} inf_{κ ∈ K} L(μ, ρ, D, s, κ)`, and the
supremum is attained at some optimal dual multiplier `s* ≤ 0`. -/
theorem causalInfoRateDistortion_eq_iSup_dual [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒴 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) {D : ℝ}
    (hslater : ∃ κ' ∈ CausalChannelSet 𝒳 𝒴 n,
      Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
        (jointMeasure μ κ') ∧
      expectedDistortion μ κ' ρ < D ∧ causalMutualInfo μ κ' ≠ ∞) :
    (causalInfoRateDistortion μ ρ D).toReal =
      sSup {v : ℝ | ∃ s ≤ 0, v = sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ)} ∧
    ∃ s ≤ 0, sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) =
      (causalInfoRateDistortion μ ρ D).toReal := by
  rcases hslater with ⟨κ', hκ'_chan, hκ'_int, hκ'_dist, hκ'_fin⟩
  have hκ'_feas : κ' ∈ feasibleCausalKernels μ ρ D :=
    (mem_feasibleCausalKernels_iff).mpr ⟨hκ'_chan, hκ'_int, hκ'_dist.le⟩
  have hR_fin : causalInfoRateDistortion μ ρ D ≠ ∞ := by
    rw [causalInfoRateDistortion_def]
    refine ne_top_of_le_ne_top (ENNReal.div_ne_top hκ'_fin (by simp))
      (iInf_le_of_le κ' (iInf_le_of_le hκ'_feas le_rfl))
  let S : Set ℝ :=
    {D' : ℝ | (feasibleCausalKernels μ ρ D').Nonempty ∧ causalInfoRateDistortion μ ρ D' ≠ ∞}
  let φ : ℝ → ℝ := fun D' => (causalInfoRateDistortion μ ρ D').toReal
  have hconv : ConvexOn ℝ S φ := convexOn_toReal_causalInfoRateDistortion μ ρ
  let D₀ : ℝ := expectedDistortion μ κ' ρ
  have hIci_sub : Set.Ici D₀ ⊆ S := by
    intro D' hD'
    have hfeas' : κ' ∈ feasibleCausalKernels μ ρ D' :=
      (mem_feasibleCausalKernels_iff).mpr ⟨hκ'_chan, hκ'_int, hD'⟩
    refine ⟨⟨κ', hfeas'⟩, ?_⟩
    rw [causalInfoRateDistortion_def]
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top hκ'_fin (by simp))
      (iInf_le_of_le κ' (iInf_le_of_le hfeas' le_rfl))
  have hD_int : D ∈ interior S := by
    refine mem_interior.mpr ⟨Set.Ioi D₀, fun y hy => hIci_sub (le_of_lt hy), isOpen_Ioi, hκ'_dist⟩
  let sStar : ℝ := derivWithin φ (Set.Ioi D) D
  have hsStar_le : sStar ≤ 0 := by
    have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hD_int
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hanti : ∀ᶠ y in 𝓝[>] D, slope φ D y ≤ 0 := by
      refine Eventually.mono (Ioo_mem_nhdsGT (lt_add_one D)) fun y hy => ?_
      rw [slope_def_field]
      have hyS : y ∈ S := hIci_sub (hκ'_dist.le.trans hy.1.le)
      have hle_enn := causalInfoRateDistortion_antitone μ ρ hy.1.le
      have hle : φ y ≤ φ D := ENNReal.toReal_mono hR_fin hle_enn
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hy.1).le
    have hsub_mem : Set.Ioi D \ {D} = Set.Ioi D :=
      Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)
    rw [hsub_mem] at hslope
    exact le_of_tendsto hslope hanti
  have hsup_ineq : ∀ D' ∈ S, φ D + sStar * (D' - D) ≤ φ D' := by
    intro D' hD'
    rcases lt_trichotomy D' D with hlt | rfl | hgt
    · have hle_ld := hconv.slope_le_leftDeriv_of_mem_interior hD' hD_int hlt
      have hld_rd := hconv.leftDeriv_le_rightDeriv_of_mem_interior hD_int
      have hslope_le : slope φ D' D ≤ sStar := hle_ld.trans hld_rd
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hslope_le
      linarith
    · simp
    · have hrd_le := hconv.rightDeriv_le_slope_of_mem_interior hD_int hD' hgt
      change sStar ≤ slope φ D D' at hrd_le
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hrd_le
      linarith
  have hκ_dom : ∀ κ ∈ causalLagrangianDomain μ ρ, φ D ≤ causalLagrangian μ ρ D sStar κ := by
    intro κ hκ
    rw [mem_causalLagrangianDomain_iff] at hκ
    let D' := expectedDistortion μ κ ρ
    have hκ_feas' : κ ∈ feasibleCausalKernels μ ρ D' :=
      (mem_feasibleCausalKernels_iff).mpr ⟨hκ.1, hκ.2.2, le_rfl⟩
    have hD'_R_fin : causalInfoRateDistortion μ ρ D' ≠ ∞ := by
      rw [causalInfoRateDistortion_def]
      exact ne_top_of_le_ne_top (ENNReal.div_ne_top hκ.2.1 (by simp))
        (iInf_le_of_le κ (iInf_le_of_le hκ_feas' le_rfl))
    have hD'_mem : D' ∈ S := ⟨⟨κ, hκ_feas'⟩, hD'_R_fin⟩
    have hφ_le : φ D' ≤ (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) := by
      have hle_enn : causalInfoRateDistortion μ ρ D' ≤ causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) := by
        rw [causalInfoRateDistortion_def]
        exact iInf_le_of_le κ (iInf_le_of_le hκ_feas' le_rfl)
      have hle_r := ENNReal.toReal_mono (ENNReal.div_ne_top hκ.2.1 (by simp)) hle_enn
      rw [ENNReal.toReal_div, show (n + 1 : ℝ≥0∞).toReal = (n + 1 : ℝ) by norm_cast] at hle_r
      exact hle_r
    have htan := hsup_ineq D' hD'_mem
    rw [causalLagrangian_def]
    linarith
  have hκ'_dom : κ' ∈ causalLagrangianDomain μ ρ :=
    (mem_causalLagrangianDomain_iff).mpr ⟨hκ'_chan, hκ'_fin, hκ'_int⟩
  have hge_sStar : φ D ≤ sInf (causalLagrangian μ ρ D sStar '' causalLagrangianDomain μ ρ) := by
    refine le_csInf ⟨causalLagrangian μ ρ D sStar κ', κ', hκ'_dom, rfl⟩ ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hκ_dom κ hκ
  have hweak_all : ∀ s ≤ 0,
      sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) ≤ φ D := by
    intro s hs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hφ_nonneg : 0 ≤ φ D := ENNReal.toReal_nonneg
    have hlt_R : causalInfoRateDistortion μ ρ D < ENNReal.ofReal (φ D + ε) := by
      rw [← ENNReal.ofReal_toReal hR_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [causalInfoRateDistortion_def] at hlt_R
    rcases iInf_lt_iff.mp hlt_R with ⟨κ, hκ_lt⟩
    rcases iInf_lt_iff.mp hκ_lt with ⟨hκ_feas, hmi_lt⟩
    have hmi_div_fin : causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) ≠ ∞ :=
      (hmi_lt.trans ENNReal.ofReal_lt_top).ne
    have hmi_fin : causalMutualInfo μ κ ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_div] at hmi_div_fin
      simp at hmi_div_fin
    have hle_real : (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) ≤ φ D + ε := by
      have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_lt.le
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith),
        show (n + 1 : ℝ≥0∞).toReal = (n + 1 : ℝ) by norm_cast] at hmono
      exact hmono
    exact (causalInfoRateDistortion_dual_le μ ρ D hs hκ_feas hmi_fin).trans hle_real
  have hs_att : sInf (causalLagrangian μ ρ D sStar '' causalLagrangianDomain μ ρ) = φ D :=
    le_antisymm (hweak_all sStar hsStar_le) hge_sStar
  refine ⟨?_, ⟨sStar, hsStar_le, hs_att⟩⟩
  let S_dual : Set ℝ :=
    {v : ℝ | ∃ s ≤ 0, v = sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ)}
  have hne_dual : S_dual.Nonempty := ⟨_, sStar, hsStar_le, rfl⟩
  have hbb_dual : BddAbove S_dual :=
    ⟨φ D, fun v hv => by rcases hv with ⟨s, hs, rfl⟩; exact hweak_all s hs⟩
  refine le_antisymm ?_
    (csSup_le hne_dual fun v hv => by rcases hv with ⟨s, hs, rfl⟩; exact hweak_all s hs)
  exact le_csSup hbb_dual ⟨sStar, hsStar_le, hs_att.symm⟩

/-- For any reproduction point `yStar` whose induced deterministic distortion is integrable under
`μ` (with jointly measurable step distortions `ρ`), the deterministic channel
`causalConvolve (diracCausalKernelSeq yStar)` belongs to `causalLagrangianDomain μ ρ` and has zero
causal mutual information. -/
theorem exists_zero_mutualInfo_mem_causalLagrangianDomain {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hdet : ∃ yStar : PrefixSpace 𝒴 n,
      Integrable (fun x : PrefixSpace 𝒳 n => avgDistortion ρ x yStar) μ) :
    ∃ κ₀ ∈ causalLagrangianDomain μ ρ, causalMutualInfo μ κ₀ = 0 := by
  rcases hdet with ⟨yStar, hy⟩
  let κ₀ := causalConvolve (diracCausalKernelSeq (𝒳 := 𝒳) yStar)
  have hmarkov : ∀ i, IsMarkovKernel (diracCausalKernelSeq (𝒳 := 𝒳) yStar i) := fun i => by
    rw [diracCausalKernelSeq_apply]; infer_instance
  have hκ₀_mem : κ₀ ∈ CausalChannelSet 𝒳 𝒴 n := causalConvolve_mem_causalChannelSet _
  have hκ₀_eq :
      κ₀ = Kernel.const (PrefixSpace 𝒳 n) (Measure.pi fun i => Measure.dirac (yStar i)) := by
    dsimp only [κ₀]
    have hdirac_eq : diracCausalKernelSeq (𝒳 := 𝒳) yStar =
        constCausalKernelSeq (𝒳 := 𝒳) (fun i => Measure.dirac (yStar i)) := by
      funext i
      rw [diracCausalKernelSeq_apply, constCausalKernelSeq_apply]
    rw [hdirac_eq]
    exact causalConvolve_constCausalKernelSeq (𝒳 := 𝒳) (fun i => Measure.dirac (yStar i))
  have hpi_dirac :
      Measure.pi (fun i : Fin (n + 1) => Measure.dirac (yStar i)) = Measure.dirac yStar := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hmem : yStar ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ => by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i trivial),
          Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_univ_pi, not_forall] at hmem
      rcases hmem with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm
  have hm_pair : Measurable (fun x : PrefixSpace 𝒳 n => (x, yStar)) :=
    measurable_id.prodMk measurable_const
  have hjoint : jointMeasure μ κ₀ = μ.map (fun x => (x, yStar)) := by
    rw [jointMeasure_def, hκ₀_eq, hpi_dirac]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hm_pair hs,
      ← lintegral_indicator_one (hm_pair hs)]
    refine lintegral_congr fun x => ?_
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    rfl
  have havg_meas :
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
  have hint :
      Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
        (jointMeasure μ κ₀) := by
    rw [hjoint, integrable_map_measure havg_meas.aestronglyMeasurable hm_pair.aemeasurable]
    exact hy
  have hdirac_eq : diracCausalKernelSeq (𝒳 := 𝒳) yStar =
      constCausalKernelSeq (𝒳 := 𝒳) (fun i => Measure.dirac (yStar i)) := by
    funext i
    rw [diracCausalKernelSeq_apply, constCausalKernelSeq_apply]
  have hmi : causalMutualInfo μ κ₀ = 0 := by
    dsimp only [κ₀]
    rw [hdirac_eq]
    exact causalMutualInfo_causalConvolve_constCausalKernelSeq μ _
  exact ⟨κ₀, (mem_causalLagrangianDomain_iff).mpr ⟨hκ₀_mem, hmi ▸ ENNReal.zero_ne_top, hint⟩, hmi⟩

/-- **Complementary slackness for Eq. (13)**: Whenever `0 < R_{0,n}^c(D) < ∞` and a dual-attaining
multiplier `s ≤ 0` exists (assuming a zero-mutual-information reference channel in
`causalLagrangianDomain μ ρ`), we have `s < 0`, and every optimal feasible causal channel
`κ* ∈ feasibleCausalKernels μ ρ D` attains equality in the distortion constraint
`expectedDistortion μ κ* ρ = D`. -/
theorem dual_neg_and_distortion_eq_of_pos {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) {D s : ℝ}
    (hpos : 0 < causalInfoRateDistortion μ ρ D)
    (hfin : causalInfoRateDistortion μ ρ D ≠ ∞)
    (hzero : ∃ κ₀ ∈ causalLagrangianDomain μ ρ, causalMutualInfo μ κ₀ = 0)
    (hs_le : s ≤ 0)
    (hs_eq : sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) =
      (causalInfoRateDistortion μ ρ D).toReal) :
    s < 0 ∧
      ∀ κ ∈ feasibleCausalKernels μ ρ D,
        causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) = causalInfoRateDistortion μ ρ D →
        expectedDistortion μ κ ρ = D := by
  have hR_pos : 0 < (causalInfoRateDistortion μ ρ D).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  have hs_neg : s < 0 := by
    refine lt_of_le_of_ne hs_le ?_
    rintro rfl
    rcases hzero with ⟨κ₀, hκ₀, hmi₀⟩
    have hbb0 : BddBelow (causalLagrangian μ ρ D 0 '' causalLagrangianDomain μ ρ) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨κ, _, rfl⟩
      rw [causalLagrangian_def, zero_mul, sub_zero]
      exact div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hle0 : sInf (causalLagrangian μ ρ D 0 '' causalLagrangianDomain μ ρ) ≤
        causalLagrangian μ ρ D 0 κ₀ :=
      csInf_le hbb0 ⟨κ₀, hκ₀, rfl⟩
    rw [causalLagrangian_def, hmi₀, ENNReal.toReal_zero, zero_div, zero_mul, sub_zero,
      hs_eq] at hle0
    linarith
  refine ⟨hs_neg, fun κ hκ hopt => ?_⟩
  have hbb_s : BddBelow (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) := by
    by_contra hnot
    rw [Real.sInf_of_not_bddBelow hnot] at hs_eq
    linarith
  rw [mem_feasibleCausalKernels_iff] at hκ
  have hκ_div_fin : causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) ≠ ∞ := hopt ▸ hfin
  have hκ_fin : causalMutualInfo μ κ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_div] at hκ_div_fin
    simp at hκ_div_fin
  have hκ_dom : κ ∈ causalLagrangianDomain μ ρ :=
    (mem_causalLagrangianDomain_iff).mpr ⟨hκ.1, hκ_fin, hκ.2.1⟩
  have hle_lag : sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) ≤
      causalLagrangian μ ρ D s κ :=
    csInf_le hbb_s ⟨κ, hκ_dom, rfl⟩
  have hmi_real : (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) =
      (causalInfoRateDistortion μ ρ D).toReal := by
    have h := congrArg ENNReal.toReal hopt
    rw [ENNReal.toReal_div, show (n + 1 : ℝ≥0∞).toReal = (n + 1 : ℝ) by norm_cast] at h
    exact h
  rw [hs_eq, causalLagrangian_def, hmi_real] at hle_lag
  have hmul_le : s * (expectedDistortion μ κ ρ - D) ≤ 0 := by linarith
  have hmul_ge : 0 ≤ s * (expectedDistortion μ κ ρ - D) :=
    mul_nonneg_of_nonpos_of_nonpos hs_neg.le (sub_nonpos.mpr hκ.2.2)
  have hmul_zero : s * (expectedDistortion μ κ ρ - D) = 0 := le_antisymm hmul_le hmul_ge
  have hdiff_zero : expectedDistortion μ κ ρ - D = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_left hs_neg.ne
  linarith

end LagrangianDuality

end Papers.arxiv_1202_0895

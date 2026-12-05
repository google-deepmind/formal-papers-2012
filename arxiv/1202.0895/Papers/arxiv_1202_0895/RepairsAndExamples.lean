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
public import Papers.arxiv_1202_0895.CodingTheorem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Counterexample to Unguarded Lemma 2.3 `(3) → (1)` and Repaired Non-Causal Coding Theorem

This module provides the complementary counterexample and repair results for
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`):

1. **Counterexample to unguarded Lemma 2.3 `(3) → (1)`** (`causalMarkov_uncond_false`):
   On Polish alphabets $\mathcal{X}_t = \mathcal{Y}_t = \mathbb{R}$ at horizon $n = 1$ with
   i.i.d. uniform $[0, 1]$ source $X = (X_0, X_1)$ and deterministic anti-causal swap channel
   $Y_0 = X_1, Y_1 = X_0$, the directed information satisfies $I(X^1 \to Y^1) = \infty$, so
   $I(X^1; Y^1) = I(X^1 \to Y^1) = \infty$ holds vacuously as $\infty = \infty$, yet the channel
   is not causal (`causalMarkov_tfae_of_directedInfo_ne_top` strictly requires
   $I(X^n \to Y^n) \ne \infty$).
2. **Repaired Positive Coding Theorem for Theorem 2.11** (`NonCausalCode`,
   `nonCausalSourceCodingTheorem_of_isStableSource`):
   Dropping the causality constraint from `CausalCode` yields general block codes `NonCausalCode`
   for which random codebook generation against the output marginal $\nu_{0,n}$ achieves every
   rate $R > R^c(D)$ on stable sources with uniformly bounded measurable distortion.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Real Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section CausalMarkovCounterexample

private noncomputable def intervalZeroOneMeasure : Measure ℝ :=
  Measure.restrict volume (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasure_intervalZeroOneMeasure :
    IsProbabilityMeasure intervalZeroOneMeasure := by
  refine ⟨?_⟩
  rw [intervalZeroOneMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma intervalZeroOneMeasure_singleton (y : ℝ) : intervalZeroOneMeasure {y} = 0 := by
  have hle : intervalZeroOneMeasure {y} ≤ volume {y} :=
    Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) {y}
  rw [Real.volume_singleton] at hle
  exact le_antisymm hle bot_le

private noncomputable def swapSourceMeasure : Measure (PrefixSpace (fun _ => ℝ) 1) :=
  Measure.pi (fun _ : Fin 2 => intervalZeroOneMeasure)

private instance instIsProbabilityMeasure_swapSourceMeasure :
    IsProbabilityMeasure swapSourceMeasure := by
  rw [swapSourceMeasure]; infer_instance

private def swapPrefix (x : PrefixSpace (fun _ => ℝ) 1) : PrefixSpace (fun _ => ℝ) 1 :=
  fun i => if i = 0 then x 1 else x 0

private lemma measurable_swapPrefix : Measurable swapPrefix := by
  refine Measurable.of_eval fun i => ?_
  dsimp only [swapPrefix]
  split_ifs <;> exact measurable_pi_apply _

private noncomputable def swapChannel :
    Kernel (PrefixSpace (fun _ => ℝ) 1) (PrefixSpace (fun _ => ℝ) 1) :=
  Kernel.deterministic swapPrefix measurable_swapPrefix

private instance instIsMarkovKernel_swapChannel : IsMarkovKernel swapChannel := by
  rw [swapChannel]; infer_instance

private instance instIsProbabilityMeasure_jointSwap :
    IsProbabilityMeasure (jointMeasure swapSourceMeasure swapChannel) := by
  rw [jointMeasure_def]; infer_instance

private lemma measurable_pair_swapPrefix :
    Measurable (fun x : PrefixSpace (fun _ => ℝ) 1 => (x, swapPrefix x)) :=
  measurable_id.prodMk measurable_swapPrefix

private lemma jointMeasure_swapChannel_eq_map :
    jointMeasure swapSourceMeasure swapChannel =
      swapSourceMeasure.map (fun x => (x, swapPrefix x)) := by
  rw [jointMeasure_def]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply measurable_pair_swapPrefix hs,
    ← lintegral_indicator_one (measurable_pair_swapPrefix hs)]
  refine lintegral_congr fun x => ?_
  simp only [swapChannel, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

private lemma map_swapSourceMeasure_swap_eq_prod :
    swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) =
      intervalZeroOneMeasure.prod intervalZeroOneMeasure := by
  have hmp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 => intervalZeroOneMeasure)
  have hpi : swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 0, x 1)) =
      intervalZeroOneMeasure.prod intervalZeroOneMeasure := hmp.map_eq
  have hm01 : Measurable (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hcomp : swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) =
      (swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 0, x 1))).map
        Prod.swap := by
    exact (Measure.map_map measurable_swap hm01).symm
  rw [hcomp, hpi, Measure.prod_swap]

private lemma lintegral_eq_one_imp_ae_eq_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ≥0∞}
    (hf_meas : Measurable f) (hf_le : ∀ x, f x ≤ 1) (hint : ∫⁻ x, f x ∂ν = 1) :
    ∀ᵐ x ∂ν, f x = 1 := by
  have hsub_meas : Measurable (fun x => 1 - f x) := measurable_const.sub hf_meas
  have hsub_zero : ∫⁻ x, (1 - f x) ∂ν = 0 := by
    have hadd : ∫⁻ x, (1 - f x + f x) ∂ν = ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_congr fun x => ?_
      exact tsub_add_cancel_of_le (hf_le x)
    rw [lintegral_add_left hsub_meas, hint, lintegral_const, measure_univ, mul_one] at hadd
    exact (ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp (hadd.trans (zero_add 1).symm)
  filter_upwards [(lintegral_eq_zero_iff hsub_meas).mp hsub_zero] with x hx
  exact le_antisymm (hf_le x) (tsub_eq_zero_iff_le.mp hx)

private lemma directedInfo_swapChannel_eq_top :
    directedInfo (jointMeasure swapSourceMeasure swapChannel) = ∞ := by
  set P := jointMeasure swapSourceMeasure swapChannel
  have hP_eq : P = swapSourceMeasure.map (fun x => (x, swapPrefix x)) :=
    jointMeasure_swapChannel_eq_map
  let i1 : Fin 2 := 1
  let X1 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 →
      PrefixSpace (fun _ => ℝ) 1 :=
    fun z => prefixTrunc (Nat.le_of_lt_succ i1.isLt) z.1
  let Y1 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 → ℝ := fun z => z.2 i1
  let Z1 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 → PastSpace (fun _ => ℝ) 1 :=
    fun z k => z.2 ⟨k.val, Nat.lt_trans k.isLt i1.isLt⟩
  have hX1_meas : Measurable X1 := (measurable_prefixTrunc _).comp measurable_fst
  have hY1_meas : Measurable Y1 := (measurable_pi_apply i1).comp measurable_snd
  have hZ1_meas : Measurable Z1 :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd
  have hle_dir : condMutualInfoRV X1 Y1 Z1 P ≤ directedInfo P := by
    rw [directedInfo_def]
    let term : Fin 2 → ℝ≥0∞ := fun i =>
      condMutualInfoRV
        (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
          prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
        (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 => z.2 i)
        (fun z (k : Fin i.val) => z.2 ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩) P
    change term i1 ≤ ∑ i : Fin 2, term i
    exact Finset.single_le_sum (f := term) (fun _ _ => zero_le) (Finset.mem_univ i1)
  have hterm_top : condMutualInfoRV X1 Y1 Z1 P = ∞ := by
    rw [condMutualInfoRV_def]
    dsimp only
    set ρ := P.map fun z => (Z1 z, (X1 z, Y1 z))
    have hρ_meas : Measurable fun z => (Z1 z, (X1 z, Y1 z)) :=
      hZ1_meas.prodMk (hX1_meas.prodMk hY1_meas)
    have : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply hρ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let D : Set (PrefixSpace (fun _ => ℝ) 1 × ℝ) := {p | p.1 0 = p.2}
    have hD_meas : MeasurableSet D :=
      measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst) measurable_snd
    have hD_univ : ρ (Set.univ ×ˢ D) = 1 := by
      have hpre : (fun z => (Z1 z, (X1 z, Y1 z))) ⁻¹' (Set.univ ×ˢ D) =
          {z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 | z.1 0 = z.2 1} := by
        ext z; simp [D, X1, Y1, i1, prefixTrunc_apply]
      have hEqSet : MeasurableSet
          {z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 | z.1 0 = z.2 1} :=
        measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
          ((measurable_pi_apply 1).comp measurable_snd)
      rw [Measure.map_apply hρ_meas (MeasurableSet.univ.prod hD_meas), hpre, hP_eq,
        Measure.map_apply measurable_pair_swapPrefix hEqSet]
      have hpre2 : (fun x => (x, swapPrefix x)) ⁻¹'
          {z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 | z.1 0 = z.2 1} =
          Set.univ := by
        ext x; simp [swapPrefix]
      rw [hpre2, measure_univ]
    have hae_D : ∀ᵐ z₀ ∂ρ.fst, (ρ.condKernel z₀) D = 1 := by
      have hint_D : ∫⁻ z₀, (ρ.condKernel z₀) D ∂ρ.fst = 1 := by
        calc ∫⁻ z₀, (ρ.condKernel z₀) D ∂ρ.fst
            = ∫⁻ z₀, (ρ.condKernel z₀) (Prod.mk z₀ ⁻¹' (Set.univ ×ˢ D)) ∂ρ.fst := by
                refine lintegral_congr fun z₀ => ?_
                simp
          _ = (ρ.fst ⊗ₘ ρ.condKernel) (Set.univ ×ˢ D) :=
                (Measure.compProd_apply (MeasurableSet.univ.prod hD_meas)).symm
          _ = ρ (Set.univ ×ˢ D) := by rw [Measure.disintegrate]
          _ = 1 := hD_univ
      exact lintegral_eq_one_imp_ae_eq_one ρ.fst
        (Kernel.measurable_coe ρ.condKernel hD_meas) (fun z₀ => prob_le_one) hint_D
    let proj0 : PrefixSpace (fun _ => ℝ) 1 × ℝ → ℝ := fun p => p.1 0
    have hproj0_meas : Measurable proj0 := (measurable_pi_apply 0).comp measurable_fst
    let κ0 : Kernel (PastSpace (fun _ => ℝ) 1) ℝ := ρ.condKernel.map proj0
    have hρ0_eq1 : ρ.map (Prod.map id proj0) = ρ.fst ⊗ₘ κ0 := by
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      exact (Measure.compProd_map hproj0_meas).symm
    have hρ0_eq2 : ρ.map (Prod.map id proj0) = ρ.fst.prod intervalZeroOneMeasure := by
      have h1 : ρ.map (Prod.map id proj0) = P.map (fun z => (Z1 z, z.1 0)) := by
        rw [Measure.map_map (measurable_id.prodMap hproj0_meas) hρ_meas]
        congr 1; ext z <;> simp [proj0, X1, prefixTrunc_apply]
      have hmZ0 : Measurable (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
          (Z1 z, z.1 0)) := hZ1_meas.prodMk ((measurable_pi_apply 0).comp measurable_fst)
      have h2 : P.map (fun z => (Z1 z, z.1 0)) =
          swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 =>
            ((fun _ : Fin 1 => x 1), x 0)) := by
        rw [hP_eq, Measure.map_map hmZ0 measurable_pair_swapPrefix]
        congr 1; ext x k
        · simp [Z1, swapPrefix]
        · rfl
      have h3 : (fun x : PrefixSpace (fun _ => ℝ) 1 => ((fun _ : Fin 1 => x 1), x 0)) =
          Prod.map (fun (y : ℝ) (_ : Fin 1) => y) id ∘
            (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := rfl
      have hm1 : Measurable (fun (y : ℝ) (_ : Fin 1) => y) :=
        Measurable.of_eval fun _ => measurable_id
      have hm10 : Measurable (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) :=
        (measurable_pi_apply 1).prodMk (measurable_pi_apply 0)
      have h4 : swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 =>
          ((fun _ : Fin 1 => x 1), x 0)) =
          (intervalZeroOneMeasure.map (fun (y : ℝ) (_ : Fin 1) => y)).prod
            intervalZeroOneMeasure := by
        rw [h3, ← Measure.map_map (hm1.prodMap measurable_id) hm10,
          map_swapSourceMeasure_swap_eq_prod,
          ← Measure.map_prod_map intervalZeroOneMeasure intervalZeroOneMeasure hm1 measurable_id,
          Measure.map_id]
      have hfst : ρ.fst = intervalZeroOneMeasure.map (fun (y : ℝ) (_ : Fin 1) => y) := by
        have hfst_map : ρ.fst = P.map Z1 := by
          rw [Measure.fst, Measure.map_map measurable_fst hρ_meas]; rfl
        rw [hfst_map, hP_eq, Measure.map_map hZ1_meas measurable_pair_swapPrefix]
        have h5 : (fun x : PrefixSpace (fun _ => ℝ) 1 => Z1 (x, swapPrefix x)) =
            (fun (y : ℝ) (_ : Fin 1) => y) ∘ (fun x : PrefixSpace (fun _ => ℝ) 1 => x 1) := by
          ext x k; simp [Z1, swapPrefix]
        have h6 : swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 => x 1) =
            intervalZeroOneMeasure := by
          have h7 : (fun x : PrefixSpace (fun _ => ℝ) 1 => x 1) =
              Prod.fst ∘ (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := rfl
          rw [h7, ← Measure.map_map measurable_fst hm10, map_swapSourceMeasure_swap_eq_prod]
          exact Measure.fst_prod
        change swapSourceMeasure.map (fun x => Z1 (x, swapPrefix x)) = _
        rw [h5, ← Measure.map_map hm1 (measurable_pi_apply 1), h6]
      rw [h1, h2, h4, hfst]
    have hρ0_prod : ρ.map (Prod.map id proj0) =
        ρ.fst ⊗ₘ Kernel.const (PastSpace (fun _ => ℝ) 1) intervalZeroOneMeasure := by
      rw [hρ0_eq2, Measure.compProd_const]
    have hae_marg : ∀ᵐ z₀ ∂ρ.fst,
        (ρ.condKernel z₀).fst.map (fun x => x 0) = intervalZeroOneMeasure := by
      set M₀ := ρ.map (Prod.map id proj0)
      have hM₀_prob : IsProbabilityMeasure M₀ :=
        ⟨by rw [Measure.map_apply (measurable_id.prodMap hproj0_meas) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hM₀_fst : M₀.fst = ρ.fst := by rw [hρ0_eq2, Measure.fst_prod]
      have hae1 := eq_condKernel_of_measure_eq_compProd κ0 (by rw [hM₀_fst]; exact hρ0_eq1)
      have hae2 := eq_condKernel_of_measure_eq_compProd
        (Kernel.const (PastSpace (fun _ => ℝ) 1) intervalZeroOneMeasure)
        (by rw [hM₀_fst]; exact hρ0_prod)
      rw [← hM₀_fst]
      filter_upwards [hae1, hae2] with z₀ hz1 hz2
      have hstep := hz1.trans hz2.symm
      rw [Kernel.map_apply _ hproj0_meas, Kernel.const_apply] at hstep
      have hfst_eq : (ρ.condKernel z₀).fst.map (fun x => x 0) = (ρ.condKernel z₀).map proj0 := by
        rw [Measure.fst, Measure.map_map (measurable_pi_apply 0) measurable_fst]; rfl
      exact hfst_eq.trans hstep
    have hae_mi : ∀ᵐ z₀ ∂ρ.fst, mutualInfo (ρ.condKernel z₀) = ∞ := by
      filter_upwards [hae_D, hae_marg] with z₀ hzD hzmarg
      rw [mutualInfo_def]
      refine klDiv_of_not_ac fun hac => ?_
      have hprod_zero : ((ρ.condKernel z₀).fst.prod (ρ.condKernel z₀).snd) D = 0 := by
        rw [Measure.prod_apply_symm hD_meas]
        have hinner : ∀ y : ℝ, (ρ.condKernel z₀).fst ((fun x => (x, y)) ⁻¹' D) = 0 := fun y => by
          have hpre : (fun x : PrefixSpace (fun _ => ℝ) 1 => (x, y)) ⁻¹' D =
              (fun x : PrefixSpace (fun _ => ℝ) 1 => x 0) ⁻¹' {y} := by
            ext x; simp [D]
          rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y),
            hzmarg, intervalZeroOneMeasure_singleton]
        simp [hinner]
      have hzero := hac hprod_zero
      rw [hzD] at hzero
      exact one_ne_zero hzero
    exact top_le_iff.mp (le_of_eq (calc (∞ : ℝ≥0∞)
        = ∫⁻ _z₀, (∞ : ℝ≥0∞) ∂ρ.fst := by simp
      _ = ∫⁻ z₀, mutualInfo (ρ.condKernel z₀) ∂ρ.fst :=
            lintegral_congr_ae (hae_mi.mono fun _ h => h.symm)))
  rw [hterm_top] at hle_dir
  exact top_le_iff.mp hle_dir

/-- Explicit witness at horizon `n = 1` on `ℝ` (`[0, 1]`) where `directedInfo = ∞`, so
`causalMutualInfo = directedInfo` holds trivially as `∞ = ∞`, yet the channel is not causal. -/
theorem exists_causalMutualInfo_eq_directedInfo_nonCausal :
    ∃ (μ : Measure (PrefixSpace (fun _ => ℝ) 1))
      (q₀₁ : Kernel (PrefixSpace (fun _ => ℝ) 1) (PrefixSpace (fun _ => ℝ) 1))
      (_ : IsProbabilityMeasure μ) (_ : IsMarkovKernel q₀₁),
      directedInfo (jointMeasure μ q₀₁) = ∞ ∧
      causalMutualInfo μ q₀₁ = directedInfo (jointMeasure μ q₀₁) ∧
      ¬ (∃ q : CausalKernelSeq (fun _ => ℝ) (fun _ => ℝ) 1,
        (∀ i, IsMarkovKernel (q i)) ∧ ∀ᵐ x ∂μ, q₀₁ x = causalConvolve q x) := by
  refine ⟨swapSourceMeasure, swapChannel, inferInstance, inferInstance,
    directedInfo_swapChannel_eq_top, ?_, ?_⟩
  · have hle : directedInfo (jointMeasure swapSourceMeasure swapChannel) ≤
        mutualInfo (jointMeasure swapSourceMeasure swapChannel) :=
      directedInfo_le_mutualInfo _
    have hmi_eq : causalMutualInfo swapSourceMeasure swapChannel =
        mutualInfo (jointMeasure swapSourceMeasure swapChannel) := by
      rw [causalMutualInfo_def, productMeasure_def, mutualInfo_def,
        jointMeasure_fst, jointMeasure_snd]
    rw [← hmi_eq] at hle
    rw [directedInfo_swapChannel_eq_top] at hle ⊢
    exact top_le_iff.mp hle
  · rintro ⟨q, hq, hae⟩
    set P := jointMeasure swapSourceMeasure swapChannel
    have h13 :
        (∃ q : CausalKernelSeq (fun _ => ℝ) (fun _ => ℝ) 1,
          (∀ i, IsMarkovKernel (q i)) ∧
            ∀ᵐ x ∂swapSourceMeasure, swapChannel x = causalConvolve q x) ↔
        (∀ i : Fin 1,
          condMutualInfoRV
            (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
              prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.2)
            (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
              z.1 ⟨i.val + 1, by omega⟩)
            (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
              prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)) z.1)
            P = 0) :=
      (causalChannel_equiv_uncond swapSourceMeasure swapChannel).1.out 1 3
    have h4 := (h13.mp ⟨q, hq, hae⟩) (0 : Fin 1)
    let Y0 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 →
        PrefixSpace (fun _ => ℝ) 0 :=
      fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (0 : Fin 1).isLt)) z.2
    let X1 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 → ℝ := fun z => z.1 1
    let X0 : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 →
        PrefixSpace (fun _ => ℝ) 0 :=
      fun z => prefixTrunc (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (0 : Fin 1).isLt)) z.1
    have hY0_meas : Measurable Y0 := (measurable_prefixTrunc _).comp measurable_snd
    have hX1_meas : Measurable X1 := (measurable_pi_apply 1).comp measurable_fst
    have hX0_meas : Measurable X0 := (measurable_prefixTrunc _).comp measurable_fst
    have hP_eq : P = swapSourceMeasure.map (fun x => (x, swapPrefix x)) :=
      jointMeasure_swapChannel_eq_map
    have hm10 : Measurable (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) :=
      (measurable_pi_apply 1).prodMk (measurable_pi_apply 0)
    have hind : X1 ⟂ᵢ[P] X0 := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hX1_meas.aemeasurable hX0_meas.aemeasurable]
      have hm_pair : Measurable (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
          (X1 z, X0 z)) := hX1_meas.prodMk hX0_meas
      have hmap : P.map (fun z => (X1 z, X0 z)) =
          swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 =>
            (x 1, fun _ : Fin 1 => x 0)) := by
        rw [hP_eq, Measure.map_map hm_pair measurable_pair_swapPrefix]
        congr 1; ext x k
        · rfl
        · rcases Fin.eq_zero k with rfl; dsimp only [Function.comp_def, X0]
          rw [prefixTrunc_apply]; rfl
      have hm1 : Measurable (fun (y : ℝ) (_ : Fin 1) => y) :=
        Measurable.of_eval fun _ => measurable_id
      have hprod : swapSourceMeasure.map (fun x : PrefixSpace (fun _ => ℝ) 1 =>
          (x 1, fun _ : Fin 1 => x 0)) =
          intervalZeroOneMeasure.prod (intervalZeroOneMeasure.map
            (fun (y : ℝ) (_ : Fin 1) => y)) := by
        have hcomp : (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, fun _ : Fin 1 => x 0)) =
            Prod.map id (fun (y : ℝ) (_ : Fin 1) => y) ∘
              (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := rfl
        rw [hcomp, ← Measure.map_map (measurable_id.prodMap hm1) hm10,
          map_swapSourceMeasure_swap_eq_prod,
          ← Measure.map_prod_map intervalZeroOneMeasure intervalZeroOneMeasure measurable_id hm1,
          Measure.map_id]
      have hX1_law : P.map X1 = intervalZeroOneMeasure := by
        rw [hP_eq, Measure.map_map hX1_meas measurable_pair_swapPrefix]
        have hcomp : (fun x : PrefixSpace (fun _ => ℝ) 1 => X1 (x, swapPrefix x)) =
            Prod.fst ∘ (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := rfl
        change swapSourceMeasure.map (fun x => X1 (x, swapPrefix x)) = _
        rw [hcomp, ← Measure.map_map measurable_fst hm10, map_swapSourceMeasure_swap_eq_prod]
        exact Measure.fst_prod
      have hX0_law : P.map X0 = intervalZeroOneMeasure.map (fun (y : ℝ) (_ : Fin 1) => y) := by
        rw [hP_eq, Measure.map_map hX0_meas measurable_pair_swapPrefix]
        have hcomp : (fun x : PrefixSpace (fun _ => ℝ) 1 => X0 (x, swapPrefix x)) =
            (fun (y : ℝ) (_ : Fin 1) => y) ∘ Prod.snd ∘
              (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := by
          ext x k; dsimp only [Function.comp_def, X0]
          rw [prefixTrunc_apply]; rcases Fin.eq_zero k with rfl; rfl
        have hcomp' : (fun x : PrefixSpace (fun _ => ℝ) 1 => X0 (x, swapPrefix x)) =
            ((fun (y : ℝ) (_ : Fin 1) => y) ∘ Prod.snd) ∘
              (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := hcomp
        change swapSourceMeasure.map (fun x => X0 (x, swapPrefix x)) = _
        rw [hcomp', ← Measure.map_map (hm1.comp measurable_snd) hm10,
          map_swapSourceMeasure_swap_eq_prod, ← Measure.map_map hm1 measurable_snd]
        congr 1
        exact Measure.snd_prod
      rw [hmap, hprod, hX1_law, hX0_law]
    have hmi_le : mutualInfoRV X1 Y0 P ≤ condMutualInfoRV X1 Y0 X0 P :=
      mutualInfoRV_le_condMutualInfoRV_of_indepFun hX1_meas.aemeasurable hY0_meas.aemeasurable
        hX0_meas.aemeasurable hind
    have hmi_zero : mutualInfoRV X1 Y0 P = 0 := by
      rw [condMutualInfoRV_comm hX1_meas.aemeasurable hY0_meas.aemeasurable
        hX0_meas.aemeasurable] at hmi_le
      exact le_antisymm (hmi_le.trans (le_of_eq h4)) bot_le
    rw [mutualInfoRV_def, mutualInfo_eq_zero_iff] at hmi_zero
    let D₀ : Set (ℝ × PrefixSpace (fun _ => ℝ) 0) := {p | p.1 = p.2 0}
    have hD₀_meas : MeasurableSet D₀ :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
    have hm_x1y0 : Measurable (fun z : PrefixSpace (fun _ => ℝ) 1 × PrefixSpace (fun _ => ℝ) 1 =>
        (X1 z, Y0 z)) := hX1_meas.prodMk hY0_meas
    have hLHS : (P.map (fun z => (X1 z, Y0 z))) D₀ = 1 := by
      rw [Measure.map_apply hm_x1y0 hD₀_meas, hP_eq,
        Measure.map_apply measurable_pair_swapPrefix (hD₀_meas.preimage hm_x1y0)]
      have hpre : (fun x => (x, swapPrefix x)) ⁻¹' ((fun z => (X1 z, Y0 z)) ⁻¹' D₀) =
          Set.univ := by
        ext x; simp [D₀, X1, Y0, swapPrefix, prefixTrunc_apply]
      rw [hpre, measure_univ]
    have hRHS : ((P.map (fun z => (X1 z, Y0 z))).fst.prod
        (P.map (fun z => (X1 z, Y0 z))).snd) D₀ = 0 := by
      have hfst_eq : (P.map (fun z => (X1 z, Y0 z))).fst = intervalZeroOneMeasure := by
        rw [Measure.fst, Measure.map_map measurable_fst hm_x1y0, hP_eq,
          Measure.map_map (measurable_fst.comp hm_x1y0) measurable_pair_swapPrefix]
        have hcomp : (fun x : PrefixSpace (fun _ => ℝ) 1 => X1 (x, swapPrefix x)) =
            Prod.fst ∘ (fun x : PrefixSpace (fun _ => ℝ) 1 => (x 1, x 0)) := rfl
        change swapSourceMeasure.map (fun x => X1 (x, swapPrefix x)) = _
        rw [hcomp, ← Measure.map_map measurable_fst hm10, map_swapSourceMeasure_swap_eq_prod]
        exact Measure.fst_prod
      rw [Measure.prod_apply_symm hD₀_meas, hfst_eq]
      have hinner : ∀ y : PrefixSpace (fun _ => ℝ) 0,
          intervalZeroOneMeasure ((fun r => (r, y)) ⁻¹' D₀) = 0 := fun y => by
        have hpre : (fun r : ℝ => (r, y)) ⁻¹' D₀ = {y 0} := by ext r; simp [D₀]
        rw [hpre, intervalZeroOneMeasure_singleton]
      simp [hinner]
    have hcontr := congrArg (fun m => m D₀) hmi_zero
    rw [hLHS, hRHS] at hcontr
    exact one_ne_zero hcontr

/-- **Disproof of unguarded Lemma 2.3 `(3) → (1)`**: Without the finiteness hypothesis
$I(X^n \to Y^n) \ne \infty$ (`causalMarkov_tfae_of_directedInfo_ne_top`), condition `(3)`
$I(X^n; Y^n) = I(X^n \to Y^n)$ does not imply that $q_{0,n}$ is causal. -/
theorem causalMarkov_uncond_false :
    ¬ (∀ (𝒳 𝒴 : ℕ → Type) [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]
      [∀ t, TopologicalSpace (𝒳 t)] [∀ t, TopologicalSpace (𝒴 t)]
      [∀ t, PolishSpace (𝒳 t)] [∀ t, PolishSpace (𝒴 t)]
      [∀ t, BorelSpace (𝒳 t)] [∀ t, BorelSpace (𝒴 t)]
      [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)]
      (n : ℕ) (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
      (q₀ₙ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel q₀ₙ],
      causalMutualInfo μ q₀ₙ = directedInfo (jointMeasure μ q₀ₙ) →
      ∃ q : CausalKernelSeq 𝒳 𝒴 n, (∀ i, IsMarkovKernel (q i)) ∧
        ∀ᵐ x ∂μ, q₀ₙ x = causalConvolve q x) := by
  intro h
  rcases exists_causalMutualInfo_eq_directedInfo_nonCausal with
    ⟨μ, q₀₁, hμ, hq₀₁, _, heq, hnon⟩
  exact hnon (h (fun _ => ℝ) (fun _ => ℝ) 1 μ q₀₁ heq)

end CausalMarkovCounterexample

section RepairedNonCausalCoding

/-- Non-causal $(n, M)$ block source code: a measurable encoder $e : \mathcal{X}_{0,n} \to
\mathrm{Fin}\,M$ and measurable per-symbol decoders $g_i : \mathrm{Fin}\,M \to \mathcal{Y}_i$,
without the causality restriction of `CausalCode`. -/
structure NonCausalCode (𝒳 𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] (n M : ℕ) where
  /-- Encoder mapping full source blocks to code indices. -/
  encode : PrefixSpace 𝒳 n → Fin M
  /-- Measurability of the encoder. -/
  measurable_encode : Measurable encode
  /-- Per-symbol decoders. -/
  decode : ∀ i : Fin (n + 1), Fin M → 𝒴 i.val
  /-- Measurability of each decoder. -/
  measurable_decode : ∀ i, Measurable (decode i)

/-- Reproduction sequence $f_i(x^n) = g_i(e(x^n))$ induced by a `NonCausalCode`. -/
def NonCausalCode.reproduction {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (c : NonCausalCode 𝒳 𝒴 n M)
    (x : PrefixSpace 𝒳 n) : PrefixSpace 𝒴 n :=
  fun i => c.decode i (c.encode x)

@[simp]
theorem NonCausalCode.reproduction_apply {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (c : NonCausalCode 𝒳 𝒴 n M)
    (x : PrefixSpace 𝒳 n) (i : Fin (n + 1)) :
    c.reproduction x i = c.decode i (c.encode x) := by
  unfold NonCausalCode.reproduction
  rfl

theorem NonCausalCode.measurable_reproduction {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (c : NonCausalCode 𝒳 𝒴 n M) :
    Measurable c.reproduction :=
  Measurable.of_eval fun i => (c.measurable_decode i).comp c.measurable_encode

/-- Every causal code induces a non-causal block code with the same reproduction map. -/
def CausalCode.toNonCausalCode {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (c : CausalCode 𝒳 𝒴 n M) :
    NonCausalCode 𝒳 𝒴 n M where
  encode := c.encode
  measurable_encode := c.measurable_encode
  decode := c.decode
  measurable_decode := c.measurable_decode

@[simp]
theorem CausalCode.toNonCausalCode_reproduction {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (c : CausalCode 𝒳 𝒴 n M) :
    c.toNonCausalCode.reproduction = c.reproduction := by
  funext x i
  rw [NonCausalCode.reproduction_apply, CausalCode.reproduction_apply]
  rfl

private lemma measurable_avgDistortion {𝒳 𝒴 : ℕ → Type*}
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ}
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ : ∀ i, Measurable (Function.uncurry (ρ i))) :
    Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) := by
  have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
      fun z => (∑ i : Fin (n + 1), Function.uncurry (ρ i)
        (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
          prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) / (n + 1 : ℝ) := by
    ext z; rw [avgDistortion_def, totalDistortion_def]; rfl
  rw [hfn]
  refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
  exact (hρ i).comp (((measurable_prefixTrunc _).comp measurable_fst).prodMk
    ((measurable_prefixTrunc _).comp measurable_snd))

private lemma avgDistortion_nonneg_and_le {𝒳 𝒴 : ℕ → Type*} {n : ℕ}
    (ρ : DistortionSeq 𝒳 𝒴 n) (hnonneg : ∀ i x y, 0 ≤ ρ i x y)
    {k : ℝ} (hbdd : ∀ i x y, ρ i x y < k) (x : PrefixSpace 𝒳 n) (y : PrefixSpace 𝒴 n) :
    0 ≤ avgDistortion ρ x y ∧ avgDistortion ρ x y ≤ k := by
  rw [avgDistortion_def, totalDistortion_def]
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => hnonneg i _ _) hn1.le, ?_⟩
  rw [div_le_iff₀ hn1]
  have hsum : (∑ i : Fin (n + 1),
      ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
        (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) ≤ (n + 1 : ℝ) * k := by
    calc (∑ i : Fin (n + 1),
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) y))
        ≤ ∑ _i : Fin (n + 1), k := Finset.sum_le_sum fun i _ => (hbdd i _ _).le
      _ = (n + 1 : ℝ) * k := by simp [Nat.cast_add_one]
  linarith

private lemma measurableSet_dirInfoTypicalSet {𝒳 𝒴 : ℕ → Type*}
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n))
    (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) (ε : ℝ) :
    MeasurableSet (dirInfoTypicalSet μ κ ε) := by
  have heq : dirInfoTypicalSet μ κ ε =
      (fun z => |MeasureTheory.llr (jointMeasure μ κ) (productMeasure μ κ) z / (n + 1 : ℝ) -
        (causalMutualInfo μ κ).toReal / (n + 1 : ℝ)|) ⁻¹' Set.Iio ε := by
    ext z; rw [mem_dirInfoTypicalSet_iff]; rfl
  rw [heq]
  exact measurableSet_Iio.preimage (continuous_abs.measurable.comp
    ((((Measure.measurable_rnDeriv _ _).ennreal_toReal.log).div_const _).sub_const _))

private lemma measurableSet_distortionTypicalSet {𝒳 𝒴 : ℕ → Type*}
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ : ∀ i, Measurable (Function.uncurry (ρ i))) (ε : ℝ) :
    MeasurableSet (distortionTypicalSet μ κ ρ ε) := by
  have heq : distortionTypicalSet μ κ ρ ε =
      (fun z => |avgDistortion ρ z.1 z.2 - expectedDistortion μ κ ρ|) ⁻¹' Set.Iio ε := by
    ext z; rw [mem_distortionTypicalSet_iff]; rfl
  rw [heq]
  exact measurableSet_Iio.preimage
    (continuous_abs.measurable.comp ((measurable_avgDistortion ρ hρ).sub_const _))

private noncomputable def codebookEncode {𝒳 𝒴 : ℕ → Type*} {n M : ℕ} (hM : 0 < M)
    (A : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) (C : Fin M → PrefixSpace 𝒴 n)
    (x : PrefixSpace 𝒳 n) : Fin M := by
  classical
  exact if h : ∃ j : Fin M, (x, C j) ∈ A then Fin.find (fun j => (x, C j) ∈ A) h
    else ⟨0, hM⟩

private lemma measurable_codebookEncode {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)]
    [∀ t, MeasurableSpace (𝒴 t)] {n M : ℕ} (hM : 0 < M)
    {A : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)} (hA : MeasurableSet A)
    (C : Fin M → PrefixSpace 𝒴 n) :
    Measurable (codebookEncode hM A C) := by
  classical
  refine measurable_to_countable' fun i => ?_
  let S : Fin M → Set (PrefixSpace 𝒳 n) := fun j => (fun x => (x, C j)) ⁻¹' A
  have hS : ∀ j, MeasurableSet (S j) := fun j =>
    hA.preimage (measurable_id.prodMk measurable_const)
  have hpre : codebookEncode hM A C ⁻¹' {i} =
      (S i ∩ ⋂ j : {j : Fin M // j < i}, (S j.1)ᶜ) ∪
        (if (⟨0, hM⟩ : Fin M) = i then ⋂ j : Fin M, (S j)ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff]
    by_cases hex : ∃ j : Fin M, (x, C j) ∈ A <;> by_cases h0 : (⟨0, hM⟩ : Fin M) = i
    · simp only [codebookEncode, hex, ↓reduceDIte, h0, ↓reduceIte,
        Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, S]
      constructor
      · intro heq
        left
        refine ⟨?_, fun j hj => ?_⟩
        · rw [← heq]; exact Fin.find_spec hex
        · exact Fin.find_min hex (heq ▸ hj)
      · rintro (⟨hi, hmin⟩ | hno)
        · exact le_antisymm (not_lt.mp fun hlt => Fin.find_min hex hlt hi)
            (not_lt.mp fun hlt => hmin _ hlt (Fin.find_spec hex))
        · exact absurd hex.choose_spec (hno hex.choose)
    · simp only [codebookEncode, hex, ↓reduceDIte, h0, ↓reduceIte, Set.mem_empty_iff_false,
        or_false, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, S]
      constructor
      · intro heq
        refine ⟨?_, fun j hj => ?_⟩
        · rw [← heq]; exact Fin.find_spec hex
        · exact Fin.find_min hex (heq ▸ hj)
      · rintro ⟨hi, hmin⟩
        exact le_antisymm (not_lt.mp fun hlt => Fin.find_min hex hlt hi)
          (not_lt.mp fun hlt => hmin _ hlt (Fin.find_spec hex))
    · simp only [codebookEncode, hex, ↓reduceDIte, h0, ↓reduceIte,
        Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, S]
      constructor
      · intro _; right; intro j hmem; exact hex ⟨j, hmem⟩
      · rintro (⟨hi, _⟩ | _)
        · exact absurd ⟨i, hi⟩ hex
        · trivial
    · simp only [codebookEncode, hex, ↓reduceDIte, h0, ↓reduceIte, Set.mem_empty_iff_false,
        or_false, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall, S]
      constructor
      · intro heq; exact False.elim heq
      · rintro ⟨hi, _⟩; exact absurd ⟨i, hi⟩ hex
  rw [hpre]
  refine ((hS i).inter (MeasurableSet.iInter fun (j : {j : Fin M // j < i}) =>
      (hS j.1).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun (j : Fin M) => (hS j).compl
  · exact MeasurableSet.empty

private lemma codebookEncode_spec {𝒳 𝒴 : ℕ → Type*} {n M : ℕ} (hM : 0 < M)
    (A : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) (C : Fin M → PrefixSpace 𝒴 n)
    {x : PrefixSpace 𝒳 n} (hex : ∃ j : Fin M, (x, C j) ∈ A) :
    (x, C (codebookEncode hM A C x)) ∈ A := by
  classical
  dsimp only [codebookEncode]
  simp only [hex, ↓reduceDIte]
  exact Fin.find_spec hex

private lemma one_sub_probReal_pow_le_exp {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (s : Set α) (M : ℕ) :
    (1 - ν.real s) ^ M ≤ Real.exp (-((M : ℝ) * ν.real s)) := by
  have hs0 : 0 ≤ ν.real s := measureReal_nonneg
  have hs1 : ν.real s ≤ 1 := measureReal_le_one
  have h1 : 1 - ν.real s ≤ Real.exp (-ν.real s) := by
    linarith [Real.add_one_le_exp (-ν.real s)]
  calc (1 - ν.real s) ^ M
      ≤ (Real.exp (-ν.real s)) ^ M := pow_le_pow_left₀ (sub_nonneg.mpr hs1) h1 M
    _ = Real.exp (-((M : ℝ) * ν.real s)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Repaired Positive Source Coding Theorem (Non-Causal Block Codes, Theorem 2.11)**:
For any stable source `μ` with uniformly bounded jointly measurable distortion `ρ`, any rate
$R > R^c(D)$ is achievable using non-causal block codes `NonCausalCode` of size
$M \le \exp((n+1)R)$ with expected normalized distortion at most $D + \delta$. -/
theorem nonCausalSourceCodingTheorem_of_isStableSource
    {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, Nonempty (𝒴 t)]
    (μ : ∀ n, Measure (PrefixSpace 𝒳 n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ρ : ∀ n, DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ n i, Measurable (Function.uncurry (ρ n i)))
    (hρ_nonneg : ∀ n i x y, 0 ≤ ρ n i x y)
    (hρ_bdd : ∃ k : ℝ, ∀ n i x y, ρ n i x y < k)
    (hstable : IsStableSource μ ρ)
    {D R δ : ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hR : asymptoticCausalInfoRDF μ ρ D < ENNReal.ofReal R) :
    ∀ᶠ n in atTop, ∃ (M : ℕ) (c : NonCausalCode 𝒳 𝒴 n M),
      0 < M ∧ (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) ∧
      ∫ x, avgDistortion (ρ n) x (c.reproduction x) ∂(μ n) ≤ D + δ := by
  classical
  rcases hρ_bdd with ⟨k, hk_bdd⟩
  have hk_pos : 0 < k := by
    let x₀ : PrefixSpace 𝒳 0 := fun t => Classical.arbitrary (𝒳 t.val)
    let y₀ : PrefixSpace 𝒴 0 := fun t => Classical.arbitrary (𝒴 t.val)
    exact lt_of_le_of_lt (hρ_nonneg 0 0 x₀ y₀) (hk_bdd 0 0 x₀ y₀)
  have hR_pos : 0 < R := by
    by_contra hle
    have hzero : ENNReal.ofReal R = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hle)
    rw [hzero] at hR
    exact not_lt_zero hR
  have hrdf_ne_top : asymptoticCausalInfoRDF μ ρ D ≠ ∞ :=
    ne_top_of_lt (hR.trans_le le_top)
  let R₀ : ℝ := (asymptoticCausalInfoRDF μ ρ D).toReal
  have hR₀_nonneg : 0 ≤ R₀ := ENNReal.toReal_nonneg
  have hR₀_lt_R : R₀ < R := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hR_pos, ENNReal.ofReal_toReal hrdf_ne_top]
    exact hR
  let ε : ℝ := min ((R - R₀) / 6) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_rate : R₀ + 5 * ε < R := by
    have h1 : ε ≤ (R - R₀) / 6 := min_le_left _ _
    linarith
  have hε_dist : 3 * ε < δ := by
    have h1 : ε ≤ δ / 4 := min_le_right _ _
    linarith
  rcases (isStableSource_def μ ρ).mp hstable D hD ε hε_pos with
    ⟨κ, hκ_mem, hids, hlim_dist, hlim_info⟩
  have hκ_markov : ∀ n, IsMarkovKernel (κ n) := fun n =>
    isMarkovKernel_of_mem_causalChannelSet (hκ_mem n)
  have hP_prob : ∀ n, IsProbabilityMeasure (jointMeasure (μ n) (κ n)) := fun n => by
    rw [jointMeasure_def]; infer_instance
  have hν_prob : ∀ n, IsProbabilityMeasure (marginalMeasure (μ n) (κ n)) := fun n => by
    rw [marginalMeasure_def]; infer_instance
  have hπ_prob : ∀ n, IsProbabilityMeasure (productMeasure (μ n) (κ n)) := fun n => by
    rw [productMeasure_def]; infer_instance
  have hev_exp_dist : ∀ᶠ n in atTop, expectedDistortion (μ n) (κ n) (ρ n) ≤ D + ε := by
    have hlt : ENNReal.ofReal D < ENNReal.ofReal (D + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hev := Filter.eventually_lt_of_limsup_lt (hlim_dist.trans_lt hlt)
    filter_upwards [hev] with n hn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn.le
  have hev_info : ∀ᶠ n in atTop,
      causalMutualInfo (μ n) (κ n) ≤ ENNReal.ofReal ((n + 1 : ℝ) * (R₀ + 2 * ε)) ∧
      jointMeasure (μ n) (κ n) ≪ productMeasure (μ n) (κ n) ∧
      (causalMutualInfo (μ n) (κ n)).toReal ≤ (n + 1 : ℝ) * (R₀ + 2 * ε) := by
    have hrdf_eq : asymptoticCausalInfoRDF μ ρ D + ENNReal.ofReal ε = ENNReal.ofReal (R₀ + ε) := by
      rw [← ENNReal.ofReal_toReal hrdf_ne_top, ← ENNReal.ofReal_add hR₀_nonneg hε_pos.le]
    have hlt : asymptoticCausalInfoRDF μ ρ D + ENNReal.ofReal ε < ENNReal.ofReal (R₀ + 2 * ε) := by
      rw [hrdf_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hev := Filter.eventually_lt_of_limsup_lt (hlim_info.trans_lt hlt)
    filter_upwards [hev] with n hn
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hcast : (n + 1 : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by
      rw [← Nat.cast_add_one (R := ℝ≥0∞), ← Nat.cast_add_one (R := ℝ), ENNReal.ofReal_natCast]
    have hne0 : (n + 1 : ℝ≥0∞) ≠ 0 := by rw [hcast]; exact (ENNReal.ofReal_pos.mpr hn1_pos).ne'
    have hnetop : (n + 1 : ℝ≥0∞) ≠ ∞ := by rw [hcast]; exact ENNReal.ofReal_ne_top
    have hmul : causalMutualInfo (μ n) (κ n) ≤
        ENNReal.ofReal ((n + 1 : ℝ) * (R₀ + 2 * ε)) := by
      rw [ENNReal.div_lt_iff (Or.inl hne0) (Or.inl hnetop)] at hn
      refine hn.le.trans_eq ?_
      rw [hcast, ← ENNReal.ofReal_mul (by linarith)]
      ring_nf
    have hne_top : causalMutualInfo (μ n) (κ n) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmul
    have hac : jointMeasure (μ n) (κ n) ≪ productMeasure (μ n) (κ n) := by
      rw [causalMutualInfo_def] at hne_top
      exact (klDiv_ne_top_iff.mp hne_top).1
    have htoReal : (causalMutualInfo (μ n) (κ n)).toReal ≤ (n + 1 : ℝ) * (R₀ + 2 * ε) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul).trans
        (by rw [ENNReal.toReal_ofReal (by positivity)])
    exact ⟨hmul, hac, htoReal⟩
  have hcompl_tendsto : Tendsto
      (fun n => (jointMeasure (μ n) (κ n)).real
        ((dirInfoTypicalSet (μ n) (κ n) ε ∩
          distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ)) atTop (nhds 0) := by
    have hT := ((isInfoDistortionStable_def μ κ ρ).mp hids ε hε_pos).1
    have hD_typ := ((isInfoDistortionStable_def μ κ ρ).mp hids ε hε_pos).2
    have hT_c : Tendsto (fun n => 1 - (jointMeasure (μ n) (κ n)).real
        (dirInfoTypicalSet (μ n) (κ n) ε)) atTop (nhds 0) := by
      have hT' : Tendsto (fun n => (jointMeasure (μ n) (κ n)).real
          (dirInfoTypicalSet (μ n) (κ n) ε)) atTop (nhds 1) := by
        simpa only [Measure.real_def, ENNReal.toReal_one, Function.comp_def] using
          (ENNReal.tendsto_toReal (by simp)).comp hT
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hT'
    have hD_c : Tendsto (fun n => 1 - (jointMeasure (μ n) (κ n)).real
        (distortionTypicalSet (μ n) (κ n) (ρ n) ε)) atTop (nhds 0) := by
      have hD' : Tendsto (fun n => (jointMeasure (μ n) (κ n)).real
          (distortionTypicalSet (μ n) (κ n) (ρ n) ε)) atTop (nhds 1) := by
        simpa only [Measure.real_def, ENNReal.toReal_one, Function.comp_def] using
          (ENNReal.tendsto_toReal (by simp)).comp hD_typ
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hD'
    have hsum : Tendsto (fun n =>
        (1 - (jointMeasure (μ n) (κ n)).real (dirInfoTypicalSet (μ n) (κ n) ε)) +
        (1 - (jointMeasure (μ n) (κ n)).real (distortionTypicalSet (μ n) (κ n) (ρ n) ε)))
        atTop (nhds 0) := by
      simpa using hT_c.add hD_c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => measureReal_nonneg) (fun n => ?_)
    have hsub_compl : (dirInfoTypicalSet (μ n) (κ n) ε ∩
        distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ =
        (dirInfoTypicalSet (μ n) (κ n) ε)ᶜ ∪ (distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ :=
      Set.compl_inter _ _
    rw [hsub_compl]
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [measureReal_compl (measurableSet_dirInfoTypicalSet _ _ _),
      measureReal_compl (measurableSet_distortionTypicalSet _ _ _ (hρ_meas n) _)]
    simp
  have hlog2_ev : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ (n + 1 : ℝ) * R := by
    have hlim : Tendsto (fun n : ℕ => (n + 1 : ℝ) * R) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hR_pos
    exact hlim.eventually_ge_atTop (Real.log 2)
  have hrate_gap_tendsto : Tendsto
      (fun n : ℕ => Real.exp (-((n + 1 : ℝ) * ε))) atTop (nhds 0) := by
    have hlim : Tendsto (fun n : ℕ => -((n + 1 : ℝ) * ε)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hε_pos)
    exact Real.tendsto_exp_atBot.comp hlim
  have hM_eta_tendsto : Tendsto (fun n : ℕ =>
      Real.exp (-((⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) *
        Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε)))))) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    have hgap_pos : 0 < R - (R₀ + 4 * ε) := by linarith
    have hmul_tendsto : Tendsto
        (fun n : ℕ => (1 / 2 : ℝ) * Real.exp ((n + 1 : ℝ) * (R - (R₀ + 4 * ε))))
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_exp_atTop.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hgap_pos))
    refine tendsto_atTop_mono' atTop ?_ hmul_tendsto
    filter_upwards [hlog2_ev] with n hlog2
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((n + 1 : ℝ) * R) := Real.exp_le_exp.mpr hlog2
    have hM_ge : (1 / 2 : ℝ) * Real.exp ((n + 1 : ℝ) * R) ≤
        (⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) := by
      have hsub : Real.exp ((n + 1 : ℝ) * R) - 1 < (⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith
    calc (1 / 2 : ℝ) * Real.exp ((n + 1 : ℝ) * (R - (R₀ + 4 * ε)))
        = ((1 / 2 : ℝ) * Real.exp ((n + 1 : ℝ) * R)) *
            Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε))) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) * Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε))) :=
          mul_le_mul_of_nonneg_right hM_ge (Real.exp_nonneg _)
  have hfail_tendsto : Tendsto (fun n : ℕ =>
      k * (Real.exp (-((n + 1 : ℝ) * ε)) +
        (jointMeasure (μ n) (κ n)).real
          ((dirInfoTypicalSet (μ n) (κ n) ε ∩
            distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ) +
        Real.exp (-((⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) *
          Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε))))))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℝ) * ε)) +
        (jointMeasure (μ n) (κ n)).real
          ((dirInfoTypicalSet (μ n) (κ n) ε ∩
            distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ) +
        Real.exp (-((⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) *
          Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε)))))) atTop (nhds (0 + 0 + 0)) :=
      (hrate_gap_tendsto.add hcompl_tendsto).add hM_eta_tendsto
    simpa using h0.const_mul k
  have hev_fail_lt : ∀ᶠ n : ℕ in atTop,
      k * (Real.exp (-((n + 1 : ℝ) * ε)) +
        (jointMeasure (μ n) (κ n)).real
          ((dirInfoTypicalSet (μ n) (κ n) ε ∩
            distortionTypicalSet (μ n) (κ n) (ρ n) ε)ᶜ) +
        Real.exp (-((⌊Real.exp ((n + 1 : ℝ) * R)⌋₊ : ℝ) *
          Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε)))))) < ε :=
    hfail_tendsto (Iio_mem_nhds hε_pos)
  filter_upwards [hev_exp_dist, hev_info, hev_fail_lt] with n hexp_dist hinfo hfail_lt
  rcases hinfo with ⟨_, hac, hI_le⟩
  set M : ℕ := ⌊Real.exp ((n + 1 : ℝ) * R)⌋₊
  have hM_pos : 0 < M := Nat.floor_pos.mpr (by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by positivity) hR_pos.le))
  have hM_le : (M : ℝ) ≤ Real.exp ((n + 1 : ℝ) * R) := Nat.floor_le (Real.exp_nonneg _)
  set P := jointMeasure (μ n) (κ n)
  set π_n := productMeasure (μ n) (κ n)
  set ν := marginalMeasure (μ n) (κ n)
  set A : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :=
    dirInfoTypicalSet (μ n) (κ n) ε ∩ distortionTypicalSet (μ n) (κ n) (ρ n) ε
  have hA_meas : MeasurableSet A :=
    (measurableSet_dirInfoTypicalSet (μ n) (κ n) ε).inter
      (measurableSet_distortionTypicalSet (μ n) (κ n) (ρ n) (hρ_meas n) ε)
  set L : ℝ := Real.exp ((n + 1 : ℝ) * (R₀ + 3 * ε))
  set η : ℝ := Real.exp (-((n + 1 : ℝ) * (R₀ + 4 * ε)))
  set B : Set (PrefixSpace 𝒳 n) := {x | ν.real (Prod.mk x ⁻¹' A) < η}
  have hB_meas : MeasurableSet B := by
    have hm : Measurable (fun x : PrefixSpace 𝒳 n => ν.real (Prod.mk x ⁻¹' A)) :=
      (measurable_measure_prodMk_left hA_meas).ennreal_toReal
    exact measurableSet_Iio.preimage hm
  set S : Set (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) := A ∩ (B ×ˢ Set.univ)
  have hS_meas : MeasurableSet S := hA_meas.inter (hB_meas.prod MeasurableSet.univ)
  have hπS_le : π_n S ≤ ENNReal.ofReal η := by
    dsimp only [π_n]
    rw [productMeasure_def, Measure.prod_apply hS_meas]
    calc ∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂(μ n)
        ≤ ∫⁻ _x, ENNReal.ofReal η ∂(μ n) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ B
          · have hsub : Prod.mk x ⁻¹' S ⊆ Prod.mk x ⁻¹' A :=
              Set.preimage_mono Set.inter_subset_left
            calc ν (Prod.mk x ⁻¹' S)
                ≤ ν (Prod.mk x ⁻¹' A) := measure_mono hsub
              _ = ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' A)) :=
                    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
              _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (le_of_lt hx)
          · have hempty : Prod.mk x ⁻¹' S = ∅ := by
              ext y; simp [S, hx]
            rw [hempty, measure_empty]
            exact bot_le
      _ = ENNReal.ofReal η := by simp [measure_univ]
  have hPS_le : P S ≤ ENNReal.ofReal (L * η) := by
    have hrn_le : ∀ z ∈ S, ((P.rnDeriv π_n z).toReal) ≤ L := fun z hz => by
      have hzT : z ∈ dirInfoTypicalSet (μ n) (κ n) ε := hz.1.1
      have hpart2 := (helpful_lemma_part2 hzT).2.1
      refine hpart2.trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hae_lt_top : ∀ᵐ z ∂π_n, P.rnDeriv π_n z < ∞ := Measure.rnDeriv_lt_top P π_n
    have hae_le : ∀ᵐ z ∂π_n, z ∈ S → P.rnDeriv π_n z ≤ ENNReal.ofReal L := by
      filter_upwards [hae_lt_top] with z hzt hzS
      rw [← ENNReal.ofReal_toReal hzt.ne]
      exact ENNReal.ofReal_le_ofReal (hrn_le z hzS)
    have hwith : P = π_n.withDensity (P.rnDeriv π_n) :=
      (Measure.withDensity_rnDeriv_eq P π_n hac).symm
    have hP_le : P S ≤ ENNReal.ofReal L * π_n S := by
      calc P S = (π_n.withDensity (P.rnDeriv π_n)) S := by rw [← hwith]
        _ = ∫⁻ z in S, P.rnDeriv π_n z ∂π_n := MeasureTheory.withDensity_apply _ hS_meas
        _ ≤ ∫⁻ _z in S, ENNReal.ofReal L ∂π_n :=
              setLIntegral_mono_ae measurable_const.aemeasurable hae_le
        _ = ENNReal.ofReal L * π_n S := by simp
    calc P S ≤ ENNReal.ofReal L * π_n S := hP_le
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal η := mul_le_mul_of_nonneg_left hπS_le bot_le
      _ = ENNReal.ofReal (L * η) := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
  have hL_eta : L * η = Real.exp (-((n + 1 : ℝ) * ε)) := by
    dsimp only [L, η]; rw [← Real.exp_add]; congr 1; ring
  have hμB_le : (μ n).real B ≤ Real.exp (-((n + 1 : ℝ) * ε)) + P.real Aᶜ := by
    have h1 : (μ n) B = P (B ×ˢ Set.univ) := by
      calc (μ n) B = (jointMeasure (μ n) (κ n)).fst B := by rw [jointMeasure_fst]
        _ = P (B ×ˢ Set.univ) := by rw [Measure.fst_apply hB_meas, Set.prod_univ]
    have h2 : P (B ×ˢ Set.univ) ≤ P S + P Aᶜ := by
      have hsub : B ×ˢ Set.univ ⊆ S ∪ Aᶜ := by
        intro z hz; by_cases hA_z : z ∈ A <;> [exact Or.inl ⟨hA_z, hz⟩; exact Or.inr hA_z]
      exact (measure_mono hsub).trans (measure_union_le S Aᶜ)
    have h3 : P (B ×ˢ Set.univ) ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * ε))) + P Aᶜ :=
      h2.trans (add_le_add (hPS_le.trans_eq (by rw [hL_eta])) le_rfl)
    have h4 : (μ n).real B ≤ (ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * ε))) + P Aᶜ).toReal := by
      rw [Measure.real, h1]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)
        h3
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h4
  let prodNu : Measure (Fin M → PrefixSpace 𝒴 n) := Measure.pi (fun _ : Fin M => ν)
  have hprodNu_prob : IsProbabilityMeasure prodNu := by dsimp only [prodNu]; infer_instance
  let g : PrefixSpace 𝒳 n → PrefixSpace 𝒴 n → ℝ := fun x y => if (x, y) ∈ A then 0 else 1
  have hg_meas : Measurable (Function.uncurry g) :=
    Measurable.ite hA_meas measurable_const measurable_const
  let failProd : (Fin M → PrefixSpace 𝒴 n) → ℝ :=
    fun C => ∫ x, ∏ j : Fin M, g x (C j) ∂(μ n)
  have hjoint_meas : Measurable
      (fun p : (Fin M → PrefixSpace 𝒴 n) × PrefixSpace 𝒳 n => ∏ j : Fin M, g p.2 (p.1 j)) := by
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    exact hg_meas.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have hjoint_int : Integrable
      (fun p : (Fin M → PrefixSpace 𝒴 n) × PrefixSpace 𝒳 n => ∏ j : Fin M, g p.2 (p.1 j))
      (prodNu.prod (μ n)) := by
    refine Integrable.of_bound hjoint_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    have hle1 : ∀ j : Fin M, 0 ≤ g p.2 (p.1 j) ∧ g p.2 (p.1 j) ≤ 1 := fun j => by
      dsimp only [g]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (hle1 j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hle1 j).1) (fun j _ => (hle1 j).2)
  have hFubini : ∫ C, failProd C ∂prodNu =
      ∫ x, (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M ∂(μ n) := by
    dsimp only [failProd]
    rw [← integral_prod (fun p : (Fin M → PrefixSpace 𝒴 n) × PrefixSpace 𝒳 n =>
          ∏ j : Fin M, g p.2 (p.1 j)) hjoint_int,
      integral_prod_symm _ hjoint_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hg_x_meas : Measurable (g x) := hg_meas.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.integral_fintype_prod_eq_pow (g x), Fintype.card_fin]
    congr 1
    have hind_eq : g x = (Prod.mk x ⁻¹' A)ᶜ.indicator 1 := by
      ext y; by_cases h : (x, y) ∈ A <;> simp [g, h]
    rw [hind_eq, integral_indicator_one (hA_meas.preimage measurable_prodMk_left).compl,
      measureReal_compl (hA_meas.preimage measurable_prodMk_left), probReal_univ]
  have hpt_le : ∀ x : PrefixSpace 𝒳 n,
      (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M ≤
        B.indicator 1 x + Real.exp (-((M : ℝ) * η)) := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hpow_le1 : (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
          (sub_le_self 1 measureReal_nonneg)
      linarith [Real.exp_nonneg (-((M : ℝ) * η))]
    · rw [Set.indicator_of_notMem hx, zero_add]
      have hx_ge : η ≤ ν.real (Prod.mk x ⁻¹' A) := not_lt.mp hx
      calc (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M
          ≤ Real.exp (-((M : ℝ) * ν.real (Prod.mk x ⁻¹' A))) :=
            one_sub_probReal_pow_le_exp ν _ M
        _ ≤ Real.exp (-((M : ℝ) * η)) :=
            Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx_ge (by positivity)))
  have hint_pow_int : Integrable (fun x => (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M) (μ n) := by
    have hm : Measurable (fun x : PrefixSpace 𝒳 n => (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M) :=
      ((measurable_const.sub (measurable_measure_prodMk_left
        hA_meas).ennreal_toReal)).pow_const M
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr measureReal_le_one) M)]
    exact pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
      (sub_le_self 1 measureReal_nonneg)
  have hint_rhs_int : Integrable
      (fun x : PrefixSpace 𝒳 n => B.indicator 1 x + Real.exp (-((M : ℝ) * η)))
      (μ n) :=
    (Integrable.indicator (integrable_const 1) hB_meas).add (integrable_const _)
  have hint_fail_le : ∫ C, failProd C ∂prodNu < ε / k := by
    have hBind : Integrable (B.indicator (1 : PrefixSpace 𝒳 n → ℝ)) (μ n) :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    calc ∫ C, failProd C ∂prodNu
        = ∫ x, (1 - ν.real (Prod.mk x ⁻¹' A)) ^ M ∂(μ n) := hFubini
      _ ≤ ∫ x, (B.indicator (1 : PrefixSpace 𝒳 n → ℝ) x +
            Real.exp (-((M : ℝ) * η))) ∂(μ n) :=
            integral_mono hint_pow_int hint_rhs_int hpt_le
      _ = (μ n).real B + Real.exp (-((M : ℝ) * η)) := by
            rw [integral_add hBind (integrable_const _),
              integral_indicator_one hB_meas, integral_const,
              probReal_univ, smul_eq_mul, one_mul]
      _ ≤ Real.exp (-((n + 1 : ℝ) * ε)) + P.real Aᶜ + Real.exp (-((M : ℝ) * η)) :=
            add_le_add hμB_le le_rfl
      _ < ε / k := (lt_div_iff₀' hk_pos).mpr hfail_lt
  have hex_C : ∃ C : Fin M → PrefixSpace 𝒴 n, failProd C < ε / k := by
    by_contra! hge
    have hfail_int : Integrable failProd prodNu := hjoint_int.integral_prod_left
    have hcontr : ε / k ≤ ∫ C, failProd C ∂prodNu := by
      calc ε / k = ∫ _C, (ε / k) ∂prodNu := by simp [probReal_univ]
        _ ≤ ∫ C, failProd C ∂prodNu := integral_mono (integrable_const _) hfail_int hge
    linarith
  rcases hex_C with ⟨C, hC_lt⟩
  let c : NonCausalCode 𝒳 𝒴 n M :=
    { encode := codebookEncode hM_pos A C
      measurable_encode := measurable_codebookEncode hM_pos hA_meas C
      decode := fun i j => C j i
      measurable_decode := fun _ => measurable_of_finite _ }
  refine ⟨M, c, hM_pos, hM_le, ?_⟩
  have hreprod : ∀ x, c.reproduction x = C (c.encode x) := fun x => funext fun _ => rfl
  have hdist_pt : ∀ x : PrefixSpace 𝒳 n,
      avgDistortion (ρ n) x (c.reproduction x) ≤
        (D + 2 * ε) + k * ∏ j : Fin M, g x (C j) := fun x => by
    by_cases hex : ∃ j : Fin M, (x, C j) ∈ A
    · have hmem : (x, c.reproduction x) ∈ A := by
        rw [hreprod x]
        exact codebookEncode_spec hM_pos A C hex
      have hdist_A : avgDistortion (ρ n) x (c.reproduction x) ≤ D + 2 * ε := by
        have hlt_eps := (mem_distortionTypicalSet_iff).mp hmem.2
        dsimp only at hlt_eps
        have hlt_exp : avgDistortion (ρ n) x (c.reproduction x) <
            expectedDistortion (μ n) (κ n) (ρ n) + ε := by
          linarith [(abs_lt.mp hlt_eps).2]
        linarith
      have hprod_nonneg : 0 ≤ k * ∏ j : Fin M, g x (C j) :=
        mul_nonneg hk_pos.le (Finset.prod_nonneg fun j _ => by
          dsimp only [g]; split_ifs <;> norm_num)
      linarith
    · have hprod_one : (∏ j : Fin M, g x (C j)) = 1 :=
        Finset.prod_eq_one fun j _ => by
          dsimp only [g]; rw [ite_eq_right_iff]; intro hmem; exact absurd ⟨j, hmem⟩ hex
      have hle_k := (avgDistortion_nonneg_and_le (ρ n) (hρ_nonneg n) (hk_bdd n) x
        (c.reproduction x)).2
      rw [hprod_one, mul_one]
      linarith
  have hc_int : Integrable (fun x => avgDistortion (ρ n) x (c.reproduction x)) (μ n) := by
    have hm : Measurable (fun x => avgDistortion (ρ n) x (c.reproduction x)) :=
      (measurable_avgDistortion (ρ n) (hρ_meas n)).comp
        (measurable_id.prodMk c.measurable_reproduction)
    refine Integrable.of_bound hm.aestronglyMeasurable k (Eventually.of_forall fun x => ?_)
    have hb := avgDistortion_nonneg_and_le (ρ n) (hρ_nonneg n) (hk_bdd n) x (c.reproduction x)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hprod_x_int : Integrable (fun x => ∏ j : Fin M, g x (C j)) (μ n) := by
    have hm : Measurable (fun x => ∏ j : Fin M, g x (C j)) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        hg_meas.comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    have hle1 : ∀ j : Fin M, 0 ≤ g x (C j) ∧ g x (C j) ≤ 1 := fun j => by
      dsimp only [g]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (hle1 j).1)]
    exact Finset.prod_le_one₀ (fun j _ => (hle1 j).1) (fun j _ => (hle1 j).2)
  have hrhs_int : Integrable (fun x => (D + 2 * ε) + k * ∏ j : Fin M, g x (C j)) (μ n) :=
    (integrable_const _).add (hprod_x_int.const_mul k)
  calc ∫ x, avgDistortion (ρ n) x (c.reproduction x) ∂(μ n)
      ≤ ∫ x, ((D + 2 * ε) + k * ∏ j : Fin M, g x (C j)) ∂(μ n) :=
          integral_mono hc_int hrhs_int hdist_pt
    _ = (D + 2 * ε) + k * failProd C := by
          rw [integral_add (integrable_const _) (hprod_x_int.const_mul k),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ (D + 2 * ε) + ε := by
          have hkC : k * failProd C < ε := (lt_div_iff₀' hk_pos).mp hC_lt
          linarith
    _ ≤ D + δ := by linarith

end RepairedNonCausalCoding

end Papers.arxiv_1202_0895

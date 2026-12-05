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

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Repaired Optimal Causal Reconstruction via Backward Bellman Dynamic Programming

This module proves the positive repair for Theorem 4.3 (`th6`, Eqs. (14)–(15)) of Stavrou,
Charalambous, and Kourtellaris (`arXiv:1202.0895v1`), resolving the missing backward value-function
recursion uncovered in `Papers.arxiv_1202_0895.OptimalGibbsCounterexample` on top of the
Bellman recursion and sequential KL chain rule in `Papers.arxiv_1202_0895.BellmanRecursion`.

* **Telescoping Bellman KL identity**: `bellmanExpectation` ($\int V_0 \, d\mu_0$) and
  `bellman_kl_identity`, establishing
  $$\mathbb{D}(P_{\mu, q} \parallel \mu \times P_\nu) +
    (-s)(n+1) \mathbb{E}_q[d_{0,n}] =
    \mathbb{D}(P_{\mu, q} \parallel P_{\mu, q^*}) + \mathbb{E}_{\mu_0}[V_0]$$
  in $\mathbb{R}_{\ge 0}\infty$ without integrability assumptions on competing causal channels.
* **Fixed-point Lagrangian optimality and rate-distortion attainment**:
  `klDiv_jointMeasure_prod_eq_causalMutualInfo_add_klDiv_marginal`,
  `bellman_lagrangian_le_of_fixedPoint`, `klDiv_ne_top_causalPastMeasure_of_pos`,
  `bellman_lagrangian_le_of_fixedPoint_of_pos`, `bellman_attains_rateDistortion_of_fixedPoint`, and
  `bellman_attains_rateDistortion_of_fixedPoint_of_pos`.

The specialization back to Eqs. (14)–(15) and the constructive non-vacuity witness are proved in
`Papers.arxiv_1202_0895.BellmanGibbsBridge`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section BellmanIdentity

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private lemma oneStep_klDiv_tilted {α : Type*} [MeasurableSpace α] (ξ ν₀ : Measure α)
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν₀] {f : α → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (_hB : 0 ≤ B) (hf_nonpos : ∀ x, f x ≤ 0) (hf_ge : ∀ x, -B ≤ f x) :
    klDiv ξ (ν₀.tilted f) + ENNReal.ofReal (-Real.log (∫ x, Real.exp (f x) ∂ν₀)) =
      klDiv ξ ν₀ + ENNReal.ofReal (∫ x, -f x ∂ξ) := by
  have hf_exp_meas : Measurable (fun x => Real.exp (f x)) :=
    Real.continuous_exp.measurable.comp hf_meas
  have hfν_int : Integrable (fun x => Real.exp (f x)) ν₀ :=
    Integrable.of_bound hf_exp_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (hf_nonpos x))
  have hfξ_int : Integrable f ξ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonpos (hf_nonpos x)]; linarith [hf_ge x])
  have hz_pos : 0 < ∫ x, Real.exp (f x) ∂ν₀ := integral_exp_pos hfν_int
  have hz_le : ∫ x, Real.exp (f x) ∂ν₀ ≤ 1 := by
    calc ∫ x, Real.exp (f x) ∂ν₀
        ≤ ∫ _x : α, (1 : ℝ) ∂ν₀ :=
          integral_mono hfν_int (integrable_const 1) fun x =>
            Real.exp_le_one_iff.mpr (hf_nonpos x)
      _ = 1 := by simp [probReal_univ]
  have hlog_nonneg : 0 ≤ -Real.log (∫ x, Real.exp (f x) ∂ν₀) :=
    neg_nonneg.mpr (Real.log_nonpos hz_pos.le hz_le)
  have hf_int_neg_nonneg : 0 ≤ ∫ x, -f x ∂ξ :=
    integral_nonneg fun x => neg_nonneg.mpr (hf_nonpos x)
  by_cases htop : klDiv ξ ν₀ = ∞
  · have htop_t : klDiv ξ (ν₀.tilted f) = ∞ := by
      by_contra hne
      rcases klDiv_ne_top_iff.mp hne with ⟨hac_t, hint_t⟩
      have hac : ξ ≪ ν₀ := hac_t.trans (tilted_absolutelyContinuous ν₀ f)
      have hllr := llr_tilted_right hac hfν_int
      have h_int_llr : Integrable (llr ξ ν₀) ξ := by
        have h_eq : (fun x => llr ξ ν₀ x) =ᵐ[ξ] fun x =>
            llr ξ (ν₀.tilted f) x + (f x - Real.log (∫ z, Real.exp (f z) ∂ν₀)) := by
          filter_upwards [hllr] with x hx
          linarith
        exact ((hint_t.add (hfξ_int.sub (integrable_const _))).congr h_eq.symm)
      exact absurd (klDiv_ne_top_iff.mpr ⟨hac, h_int_llr⟩) (fun h => h htop)
    rw [htop, htop_t, top_add, top_add]
  · rcases klDiv_ne_top_iff.mp htop with ⟨hac, hint⟩
    have hprob_t : IsProbabilityMeasure (ν₀.tilted f) := isProbabilityMeasure_tilted hfν_int
    have hac_t : ξ ≪ ν₀.tilted f := hac.trans (absolutelyContinuous_tilted hfν_int)
    have hint_t : Integrable (llr ξ (ν₀.tilted f)) ξ :=
      integrable_llr_tilted_right hac hfξ_int hint hfν_int
    have hkl_nonneg : 0 ≤ ∫ x, llr ξ ν₀ x ∂ξ := by
      have h := integral_llr_add_sub_measure_univ_nonneg hac hint
      simpa only [probReal_univ, add_sub_cancel_right] using h
    have hkl_t_nonneg : 0 ≤ ∫ x, llr ξ (ν₀.tilted f) x ∂ξ := by
      have h := integral_llr_add_sub_measure_univ_nonneg hac_t hint_t
      simpa only [probReal_univ, add_sub_cancel_right] using h
    rw [klDiv_of_ac_of_integrable hac_t hint_t, klDiv_of_ac_of_integrable hac hint]
    simp only [probReal_univ, add_sub_cancel_right]
    rw [← ENNReal.ofReal_add hkl_t_nonneg hlog_nonneg,
      ← ENNReal.ofReal_add hkl_nonneg hf_int_neg_nonneg,
      integral_llr_tilted_right hac hfξ_int hfν_int hint, integral_neg]
    congr 1; ring

/-- Initial-step Bellman value expectation
$\int_{\mathcal{X}_0} V_0(\emptyset, x_0) \, \mu_0(dx_0)$. -/
noncomputable def bellmanExpectation [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) : ℝ :=
  ∫ x₀ : PrefixSpace 𝒳 0,
    bellmanValue μ ρ s ν 0 (Nat.zero_le n) ((fun k : Fin 0 => Fin.elim0 k), x₀)
    ∂(μ.map (prefixTrunc (Nat.zero_le n)))

theorem bellmanExpectation_def [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) :
    bellmanExpectation μ ρ s ν =
      ∫ x₀ : PrefixSpace 𝒳 0,
        bellmanValue μ ρ s ν 0 (Nat.zero_le n) ((fun k : Fin 0 => Fin.elim0 k), x₀)
        ∂(μ.map (prefixTrunc (Nat.zero_le n))) := by
  unfold bellmanExpectation; rfl

theorem bellmanExpectation_nonneg [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    0 ≤ bellmanExpectation μ ρ s ν := by
  have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν n 0 (Nat.zero_le n)
    (by simp)
  rw [bellmanExpectation_def]
  exact integral_nonneg fun x₀ => (hb.2.2.2.2.2 _).1

/-- **Telescoping Bellman KL identity**: For any Markov causal kernel sequence `q` (without any
prior integrability or finiteness hypotheses on `q`),
$$\mathbb{D}(P_{\mu, q} \parallel \mu \times P_\nu) + (-s)(n+1) \mathbb{E}_q[d_{0,n}] =
  \mathbb{D}(P_{\mu, q} \parallel P_{\mu, q^*}) + \mathbb{E}_{\mu_0}[V_0].$$ -/
theorem bellman_kl_identity [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)]
    (q : CausalKernelSeq 𝒳 𝒴 n) [hq : ∀ i, IsMarkovKernel (q i)] :
    klDiv (jointMeasure μ (causalConvolve q)) (μ.prod (causalPastMeasure ν)) +
        ENNReal.ofReal ((-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ) =
      klDiv (jointMeasure μ (causalConvolve q))
          (jointMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν))) +
        ENNReal.ofReal (bellmanExpectation μ ρ s ν) := by
  let qStar := bellmanCausalKernelSeq μ ρ s ν
  have hqStar : ∀ i, IsMarkovKernel (qStar i) := fun i => by
    have heq : qStar i = bellmanStepKernel μ ρ s ν i := bellmanCausalKernelSeq_apply μ ρ s ν i
    rw [heq]
    exact isMarkovKernel_bellmanStepKernel μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i
  let Pq := jointMeasure μ (causalConvolve q)
  have hPq_prob : IsProbabilityMeasure Pq := by
    dsimp only [Pq]; rw [jointMeasure_def]; infer_instance
  let B : ℝ := (n + 1 : ℕ) * ((-s) * M)
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (neg_nonneg.mpr hs) hM)
  let V : Fin (n + 1) → ℝ := fun i =>
    ∫ p, bellmanValue μ ρ s ν i.val (Nat.le_of_lt_succ i.isLt) p ∂(pastJointMeasure μ q i)
  let W : Fin (n + 1) → ℝ := fun i =>
    ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
      bellmanFutureValue μ ρ s ν i.val
        (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2,
          prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1) ∂Pq
  let R : Fin (n + 1) → ℝ := fun i =>
    ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
      (-s) * ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
        (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) ∂Pq
  have hstep : ∀ i : Fin (n + 1),
      (∫⁻ p, klDiv (q i p) (qStar i p) ∂(pastJointMeasure μ q i)) + ENNReal.ofReal (V i) =
      (∫⁻ p, klDiv (q i p) (pastCausalKernelSeq (𝒳 := 𝒳) ν i p) ∂(pastJointMeasure μ q i)) +
        ENNReal.ofReal (W i + R i) := fun i => by
    have hi := Nat.le_of_lt_succ i.isLt
    have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
      (n - i.val) i.val hi rfl
    have hprob_p : IsProbabilityMeasure (pastJointMeasure μ q i) :=
      instIsProbabilityMeasure_pastJointMeasure μ q i
    let f : (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) → 𝒴 i.val → ℝ := fun p yᵢ =>
      s * ρ i p.2 (snocPast p.1 yᵢ) -
        bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)
    have hf_meas : Measurable (Function.uncurry f) :=
      ((measurable_const.mul ((hρ_meas i).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).sub
        (hb.1.comp ((measurable_snocPast.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)))
    have hf_nonpos : ∀ p yᵢ, f p yᵢ ≤ 0 := fun p yᵢ =>
      sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg i _ _))
        (hb.2.1 _).1)
    have hf_ge : ∀ p yᵢ, -B ≤ f p yᵢ := fun p yᵢ => by
      dsimp only [f, B]
      have h1 : -((-s) * M) ≤ s * ρ i p.2 (snocPast p.1 yᵢ) := by
        nlinarith [hρ_le i p.2 (snocPast p.1 yᵢ), hs]
      have h2 : bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ≤
          ((n - i.val : ℕ) : ℝ) * ((-s) * M) := (hb.2.1 _).2
      have hni : ((n - i.val : ℕ) : ℝ) + 1 ≤ (n + 1 : ℕ) := by
        norm_cast; omega
      have hsm : 0 ≤ (-s) * M := mul_nonneg (neg_nonneg.mpr hs) hM
      nlinarith
    have hpt : ∀ p,
        klDiv (q i p) (qStar i p) +
            ENNReal.ofReal (bellmanValue μ ρ s ν i.val hi p) =
          klDiv (q i p) (pastCausalKernelSeq (𝒳 := 𝒳) ν i p) +
            ENNReal.ofReal (∫ yᵢ, -f p yᵢ ∂(q i p)) := fun p => by
      have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
      have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
      have hqstar_eq : qStar i p = (ν i p.1).tilted (f p) := by
        dsimp only [qStar]
        rw [bellmanCausalKernelSeq_apply,
          bellmanStepKernel_apply_eq_tilted μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i p]
      have hZ_eq : bellmanPartitionFn μ ρ s ν i.val hi p =
          ∫ yᵢ, Real.exp (f p yᵢ) ∂(ν i p.1) := by
        rw [bellmanPartitionFn_def]
      rw [hqstar_eq, pastCausalKernelSeq_apply, bellmanValue_def, hZ_eq]
      exact oneStep_klDiv_tilted (q i p) (ν i p.1)
        (hf_meas.comp (measurable_const.prodMk measurable_id)) hB (hf_nonpos p) (hf_ge p)
    have hV_int : Integrable (bellmanValue μ ρ s ν i.val hi) (pastJointMeasure μ q i) := by
      refine Integrable.of_bound hb.2.2.2.2.1.aestronglyMeasurable B
        (Eventually.of_forall fun p => ?_)
      have hbd := hb.2.2.2.2.2 p
      rw [Real.norm_of_nonneg hbd.1]
      refine hbd.2.trans ?_
      have hni : (n - i.val + 1 : ℕ) ≤ n + 1 := by omega
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hni) (mul_nonneg (neg_nonneg.mpr hs) hM)
    let g_neg : (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) → ℝ := fun p => ∫ yᵢ, -f p yᵢ ∂(q i p)
    have hg_meas : Measurable g_neg := by
      have hf_neg_meas : Measurable (Function.uncurry fun p yᵢ => -f p yᵢ) := hf_meas.neg
      have hf_neg_nonneg : ∀ p yᵢ, 0 ≤ -f p yᵢ := fun p yᵢ => neg_nonneg.mpr (hf_nonpos p yᵢ)
      have hf_neg_le : ∀ p yᵢ, -f p yᵢ ≤ B := fun p yᵢ => by linarith [hf_ge p yᵢ]
      have hlint : Measurable fun p => ∫⁻ yᵢ, ENNReal.ofReal (-f p yᵢ) ∂(q i p) :=
        Measurable.lintegral_kernel_prod_right hf_neg_meas.ennreal_ofReal
      have heq : g_neg = fun p => (∫⁻ yᵢ, ENNReal.ofReal (-f p yᵢ) ∂(q i p)).toReal := by
        ext p
        have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
        have hi_p : Integrable (fun yᵢ => -f p yᵢ) (q i p) :=
          Integrable.of_bound
            (hf_neg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            B (Eventually.of_forall fun yᵢ => by
              rw [Real.norm_of_nonneg (hf_neg_nonneg p yᵢ)]; exact hf_neg_le p yᵢ)
        rw [← ofReal_integral_eq_lintegral_ofReal hi_p (Eventually.of_forall (hf_neg_nonneg p)),
          ENNReal.toReal_ofReal (integral_nonneg (hf_neg_nonneg p))]
      rw [heq]
      exact hlint.ennreal_toReal
    have hg_nonneg : ∀ p, 0 ≤ g_neg p := fun p =>
      integral_nonneg fun yᵢ => neg_nonneg.mpr (hf_nonpos p yᵢ)
    have hg_int : Integrable g_neg (pastJointMeasure μ q i) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
      have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
      rw [Real.norm_of_nonneg (hg_nonneg p)]
      have hi_p : Integrable (fun yᵢ => -f p yᵢ) (q i p) :=
        Integrable.of_bound
          (hf_meas.neg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          B (Eventually.of_forall fun yᵢ => by
            rw [Real.norm_of_nonneg (neg_nonneg.mpr (hf_nonpos p yᵢ))]
            linarith [hf_ge p yᵢ])
      calc g_neg p ≤ ∫ _yᵢ : 𝒴 i.val, B ∂(q i p) :=
            integral_mono hi_p (integrable_const B) fun yᵢ => by linarith [hf_ge p yᵢ]
        _ = B := by simp [probReal_univ]
    have hg_split : ∀ p, g_neg p =
        (∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p)) +
          (∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p)) := fun p => by
      have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
      have hW_p : Integrable (fun yᵢ => bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2))
          (q i p) :=
        Integrable.of_bound (hb.1.comp ((measurable_snocPast.comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_const)).aestronglyMeasurable
          B (Eventually.of_forall fun yᵢ => by
            have hbd := hb.2.1 (snocPast p.1 yᵢ, p.2)
            rw [Real.norm_of_nonneg hbd.1]
            exact hbd.2.trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_succ n)))
              (mul_nonneg (neg_nonneg.mpr hs) hM)))
      have hR_p : Integrable (fun yᵢ => (-s) * ρ i p.2 (snocPast p.1 yᵢ)) (q i p) :=
        Integrable.of_bound ((measurable_const.mul ((hρ_meas i).comp
          (measurable_const.prodMk (measurable_snocPast.comp
            (measurable_const.prodMk measurable_id)))))).aestronglyMeasurable
          ((-s) * M) (Eventually.of_forall fun yᵢ => by
            rw [Real.norm_of_nonneg (mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _))]
            exact mul_le_mul_of_nonneg_left (hρ_le i _ _) (neg_nonneg.mpr hs))
      dsimp only [g_neg, f]
      have hneg : (fun yᵢ => -(s * ρ i p.2 (snocPast p.1 yᵢ) -
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2))) =
          fun yᵢ => bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) +
            (-s) * ρ i p.2 (snocPast p.1 yᵢ) := by
        ext yᵢ; ring
      rw [hneg, integral_add hW_p hR_p]
    have hW_swap : Measurable (fun w : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
        bellmanFutureValue μ ρ s ν i.val w.swap) := hb.1.comp measurable_swap
    have hW_int : Integrable (fun p =>
        ∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p))
        (pastJointMeasure μ q i) := by
      have hm_g : Measurable (fun p =>
          ∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p)) := by
        have hmeas_un : Measurable (Function.uncurry fun
            (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) yᵢ =>
            bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) :=
          hb.1.comp ((measurable_snocPast.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
        have hlint : Measurable fun p => ∫⁻ yᵢ, ENNReal.ofReal
            (bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) ∂(q i p) :=
          Measurable.lintegral_kernel_prod_right hmeas_un.ennreal_ofReal
        have heq : (fun p =>
            ∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p)) =
            fun p => (∫⁻ yᵢ, ENNReal.ofReal
              (bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) ∂(q i p)).toReal := by
          ext p
          have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
          have hi_p : Integrable (fun yᵢ =>
              bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) (q i p) :=
            Integrable.of_bound
              (hmeas_un.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              B (Eventually.of_forall fun yᵢ => by
                have hbd := hb.2.1 (snocPast p.1 yᵢ, p.2)
                rw [Real.norm_of_nonneg hbd.1]
                exact hbd.2.trans (mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_succ n)))
                  (mul_nonneg (neg_nonneg.mpr hs) hM)))
          rw [← ofReal_integral_eq_lintegral_ofReal hi_p
              (Eventually.of_forall fun yᵢ => (hb.2.1 _).1),
            ENNReal.toReal_ofReal (integral_nonneg fun yᵢ => (hb.2.1 _).1)]
        rw [heq]
        exact hlint.ennreal_toReal
      refine Integrable.of_bound hm_g.aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
      have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
      have h_nn : 0 ≤ ∫ yᵢ,
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p) :=
        integral_nonneg fun yᵢ => (hb.2.1 _).1
      rw [Real.norm_of_nonneg h_nn]
      have hi_p : Integrable (fun yᵢ =>
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) (q i p) :=
        Integrable.of_bound (hb.1.comp ((measurable_snocPast.comp
          (measurable_const.prodMk measurable_id)).prodMk measurable_const)).aestronglyMeasurable
          B (Eventually.of_forall fun yᵢ => by
            have hbd := hb.2.1 (snocPast p.1 yᵢ, p.2)
            rw [Real.norm_of_nonneg hbd.1]
            exact hbd.2.trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_succ n)))
              (mul_nonneg (neg_nonneg.mpr hs) hM)))
      calc ∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p)
          ≤ ∫ _yᵢ : 𝒴 i.val, B ∂(q i p) := integral_mono hi_p (integrable_const B) fun yᵢ =>
            (hb.2.1 _).2.trans (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_succ n)))
              (mul_nonneg (neg_nonneg.mpr hs) hM))
        _ = B := by simp [probReal_univ]
    have hR_int : Integrable (fun p => ∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p))
        (pastJointMeasure μ q i) := by
      have hm_R : Measurable (fun p => ∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p)) := by
        have hmeas_un : Measurable (Function.uncurry fun
            (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) yᵢ =>
            (-s) * ρ i p.2 (snocPast p.1 yᵢ)) :=
          measurable_const.mul ((hρ_meas i).comp
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
        have hlint : Measurable fun p => ∫⁻ yᵢ,
            ENNReal.ofReal ((-s) * ρ i p.2 (snocPast p.1 yᵢ)) ∂(q i p) :=
          Measurable.lintegral_kernel_prod_right hmeas_un.ennreal_ofReal
        have heq : (fun p => ∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p)) =
            fun p => (∫⁻ yᵢ,
              ENNReal.ofReal ((-s) * ρ i p.2 (snocPast p.1 yᵢ)) ∂(q i p)).toReal := by
          ext p
          have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
          have hi_p : Integrable (fun yᵢ => (-s) * ρ i p.2 (snocPast p.1 yᵢ)) (q i p) :=
            Integrable.of_bound
              (hmeas_un.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              ((-s) * M) (Eventually.of_forall fun yᵢ => by
                rw [Real.norm_of_nonneg (mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _))]
                exact mul_le_mul_of_nonneg_left (hρ_le i _ _) (neg_nonneg.mpr hs))
          rw [← ofReal_integral_eq_lintegral_ofReal hi_p
              (Eventually.of_forall fun yᵢ =>
                mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _)),
            ENNReal.toReal_ofReal (integral_nonneg fun yᵢ =>
              mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _))]
        rw [heq]
        exact hlint.ennreal_toReal
      refine Integrable.of_bound hm_R.aestronglyMeasurable ((-s) * M)
        (Eventually.of_forall fun p => ?_)
      have : IsProbabilityMeasure (q i p) := (hq i).isProbabilityMeasure p
      have h_nn : 0 ≤ ∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p) :=
        integral_nonneg fun yᵢ => mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _)
      rw [Real.norm_of_nonneg h_nn]
      have hi_p : Integrable (fun yᵢ => (-s) * ρ i p.2 (snocPast p.1 yᵢ)) (q i p) :=
        Integrable.of_bound ((measurable_const.mul ((hρ_meas i).comp
          (measurable_const.prodMk (measurable_snocPast.comp
            (measurable_const.prodMk measurable_id)))))).aestronglyMeasurable
          ((-s) * M) (Eventually.of_forall fun yᵢ => by
            rw [Real.norm_of_nonneg (mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _))]
            exact mul_le_mul_of_nonneg_left (hρ_le i _ _) (neg_nonneg.mpr hs))
      calc ∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p)
          ≤ ∫ _yᵢ : 𝒴 i.val, (-s) * M ∂(q i p) := integral_mono hi_p (integrable_const _)
            fun yᵢ => mul_le_mul_of_nonneg_left (hρ_le i _ _) (neg_nonneg.mpr hs)
        _ = (-s) * M := by simp [probReal_univ]
    have hg_eq_WR : ∫ p, g_neg p ∂(pastJointMeasure μ q i) = W i + R i := by
      have hfun : g_neg = fun p =>
          (∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p)) +
            (∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p)) := funext hg_split
      rw [hfun, integral_add hW_int hR_int]
      have hW_eq : ∫ p, (∫ yᵢ, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) ∂(q i p))
          ∂(pastJointMeasure μ q i) = W i :=
        integral_snocPast_pastJointMeasure μ q i hW_swap
          (fun w => (hb.2.1 w.swap).1)
          (fun w => (hb.2.1 w.swap).2.trans (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n i.val) (Nat.le_succ n)))
            (mul_nonneg (neg_nonneg.mpr hs) hM)))
      have hR_eq : ∫ p, (∫ yᵢ, (-s) * ρ i p.2 (snocPast p.1 yᵢ) ∂(q i p))
          ∂(pastJointMeasure μ q i) = R i :=
        integral_snocPast_pastJointMeasure μ q i
          (measurable_const.mul (hρ_meas i))
          (fun w => mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _))
          (fun w => mul_le_mul_of_nonneg_left (hρ_le i _ _) (neg_nonneg.mpr hs))
      rw [hW_eq, hR_eq]
    have hlint := lintegral_congr (μ := pastJointMeasure μ q i) fun p => hpt p
    rw [lintegral_add_right _ hb.2.2.2.2.1.ennreal_ofReal,
      lintegral_add_right _ hg_meas.ennreal_ofReal] at hlint
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int
        (Eventually.of_forall fun p => (hb.2.2.2.2.2 p).1),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg),
      hg_eq_WR] at hlint
    exact hlint
  have hsum_step :
      (∑ i : Fin (n + 1), ∫⁻ p, klDiv (q i p) (qStar i p) ∂(pastJointMeasure μ q i)) +
          ∑ i : Fin (n + 1), ENNReal.ofReal (V i) =
        (∑ i : Fin (n + 1),
          ∫⁻ p, klDiv (q i p) (pastCausalKernelSeq (𝒳 := 𝒳) ν i p) ∂(pastJointMeasure μ q i)) +
          ∑ i : Fin (n + 1), ENNReal.ofReal (W i + R i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hstep i
  have hV_nonneg : ∀ i : Fin (n + 1), 0 ≤ V i := fun i => by
    have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
      (n - i.val) i.val (Nat.le_of_lt_succ i.isLt) rfl
    exact integral_nonneg fun p => (hb.2.2.2.2.2 p).1
  have hW_nonneg : ∀ i : Fin (n + 1), 0 ≤ W i := fun i => by
    have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
      (n - i.val) i.val (Nat.le_of_lt_succ i.isLt) rfl
    exact integral_nonneg fun z => (hb.2.1 _).1
  have hR_nonneg : ∀ i : Fin (n + 1), 0 ≤ R i := fun i =>
    integral_nonneg fun z => mul_nonneg (neg_nonneg.mpr hs) (hρ_nonneg i _ _)
  have hsum_V : ∑ i : Fin (n + 1), ENNReal.ofReal (V i) =
      ENNReal.ofReal (∑ i : Fin (n + 1), V i) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ => hV_nonneg i).symm
  have hsum_WR : ∑ i : Fin (n + 1), ENNReal.ofReal (W i + R i) =
      ENNReal.ofReal ((∑ i : Fin (n + 1), W i) + ∑ i : Fin (n + 1), R i) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (hW_nonneg i) (hR_nonneg i),
      Finset.sum_add_distrib]
  have hV_tele : ∑ i : Fin (n + 1), V i = bellmanExpectation μ ρ s ν + ∑ i : Fin (n + 1), W i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hV0 : V 0 = bellmanExpectation μ ρ s ν := by
      have hb0 := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν n 0
        (Nat.zero_le n) (by simp)
      dsimp only [V]
      rw [show (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from rfl,
        integral_pastJointMeasure_zero μ q hb0.2.2.2.2.1 (fun p => (hb0.2.2.2.2.2 p).1)
          (fun p => (hb0.2.2.2.2.2 p).2), bellmanExpectation_def]
    have hWn : W (Fin.last n) = 0 := by
      dsimp only [W]
      simp only [Fin.val_last, bellmanFutureValue_self, integral_zero]
    have hVW : ∑ m : Fin n, V m.succ = ∑ m : Fin n, W m.castSucc := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm1 : m.val + 1 ≤ n := m.isLt
      exact (integral_bellmanFutureValue_eq_integral_bellmanValue_succ μ ρ hρ_meas hM hρ_nonneg
        hρ_le hs ν q m.val hm1).symm
    rw [hV0, hWn, add_zero, hVW]
  have hR_sum : ∑ i : Fin (n + 1), R i =
      (-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ := by
    have hR_int : ∀ i : Fin (n + 1),
        Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) Pq := fun i =>
      Integrable.of_bound ((hρ_meas i).comp (((measurable_prefixTrunc _).comp measurable_fst).prodMk
        ((measurable_prefixTrunc _).comp measurable_snd))).aestronglyMeasurable M
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (hρ_nonneg i _ _)]; exact hρ_le i _ _)
    have hR_eq : ∀ i : Fin (n + 1), R i = (-s) * ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
        ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) ∂Pq := fun i =>
      integral_const_mul (-s) _
    simp_rw [hR_eq]
    rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hR_int i)]
    have havg : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        ∑ i : Fin (n + 1), ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) =
        fun z => (n + 1 : ℝ) * avgDistortion ρ z.1 z.2 := by
      ext z
      rw [avgDistortion_def, totalDistortion_def, mul_div_cancel₀ _ (by positivity)]
    rw [havg, integral_const_mul (n + 1 : ℝ) _, ← expectedDistortion_def]
    ring
  rw [← klDiv_jointMeasure_causalConvolve μ q qStar,
    ← klDiv_jointMeasure_causalConvolve μ q (pastCausalKernelSeq (𝒳 := 𝒳) ν),
    jointMeasure_pastCausalKernelSeq, hsum_V, hsum_WR, hV_tele, hR_sum] at hsum_step
  have hW_sum_nn : 0 ≤ ∑ i : Fin (n + 1), W i := Finset.sum_nonneg fun i _ => hW_nonneg i
  have hbE_nn : 0 ≤ bellmanExpectation μ ρ s ν :=
    bellmanExpectation_nonneg μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
  have hdist_nn : 0 ≤ (-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ := by
    rw [← hR_sum]; exact Finset.sum_nonneg fun i _ => hR_nonneg i
  rw [add_comm (bellmanExpectation μ ρ s ν) _,
    ENNReal.ofReal_add hW_sum_nn hbE_nn, ENNReal.ofReal_add hW_sum_nn hdist_nn,
    ← add_assoc, ← add_assoc] at hsum_step
  rw [add_comm _ (ENNReal.ofReal (∑ i, W i)),
    add_comm _ (ENNReal.ofReal (∑ i, W i))] at hsum_step
  rw [add_assoc (ENNReal.ofReal (∑ i, W i)),
    add_assoc (ENNReal.ofReal (∑ i, W i))] at hsum_step
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum_step).symm

/-- Decomposition of $\mathbb{D}(P_{\mu, \kappa} \parallel \mu \times \nu_0)$ into causal mutual
information plus the marginal KL divergence $\mathbb{D}(\nu_\kappa \parallel \nu_0)$. -/
theorem klDiv_jointMeasure_prod_eq_causalMutualInfo_add_klDiv_marginal {n : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)]
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (κ : Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)) [IsMarkovKernel κ]
    (ν₀ : Measure (PrefixSpace 𝒴 n)) [IsProbabilityMeasure ν₀] :
    klDiv (jointMeasure μ κ) (μ.prod ν₀) =
      causalMutualInfo μ κ + klDiv (marginalMeasure μ κ) ν₀ := by
  rw [jointMeasure_def, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  simp_rw [Kernel.const_apply]
  rw [← InformationTheory.channelMutualInfo_add_klDiv_comp μ κ ν₀,
    causalMutualInfo_eq_channelMutualInfo, marginalMeasure_def]

end BellmanIdentity

section FixedPointOptimality

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private lemma avgDistortion_integrable_of_bound {n : ℕ}
    (P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n)) [IsProbabilityMeasure P]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) :
    Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) P := by
  have hmeas : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      avgDistortion ρ z.1 z.2) := by
    have hfun : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => (∑ i : Fin (n + 1), Function.uncurry (ρ i)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
            prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) / (n + 1 : ℝ) := by
      ext z; rw [avgDistortion_def, totalDistortion_def]; rfl
    rw [hfun]
    exact (Finset.measurable_sum Finset.univ fun i _ => (hρ_meas i).comp
      (((measurable_prefixTrunc _).comp measurable_fst).prodMk
        ((measurable_prefixTrunc _).comp measurable_snd))).div_const _
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun z => ?_)
  have h_nn : 0 ≤ avgDistortion ρ z.1 z.2 := by
    rw [avgDistortion_def, totalDistortion_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  rw [Real.norm_of_nonneg h_nn, avgDistortion_def, totalDistortion_def,
    div_le_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
  calc ∑ i : Fin (n + 1), ρ i _ _
      ≤ ∑ _i : Fin (n + 1), M := Finset.sum_le_sum fun i _ => hρ_le i _ _
    _ = M * (n + 1 : ℝ) := by simp [mul_comm]

/-- **Repaired Bellman fixed-point optimality for Eq. (13)**: When the backward Bellman causal
kernel sequence $q^*$ reproduces the reference marginal ($P_{\mu, q^*}^{Y} = P_\nu$), $q^*$ lies in
`causalLagrangianDomain μ ρ`, attains
$\mathcal{L}(\mu, \rho, D, s, \overrightarrow{q}^*) = s D + \frac{1}{n+1}\mathbb{E}_{\mu_0}[V_0]$,
and minimizes $\mathcal{L}(\mu, \rho, D, s, \cdot)$ over all channels $\kappa$ in
`causalLagrangianDomain μ ρ` satisfying $\mathbb{D}(\nu_\kappa \parallel P_\nu) < \infty$. -/
theorem bellman_lagrangian_le_of_fixedPoint
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hfix : marginalMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      causalPastMeasure ν) :
    causalConvolve (bellmanCausalKernelSeq μ ρ s ν) ∈ causalLagrangianDomain μ ρ ∧
    causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) ∧
    ∀ κ ∈ causalLagrangianDomain μ ρ,
      klDiv (marginalMeasure μ κ) (causalPastMeasure ν) ≠ ∞ →
      causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ≤
        causalLagrangian μ ρ D s κ := by
  let qStar := bellmanCausalKernelSeq μ ρ s ν
  have hqStar : ∀ i, IsMarkovKernel (qStar i) := fun i => by
    have heq : qStar i = bellmanStepKernel μ ρ s ν i := bellmanCausalKernelSeq_apply μ ρ s ν i
    rw [heq]
    exact isMarkovKernel_bellmanStepKernel μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i
  let κStar := causalConvolve qStar
  have hκStar_m : IsMarkovKernel κStar := instIsMarkovKernel_causalConvolve qStar
  have hprob_Star : IsProbabilityMeasure (jointMeasure μ κStar) := by
    rw [jointMeasure_def]; infer_instance
  have hid_Star := bellman_kl_identity μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν qStar
  rw [InformationTheory.klDiv_self, zero_add,
    klDiv_jointMeasure_prod_eq_causalMutualInfo_add_klDiv_marginal, hfix,
    InformationTheory.klDiv_self, add_zero] at hid_Star
  have hmi_Star_fin : causalMutualInfo μ κStar ≠ ∞ := by
    intro htop
    rw [htop, top_add] at hid_Star
    exact ENNReal.ofReal_ne_top hid_Star.symm
  have hdist_Star_nn : 0 ≤ (-s) * (n + 1 : ℝ) * expectedDistortion μ κStar ρ := by
    refine mul_nonneg (mul_nonneg (neg_nonneg.mpr hs) (by positivity)) ?_
    rw [expectedDistortion_def]
    refine integral_nonneg fun z => ?_
    rw [avgDistortion_def, totalDistortion_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  have hE_nn : 0 ≤ bellmanExpectation μ ρ s ν :=
    bellmanExpectation_nonneg μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
  have hreal_Star : (causalMutualInfo μ κStar).toReal +
      (-s) * (n + 1 : ℝ) * expectedDistortion μ κStar ρ =
      bellmanExpectation μ ρ s ν := by
    have hcon := congrArg ENNReal.toReal hid_Star
    rw [ENNReal.toReal_add hmi_Star_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hdist_Star_nn, ENNReal.toReal_ofReal hE_nn] at hcon
    exact hcon
  have hlag_Star : causalLagrangian μ ρ D s κStar =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) := by
    rw [causalLagrangian_def, ← hreal_Star]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hdom_Star : κStar ∈ causalLagrangianDomain μ ρ :=
    (mem_causalLagrangianDomain_iff).mpr ⟨causalConvolve_mem_causalChannelSet qStar, hmi_Star_fin,
      avgDistortion_integrable_of_bound (jointMeasure μ κStar) ρ hρ_meas hρ_nonneg hρ_le⟩
  refine ⟨hdom_Star, hlag_Star, fun κ hκ hkl_m_fin => ?_⟩
  rw [hlag_Star]
  rcases (mem_causalLagrangianDomain_iff).mp hκ with ⟨hκ_chan, hκ_fin, _⟩
  rcases (mem_causalChannelSet_iff).mp hκ_chan with ⟨q, hq, rfl⟩
  have hκ_m : IsMarkovKernel (causalConvolve q) := instIsMarkovKernel_causalConvolve q
  have hprob_q : IsProbabilityMeasure (jointMeasure μ (causalConvolve q)) := by
    rw [jointMeasure_def]; infer_instance
  have hid_q := bellman_kl_identity μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν q
  rw [klDiv_jointMeasure_prod_eq_causalMutualInfo_add_klDiv_marginal] at hid_q
  have hdpi : klDiv (marginalMeasure μ (causalConvolve q)) (causalPastMeasure ν) ≤
      klDiv (jointMeasure μ (causalConvolve q)) (jointMeasure μ κStar) := by
    have h1 : (jointMeasure μ (causalConvolve q)).map Prod.snd =
        marginalMeasure μ (causalConvolve q) := by
      rw [← Measure.snd, jointMeasure_snd]
    have h2 : (jointMeasure μ κStar).map Prod.snd = causalPastMeasure ν := by
      rw [← Measure.snd, jointMeasure_snd, hfix]
    rw [← h1, ← h2]
    exact InformationTheory.klDiv_map_le _ _ measurable_snd
  have hle_enn : ENNReal.ofReal (bellmanExpectation μ ρ s ν) ≤
      causalMutualInfo μ (causalConvolve q) +
        ENNReal.ofReal ((-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ) := by
    have hle1 : klDiv (marginalMeasure μ (causalConvolve q)) (causalPastMeasure ν) +
        ENNReal.ofReal (bellmanExpectation μ ρ s ν) ≤
        klDiv (jointMeasure μ (causalConvolve q)) (jointMeasure μ κStar) +
          ENNReal.ofReal (bellmanExpectation μ ρ s ν) :=
      add_le_add hdpi le_rfl
    rw [← hid_q] at hle1
    have hle2 : klDiv (marginalMeasure μ (causalConvolve q)) (causalPastMeasure ν) +
        ENNReal.ofReal (bellmanExpectation μ ρ s ν) ≤
        klDiv (marginalMeasure μ (causalConvolve q)) (causalPastMeasure ν) +
          (causalMutualInfo μ (causalConvolve q) +
            ENNReal.ofReal ((-s) * (n + 1 : ℝ) *
              expectedDistortion μ (causalConvolve q) ρ)) := by
      simpa only [add_assoc, add_left_comm, add_comm] using hle1
    exact (ENNReal.add_le_add_iff_left hkl_m_fin).mp hle2
  have hdist_q_nn : 0 ≤ (-s) * (n + 1 : ℝ) *
      expectedDistortion μ (causalConvolve q) ρ := by
    refine mul_nonneg (mul_nonneg (neg_nonneg.mpr hs) (by positivity)) ?_
    rw [expectedDistortion_def]
    refine integral_nonneg fun z => ?_
    rw [avgDistortion_def, totalDistortion_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  have hsum_fin : causalMutualInfo μ (causalConvolve q) +
      ENNReal.ofReal ((-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hκ_fin, ENNReal.ofReal_ne_top⟩
  have hle_real := ENNReal.toReal_mono hsum_fin hle_enn
  rw [ENNReal.toReal_ofReal hE_nn, ENNReal.toReal_add hκ_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hdist_q_nn] at hle_real
  rw [causalLagrangian_def]
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hle_real hn1.le
  have hsimp : (-s) * (n + 1 : ℝ) * expectedDistortion μ (causalConvolve q) ρ / (n + 1 : ℝ) =
      (-s) * expectedDistortion μ (causalConvolve q) ρ := by
    field_simp [hn1.ne']
  rw [add_div, hsimp] at hdiv
  linarith

/-- On finite reproduction alphabets with strictly positive reference transition probabilities
$\nu_i(y_i \mid y^{i-1}) > 0$, every probability measure has finite relative entropy with respect
to $P_\nu$. -/
theorem klDiv_ne_top_causalPastMeasure_of_pos [∀ t, Finite (𝒴 t)]
    [∀ t, MeasurableSingletonClass (𝒴 t)] {n : ℕ} (η : Measure (PrefixSpace 𝒴 n))
    [IsProbabilityMeasure η]
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hpos : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val) (yᵢ : 𝒴 i.val), 0 < ν i yPrev {yᵢ}) :
    klDiv η (causalPastMeasure ν) ≠ ∞ := by
  have hprob : IsProbabilityMeasure (causalPastMeasure ν) :=
    instIsProbabilityMeasure_causalPastMeasure ν
  let : Fintype (PrefixSpace 𝒴 n) := Fintype.ofFinite (PrefixSpace 𝒴 n)
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (fun y => (causalPastMeasure_singleton_pos ν hpos y).ne')]
  exact ENNReal.ofReal_ne_top

/-- **Unrestricted fixed-point Lagrangian optimality on strictly positive finite alphabets**:
combining `bellman_lagrangian_le_of_fixedPoint` with `klDiv_ne_top_causalPastMeasure_of_pos`, `q*`
globally minimizes `causalLagrangian μ ρ D s` over the entire `causalLagrangianDomain μ ρ`,
attaining `sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ)`. -/
theorem bellman_lagrangian_le_of_fixedPoint_of_pos
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    [∀ t, Finite (𝒴 t)] [∀ t, MeasurableSingletonClass (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hpos : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val) (yᵢ : 𝒴 i.val), 0 < ν i yPrev {yᵢ})
    (hfix : marginalMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      causalPastMeasure ν) :
    causalConvolve (bellmanCausalKernelSeq μ ρ s ν) ∈ causalLagrangianDomain μ ρ ∧
    causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) ∧
    (∀ κ ∈ causalLagrangianDomain μ ρ,
      causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ≤
        causalLagrangian μ ρ D s κ) ∧
    sInf (causalLagrangian μ ρ D s '' causalLagrangianDomain μ ρ) =
      causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) := by
  have : ∀ t, StandardBorelSpace (𝒴 t) := fun _ => inferInstance
  rcases bellman_lagrangian_le_of_fixedPoint μ ρ hρ_meas hM hρ_nonneg hρ_le D hs ν hfix with
    ⟨hdom, heq, hle⟩
  have hle_all : ∀ κ ∈ causalLagrangianDomain μ ρ,
      causalLagrangian μ ρ D s (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ≤
        causalLagrangian μ ρ D s κ := fun κ hκ => by
    rcases (mem_causalLagrangianDomain_iff).mp hκ with ⟨hκ_chan, _, _⟩
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ_chan
    have : IsProbabilityMeasure (marginalMeasure μ κ) := by
      rw [marginalMeasure_def]; infer_instance
    exact hle κ hκ (klDiv_ne_top_causalPastMeasure_of_pos (marginalMeasure μ κ) ν hpos)
  refine ⟨hdom, heq, hle_all, le_antisymm ?_ ?_⟩
  · exact csInf_le (bddBelow_causalLagrangian_of_nonneg μ ρ hρ_nonneg D hs)
      ⟨causalConvolve (bellmanCausalKernelSeq μ ρ s ν), hdom, rfl⟩
  · refine le_csInf ⟨_, causalConvolve (bellmanCausalKernelSeq μ ρ s ν), hdom, rfl⟩ ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hle_all κ hκ

/-- **Direct attainment of $R_{0,n}^c(D)$ by a Bellman fixed point**: If `q*` satisfies the
fixed-point condition $P_{\mu, q^*}^{Y} = P_\nu$ and distortion equality
$\mathbb{E}_{q^*}[d_{0,n}] = D$ (for any $s \le 0$), and every finite-information feasible channel
has finite marginal divergence to $P_\nu$, then $q^*$ attains $R_{0,n}^c(D)$ and
$R_{0,n}^c(D) = s D + \frac{1}{n+1} \mathbb{E}_{\mu_0}[V_0]$. -/
theorem bellman_attains_rateDistortion_of_fixedPoint
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hfix : marginalMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      causalPastMeasure ν)
    (hdist : expectedDistortion μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ρ = D)
    (hfin_marg : ∀ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ ≠ ∞ →
      klDiv (marginalMeasure μ κ) (causalPastMeasure ν) ≠ ∞) :
    causalConvolve (bellmanCausalKernelSeq μ ρ s ν) ∈ feasibleCausalKernels μ ρ D ∧
    causalMutualInfo μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) / (n + 1 : ℝ≥0∞) =
      causalInfoRateDistortion μ ρ D ∧
    (causalInfoRateDistortion μ ρ D).toReal =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) := by
  let qStar := bellmanCausalKernelSeq μ ρ s ν
  have hqStar : ∀ i, IsMarkovKernel (qStar i) := fun i => by
    have heq : qStar i = bellmanStepKernel μ ρ s ν i := bellmanCausalKernelSeq_apply μ ρ s ν i
    rw [heq]
    exact isMarkovKernel_bellmanStepKernel μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i
  let κStar := causalConvolve qStar
  have hκStar_m : IsMarkovKernel κStar := instIsMarkovKernel_causalConvolve qStar
  have hprob_Star : IsProbabilityMeasure (jointMeasure μ κStar) := by
    rw [jointMeasure_def]; infer_instance
  rcases bellman_lagrangian_le_of_fixedPoint μ ρ hρ_meas hM hρ_nonneg hρ_le D hs ν hfix with
    ⟨hdom_Star, hlag_Star, hle_Star⟩
  rcases (mem_causalLagrangianDomain_iff).mp hdom_Star with ⟨hchan_Star, hfin_Star, hint_Star⟩
  have hfeas_Star : κStar ∈ feasibleCausalKernels μ ρ D :=
    (mem_feasibleCausalKernels_iff).mpr ⟨hchan_Star, hint_Star, hdist.le⟩
  have hopt : causalMutualInfo μ κStar / (n + 1 : ℝ≥0∞) = causalInfoRateDistortion μ ρ D := by
    rw [causalInfoRateDistortion_def]
    refine le_antisymm ?_ (iInf_le_of_le κStar (iInf_le_of_le hfeas_Star le_rfl))
    refine le_iInf fun κ => le_iInf fun hκ => ?_
    by_cases hmi : causalMutualInfo μ κ = ∞
    · rw [hmi, ENNReal.top_div]
      exact le_top
    · have hκ_mem := (mem_feasibleCausalKernels_iff).mp hκ
      have hκ_dom : κ ∈ causalLagrangianDomain μ ρ :=
        (mem_causalLagrangianDomain_iff).mpr ⟨hκ_mem.1, hmi, hκ_mem.2.1⟩
      have hlag_le := hle_Star κ hκ_dom (hfin_marg κ hκ hmi)
      rw [causalLagrangian_def, causalLagrangian_def, hdist, sub_self, mul_zero,
        sub_zero] at hlag_le
      have hreal_le : (causalMutualInfo μ κStar).toReal / (n + 1 : ℝ) ≤
          (causalMutualInfo μ κ).toReal / (n + 1 : ℝ) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hs) (sub_nonpos.mpr hκ_mem.2.2)]
      have hreal_enn : (causalMutualInfo μ κStar).toReal ≤ (causalMutualInfo μ κ).toReal :=
        (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (n + 1 : ℝ))).mp hreal_le
      have hmi_le : causalMutualInfo μ κStar ≤ causalMutualInfo μ κ :=
        (ENNReal.toReal_le_toReal hfin_Star hmi).mp hreal_enn
      exact ENNReal.div_le_div_right hmi_le _
  have hR_real : (causalInfoRateDistortion μ ρ D).toReal =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) := by
    rw [← hopt, ENNReal.toReal_div, show (n + 1 : ℝ≥0∞).toReal = (n + 1 : ℝ) by norm_cast,
      ← hlag_Star, causalLagrangian_def, hdist, sub_self, mul_zero, sub_zero]
  exact ⟨hfeas_Star, hopt, hR_real⟩

/-- Unconditional attainment of $R_{0,n}^c(D)$ for strictly positive finite reference kernels
$\nu_i(y_i \mid y^{i-1}) > 0$ under fixed-point marginal and distortion equality. -/
theorem bellman_attains_rateDistortion_of_fixedPoint_of_pos
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    [∀ t, Finite (𝒴 t)] [∀ t, MeasurableSingletonClass (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hpos : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val) (yᵢ : 𝒴 i.val), 0 < ν i yPrev {yᵢ})
    (hfix : marginalMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) =
      causalPastMeasure ν)
    (hdist : expectedDistortion μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ρ = D) :
    causalConvolve (bellmanCausalKernelSeq μ ρ s ν) ∈ feasibleCausalKernels μ ρ D ∧
    causalMutualInfo μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) / (n + 1 : ℝ≥0∞) =
      causalInfoRateDistortion μ ρ D ∧
    (causalInfoRateDistortion μ ρ D).toReal =
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) := by
  have : ∀ t, StandardBorelSpace (𝒴 t) := fun _ => inferInstance
  refine bellman_attains_rateDistortion_of_fixedPoint μ ρ hρ_meas hM hρ_nonneg hρ_le D hs ν
    hfix hdist fun κ hκ _ => ?_
  have : IsMarkovKernel κ :=
    isMarkovKernel_of_mem_causalChannelSet ((mem_feasibleCausalKernels_iff).mp hκ).1
  have : IsProbabilityMeasure (marginalMeasure μ κ) := by
    rw [marginalMeasure_def]; infer_instance
  exact klDiv_ne_top_causalPastMeasure_of_pos (marginalMeasure μ κ) ν hpos

end FixedPointOptimality

end Papers.arxiv_1202_0895

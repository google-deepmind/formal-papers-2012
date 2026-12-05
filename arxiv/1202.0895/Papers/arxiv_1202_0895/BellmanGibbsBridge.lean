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

public import Papers.arxiv_1202_0895.BellmanOptimal

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Specialization of the Repaired Bellman Solution to Gibbs Eqs. (14)–(15) and Non-Vacuity Witness

This module specializes the backward Bellman dynamic programming repair from
`Papers.arxiv_1202_0895.BellmanOptimal` back to the uncoupled Gibbs equations (14)–(15) of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`) in cases where continuation values are
constant, and supplies a concrete fixed-point non-vacuity witness:

* **Special cases recovering Eqs. (14)–(15)**:
  `bellmanStepKernel_eq_gibbsStepKernel_of_futureIndepLast`,
  `bellmanCausalKernelSeq_isGibbs_of_futureConst`, `bellmanStepKernel_horizon_zero`,
  `prefixStepKernel_pi_eq_of_singleton_pos`, `bellmanFutureValue_const_of_indep_stepKernel`, and
  `bellmanCausalKernelSeq_isGibbs_of_product`.
* **Non-vacuity fixed-point witness**: `exists_bellman_fixedPoint_witness` ($n = 1$, i.i.d. uniform
  binary source, Hamming distortion, $D = 1/3$, $s = -\log 2$, giving
  $R_{0,1}^c(1/3) = \frac{5}{3}\log 2 - \log 3 > 0$).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section GibbsSpecialCases

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- Whenever the step-$i$ Bellman continuation value $W_i(y^{i-1} \circ y_i, x^i)$ is independent
of the current symbol $y_i$ at history $p = (y^{i-1}, x^i)$, the Bellman kernel step coincides
with the myopic Eq. (14) Gibbs kernel `gibbsStepKernel ρ s ν i p` and `bellmanValue` splits as
$w - \log Z_i^{\mathrm{Gibbs}}(p)$. -/
theorem bellmanStepKernel_eq_gibbsStepKernel_of_futureIndepLast
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1))
    (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) {w : ℝ}
    (hW : ∀ yᵢ : 𝒴 i.val, bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) = w) :
    bellmanPartitionFn μ ρ s ν i.val (Nat.le_of_lt_succ i.isLt) p =
      Real.exp (-w) * gibbsPartitionFn ρ s ν i p ∧
    bellmanValue μ ρ s ν i.val (Nat.le_of_lt_succ i.isLt) p =
      w - Real.log (gibbsPartitionFn ρ s ν i p) ∧
    bellmanStepKernel μ ρ s ν i p = gibbsStepKernel ρ s ν i p := by
  have hi := Nat.le_of_lt_succ i.isLt
  have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
  have hZ : bellmanPartitionFn μ ρ s ν i.val hi p =
      Real.exp (-w) * gibbsPartitionFn ρ s ν i p := by
    rw [bellmanPartitionFn_def, gibbsPartitionFn_def]
    have hfun : (fun yᵢ : 𝒴 i.val =>
        Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ) -
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2))) =
        fun yᵢ => Real.exp (-w) * Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) := by
      ext yᵢ
      rw [hW yᵢ, sub_eq_add_neg, Real.exp_add, mul_comm]
    rw [hfun, integral_const_mul]
  have hz_pos : 0 < gibbsPartitionFn ρ s ν i p :=
    (gibbsPartitionFn_pos_and_le_one ρ hρ_meas hρ_nonneg hs ν i p).1
  have hV : bellmanValue μ ρ s ν i.val hi p = w - Real.log (gibbsPartitionFn ρ s ν i p) := by
    rw [bellmanValue_def, hZ, Real.log_mul (Real.exp_pos _).ne' hz_pos.ne', Real.log_exp]
    ring
  have hker : bellmanStepKernel μ ρ s ν i p = gibbsStepKernel ρ s ν i p := by
    ext t ht
    rw [bellmanStepKernel_apply_eq_tilted μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i p,
      gibbsStepKernel_apply ρ hρ_meas hρ_nonneg hs ν i p,
      tilted_apply' _ _ ht, withDensity_apply _ ht]
    refine setLIntegral_congr_fun ht fun yᵢ _ => ?_
    have hden_eq : (∫ y : 𝒴 i.val,
        Real.exp (s * ρ i p.2 (snocPast p.1 y) -
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 y, p.2)) ∂(ν i p.1)) =
        Real.exp (-w) * gibbsPartitionFn ρ s ν i p := by
      rw [← bellmanPartitionFn_def]; exact hZ
    rw [hden_eq, hW yᵢ, sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (s * _)) _,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  exact ⟨hZ, hV, hker⟩

/-- Whenever every continuation value $W_i$ is constant, the Bellman kernel sequence `q*` has
the exact Eq. (14) Gibbs product form (`IsGibbsCausalKernelSeq`) and for every Markov causal
kernel sequence `q`, $s D + \frac{1}{n+1}\mathbb{E}_{\mu_0}[V_0]$ coincides with the Eq. (15)
formula `gibbsRateDistortionRHS μ ρ D s ν q`. -/
theorem bellmanCausalKernelSeq_isGibbs_of_futureConst
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hW : ∀ i : Fin (n + 1), ∃ c : ℝ,
      ∀ p : PrefixSpace 𝒴 i.val × PrefixSpace 𝒳 i.val, bellmanFutureValue μ ρ s ν i.val p = c) :
    IsGibbsCausalKernelSeq ρ s ν (bellmanCausalKernelSeq μ ρ s ν) ∧
    ∀ (q : CausalKernelSeq 𝒳 𝒴 n), (∀ i, IsMarkovKernel (q i)) →
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) =
        gibbsRateDistortionRHS μ ρ D s ν q := by
  choose c hc using hW
  have hgibbs : IsGibbsCausalKernelSeq ρ s ν (bellmanCausalKernelSeq μ ρ s ν) := by
    rw [isGibbsCausalKernelSeq_def]
    intro i p
    rw [bellmanCausalKernelSeq_apply]
    exact (bellmanStepKernel_eq_gibbsStepKernel_of_futureIndepLast μ ρ hρ_meas hM hρ_nonneg hρ_le
      hs ν i p fun yᵢ => hc i (snocPast p.1 yᵢ, p.2)).2.2
  refine ⟨hgibbs, fun q hq => ?_⟩
  let Pq := jointMeasure μ (causalConvolve q)
  have hPq_prob : IsProbabilityMeasure Pq := by
    dsimp only [Pq]; rw [jointMeasure_def]; infer_instance
  let V : Fin (n + 1) → ℝ := fun i =>
    ∫ p, bellmanValue μ ρ s ν i.val (Nat.le_of_lt_succ i.isLt) p ∂(pastJointMeasure μ q i)
  have hcn : c (Fin.last n) = 0 := by
    have h0 : ∫ _z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, c (Fin.last n) ∂Pq = c (Fin.last n) := by
      simp [probReal_univ]
    have h1 : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => c (Fin.last n)) = fun z =>
        bellmanFutureValue μ ρ s ν n (z.2, z.1) := by
      ext z
      exact (hc (Fin.last n) (z.2, z.1)).symm
    rw [← h0, h1]
    simp only [bellmanFutureValue_self, integral_zero]
  have hV_tele : ∑ i : Fin (n + 1), V i =
      bellmanExpectation μ ρ s ν + ∑ i : Fin (n + 1), c i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hV0 : V 0 = bellmanExpectation μ ρ s ν := by
      have hb0 := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν n 0
        (Nat.zero_le n) (by simp)
      dsimp only [V]
      rw [show (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from rfl,
        integral_pastJointMeasure_zero μ q hb0.2.2.2.2.1 (fun p => (hb0.2.2.2.2.2 p).1)
          (fun p => (hb0.2.2.2.2.2 p).2), bellmanExpectation_def]
    have hVW : ∑ m : Fin n, V m.succ = ∑ m : Fin n, c m.castSucc := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm1 : m.val + 1 ≤ n := m.isLt
      dsimp only [V]
      rw [show m.succ = ⟨m.val + 1, Nat.lt_succ_of_le hm1⟩ from rfl,
        ← integral_bellmanFutureValue_eq_integral_bellmanValue_succ μ ρ hρ_meas hM hρ_nonneg
          hρ_le hs ν q m.val hm1]
      have hfun : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          bellmanFutureValue μ ρ s ν m.val
            (prefixTrunc (Nat.le_of_succ_le hm1) z.2,
              prefixTrunc (Nat.le_of_succ_le hm1) z.1)) = fun _ => c m.castSucc := by
        ext z; exact hc m.castSucc _
      rw [hfun]
      simp [probReal_univ]
    rw [hV0, hcn, add_zero, hVW]
  have hlog_eq : ∀ i : Fin (n + 1),
      ∫ z : PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val,
        Real.log (gibbsPartitionFn ρ s ν i (z.2, z.1))
        ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) ⊗ₘ (causalPrefixPastKernel q i)) =
      c i - V i := fun i => by
    have hi := Nat.le_of_lt_succ i.isLt
    have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
      (n - i.val) i.val hi rfl
    have hprob_p : IsProbabilityMeasure (pastJointMeasure μ q i) :=
      instIsProbabilityMeasure_pastJointMeasure μ q i
    have hmeas_log : Measurable (fun p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val =>
        Real.log (gibbsPartitionFn ρ s ν i p)) :=
      Real.measurable_log.comp (measurable_gibbsPartitionFn ρ hρ_meas hρ_nonneg hs ν i)
    have hswap_int :
        ∫ z : PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val,
          Real.log (gibbsPartitionFn ρ s ν i (z.2, z.1))
          ∂((μ.map (prefixTrunc hi)) ⊗ₘ (causalPrefixPastKernel q i)) =
        ∫ p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val,
          Real.log (gibbsPartitionFn ρ s ν i p) ∂(pastJointMeasure μ q i) := by
      rw [pastJointMeasure_eq_map_swap_causalPrefixPastKernel μ q i,
        integral_map measurable_swap.aemeasurable hmeas_log.aestronglyMeasurable]
      rfl
    have hlog_fun : (fun p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val =>
        Real.log (gibbsPartitionFn ρ s ν i p)) =
        fun p => c i - bellmanValue μ ρ s ν i.val hi p := by
      ext p
      have hsplit := (bellmanStepKernel_eq_gibbsStepKernel_of_futureIndepLast μ ρ hρ_meas hM
        hρ_nonneg hρ_le hs ν i p fun yᵢ => hc i (snocPast p.1 yᵢ, p.2)).2.1
      linarith
    have hV_int : Integrable (bellmanValue μ ρ s ν i.val hi) (pastJointMeasure μ q i) := by
      refine Integrable.of_bound hb.2.2.2.2.1.aestronglyMeasurable
        (((n - i.val : ℕ) + 1 : ℕ) * ((-s) * M)) (Eventually.of_forall fun p => ?_)
      have hbd := hb.2.2.2.2.2 p
      rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
    rw [hswap_int, hlog_fun, integral_sub (integrable_const _) hV_int]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, V]
  rw [gibbsRateDistortionRHS_def]
  simp_rw [hlog_eq]
  rw [Finset.sum_sub_distrib, hV_tele]
  ring

/-- **Horizon-$0$ reduction**: When $n = 0$, there is no future step ($W_0 \equiv 0$), so the
Bellman recursion specializes identically to the Gibbs kernel Eq. (14) and Eq. (15) holds
unconditionally. -/
theorem bellmanStepKernel_horizon_zero
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    (μ : Measure (PrefixSpace 𝒳 0)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 0) (hρ_meas : ∀ i : Fin 1, Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin 1) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin 1) x y, ρ i x y ≤ M) (D : ℝ) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin 1, Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    IsGibbsCausalKernelSeq ρ s ν (bellmanCausalKernelSeq μ ρ s ν) ∧
    ∀ (q : CausalKernelSeq 𝒳 𝒴 0), (∀ i, IsMarkovKernel (q i)) →
      s * D + bellmanExpectation μ ρ s ν / (0 + 1 : ℝ) =
        gibbsRateDistortionRHS μ ρ D s ν q := by
  have hres := bellmanCausalKernelSeq_isGibbs_of_futureConst
    μ ρ hρ_meas hM hρ_nonneg hρ_le D hs ν ?_
  · simpa using hres
  · intro i
    refine ⟨0, fun p => ?_⟩
    rcases i with ⟨k, hk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact bellmanFutureValue_self μ ρ s ν p

/-- Regular conditional transition kernel of a countable-alphabet product measure
$\mu = \bigotimes_{k=0}^n \mu_k$ with strictly positive coordinate probabilities equals the
marginal $\mu_{m+1}$. -/
theorem prefixStepKernel_pi_eq_of_singleton_pos
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    [∀ t, Countable (𝒳 t)] [∀ t, MeasurableSingletonClass (𝒳 t)]
    (μ₀ : ∀ t : ℕ, Measure (𝒳 t)) [∀ t, IsProbabilityMeasure (μ₀ t)]
    (hpos : ∀ (t : ℕ) (x : 𝒳 t), 0 < μ₀ t {x})
    {n m : ℕ} (hm : m + 1 ≤ n) (x₀ : PrefixSpace 𝒳 m) :
    prefixStepKernel (Measure.pi fun i : Fin (n + 1) => μ₀ i.val) m hm x₀ = μ₀ (m + 1) := by
  let μ : Measure (PrefixSpace 𝒳 n) := Measure.pi fun i : Fin (n + 1) => μ₀ i.val
  have hm' : m ≤ n := Nat.le_of_succ_le hm
  let kStar : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
  have hpi_trunc : ∀ (u : PrefixSpace 𝒳 m),
      (μ.map (prefixTrunc hm')) {u} =
        ∏ k : Fin (n + 1), if hk : k.val ≤ m then
          μ₀ k.val {u ⟨k.val, Nat.lt_succ_of_le hk⟩} else 1 := by
    intro u
    rw [Measure.map_apply (measurable_prefixTrunc hm') (measurableSet_singleton u)]
    let S : ∀ k : Fin (n + 1), Set (𝒳 k.val) := fun k =>
      if hk : k.val ≤ m then {u ⟨k.val, Nat.lt_succ_of_le hk⟩} else Set.univ
    have hpre : prefixTrunc hm' ⁻¹' {u} = Set.univ.pi S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · intro h k
        dsimp only [S]
        split_ifs with hk
        · have hx := congrFun h ⟨k.val, Nat.lt_succ_of_le hk⟩
          rwa [prefixTrunc_apply] at hx
        · trivial
      · intro h
        ext j
        have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
        have h' := h ⟨j.val, Nat.lt_succ_of_le (le_trans hj hm')⟩
        dsimp only [S] at h'
        rw [dite_eq_left hj] at h'
        rw [prefixTrunc_apply]
        exact h'
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [S]
    split_ifs
    · rfl
    · exact measure_univ
  have hx₀_ne : (μ.map (prefixTrunc hm')) {x₀} ≠ 0 := by
    rw [hpi_trunc x₀, Finset.prod_ne_zero_iff]
    intro k _
    split_ifs
    · exact (hpos k.val _).ne'
    · exact one_ne_zero
  have hprod : μ.map (fun x : PrefixSpace 𝒳 n =>
      (prefixTrunc hm' x, x ⟨m + 1, Nat.lt_succ_of_le hm⟩)) =
      (μ.map (prefixTrunc hm')).prod (μ₀ (m + 1)) := by
    rw [Measure.ext_iff_singleton]
    rintro ⟨u, a⟩
    have hm_pair : Measurable (fun x : PrefixSpace 𝒳 n =>
        (prefixTrunc hm' x, x ⟨m + 1, Nat.lt_succ_of_le hm⟩)) :=
      (measurable_prefixTrunc hm').prodMk (measurable_pi_apply _)
    rw [Measure.map_apply hm_pair (measurableSet_singleton (u, a)),
      show ({(u, a)} : Set (PrefixSpace 𝒳 m × 𝒳 (m + 1))) = {u} ×ˢ {a} from by ext ⟨p, q⟩; simp,
      Measure.prod_prod, hpi_trunc u]
    let T : ∀ k : Fin (n + 1), Set (𝒳 k.val) := fun k =>
      if hk : k.val ≤ m then {u ⟨k.val, Nat.lt_succ_of_le hk⟩}
      else if h1 : k.val = m + 1 then {h1.symm ▸ a} else Set.univ
    have hpre : (fun x : PrefixSpace 𝒳 n => (prefixTrunc hm' x, x kStar)) ⁻¹' ({u} ×ˢ {a}) =
        Set.univ.pi T := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · rintro ⟨hu, ha⟩ k
        dsimp only [T]
        split_ifs with hk h1
        · have hx := congrFun hu ⟨k.val, Nat.lt_succ_of_le hk⟩
          rwa [prefixTrunc_apply] at hx
        · have hk_eq : k = kStar := Fin.ext h1
          subst hk_eq
          exact ha
        · trivial
      · intro h
        refine ⟨funext fun j => ?_, ?_⟩
        · have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
          have h' := h ⟨j.val, Nat.lt_succ_of_le (le_trans hj hm')⟩
          dsimp only [T] at h'
          rw [dite_eq_left hj] at h'
          rw [prefixTrunc_apply]
          exact h'
        · have h' := h kStar
          dsimp only [T] at h'
          rw [dite_eq_right (by dsimp [kStar]; omega), dite_eq_left (rfl : kStar.val = m + 1)] at h'
          exact h'
    rw [hpre, Measure.pi_pi]
    have hkStar_T : μ₀ kStar.val (T kStar) = μ₀ (m + 1) {a} := by
      dsimp only [T, kStar]
      rw [dite_eq_right (by omega), dite_eq_left (rfl : m + 1 = m + 1)]
    have hrest : ∀ k ∈ Finset.univ.erase kStar,
        μ₀ k.val (T k) = if hk : k.val ≤ m then
          μ₀ k.val {u ⟨k.val, Nat.lt_succ_of_le hk⟩} else 1 := fun k hk_er => by
      have hne : k ≠ kStar := (Finset.mem_erase.mp hk_er).1
      have hne_val : k.val ≠ m + 1 := fun h => hne (Fin.ext h)
      dsimp only [T]
      by_cases hk : k.val ≤ m
      · rw [dite_eq_left hk, dite_eq_left hk]
      · rw [dite_eq_right hk, dite_eq_right hne_val, dite_eq_right hk]
        exact measure_univ
    rw [← Finset.mul_prod_erase Finset.univ (fun k => μ₀ k.val (T k)) (Finset.mem_univ kStar),
      hkStar_T, Finset.prod_congr rfl hrest]
    have hkStar_S : (if hk : kStar.val ≤ m then
        μ₀ kStar.val {u ⟨kStar.val, Nat.lt_succ_of_le hk⟩} else 1) = 1 :=
      dite_eq_right (by dsimp [kStar]; omega)
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : Fin (n + 1) =>
          if hk : k.val ≤ m then μ₀ k.val {u ⟨k.val, Nat.lt_succ_of_le hk⟩} else 1)
        (Finset.mem_univ kStar), hkStar_S, one_mul]
    exact mul_comm _ _
  exact prefixStepKernel_eq_of_map_prod μ m hm (μ₀ (m + 1)) hprod x₀ hx₀_ne

/-- Whenever the source conditional step kernel `prefixStepKernel μ m hm` is independent of the
past, the reference kernel family is memoryless (`ν i yPrev = ν₀ i`), and the distortion sequence
is coordinatewise (`ρ i x y = ρ₀ i (x_i) (y_i)`), every Bellman continuation value $W_i$ is
constant and $V_i(y^{i-1}, x^i)$ depends solely on $x_i$. -/
theorem bellmanFutureValue_const_of_indep_stepKernel
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (μ_step : ∀ m : ℕ, m + 1 ≤ n → Measure (𝒳 (m + 1)))
    (hμ_step : ∀ m (hm : m + 1 ≤ n) (x : PrefixSpace 𝒳 m), prefixStepKernel μ m hm x = μ_step m hm)
    (ρ₀ : ∀ i : Fin (n + 1), 𝒳 i.val → 𝒴 i.val → ℝ)
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_sl : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      ρ i x y = ρ₀ i (x (Fin.last i.val)) (y (Fin.last i.val)))
    (ν₀ : ∀ i : Fin (n + 1), Measure (𝒴 i.val))
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (hν : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val), ν i yPrev = ν₀ i)
    (s : ℝ) :
    ∀ (d i : ℕ) (hi : i ≤ n), n - i = d →
      (∃ c : ℝ, ∀ p, bellmanFutureValue μ ρ s ν i p = c) ∧
      ∃ v : 𝒳 i → ℝ, ∀ p, bellmanValue μ ρ s ν i hi p = v (p.2 (Fin.last i)) := by
  intro d
  induction d with
  | zero =>
      intro i hi hni
      have h_in : i = n := by omega
      subst i
      refine ⟨⟨0, fun p => bellmanFutureValue_self μ ρ s ν p⟩, ?_⟩
      let iFin : Fin (n + 1) := ⟨n, Nat.lt_succ_of_le hi⟩
      refine ⟨fun xₙ => -Real.log (∫ yₙ : 𝒴 n, Real.exp (s * ρ₀ iFin xₙ yₙ) ∂(ν₀ iFin)),
        fun p => ?_⟩
      rw [bellmanValue_def, bellmanPartitionFn_def]
      congr 2
      dsimp only [iFin]
      rw [hν ⟨n, Nat.lt_succ_of_le hi⟩ p.1]
      refine integral_congr_ae (ae_of_all _ fun yₙ => ?_)
      dsimp only
      rw [bellmanFutureValue_self, sub_zero, hρ_sl ⟨n, Nat.lt_succ_of_le hi⟩ p.2 (snocPast p.1 yₙ),
        snocPast_apply_last]
  | succ d ih =>
      intro i hi hni
      have h_lt : i + 1 ≤ n := by omega
      rcases ih (i + 1) h_lt (by omega) with ⟨_, v, hv⟩
      let c : ℝ := ∫ xNext : 𝒳 (i + 1), v xNext ∂(μ_step i h_lt)
      have hW : ∀ p, bellmanFutureValue μ ρ s ν i p = c := fun p => by
        rw [bellmanFutureValue_of_lt μ ρ s ν h_lt p, hμ_step i h_lt p.2]
        refine integral_congr_ae (ae_of_all _ fun xNext => ?_)
        dsimp only
        rw [hv (p.1, snocPrefix (𝒴 := 𝒳) (p.2, xNext))]
        dsimp only
        rw [snocPrefix_apply_last]
      refine ⟨⟨c, hW⟩, ?_⟩
      let iFin : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨fun xᵢ => -Real.log (∫ yᵢ : 𝒴 i, Real.exp (s * ρ₀ iFin xᵢ yᵢ - c) ∂(ν₀ iFin)),
        fun p => ?_⟩
      rw [bellmanValue_def, bellmanPartitionFn_def]
      congr 2
      dsimp only [iFin]
      rw [hν ⟨i, Nat.lt_succ_of_le hi⟩ p.1]
      refine integral_congr_ae (ae_of_all _ fun yᵢ => ?_)
      dsimp only
      rw [hρ_sl ⟨i, Nat.lt_succ_of_le hi⟩ p.2 (snocPast p.1 yᵢ), snocPast_apply_last, hW _]

/-- **Recovery of Eqs. (14)–(15) for product sources and memoryless reference / distortion**:
On countable positive-mass product sources $\mu = \bigotimes_{i=0}^n \mu_i$ with memoryless
reference kernels $\nu_i(\cdot \mid y^{i-1}) = \nu_{0,i}$ and single-coordinate distortions
$\rho_i(x^i, y^i) = \rho_{0,i}(x_i, y_i)$, the Bellman solution reduces unconditionally to the
Gibbs kernel sequence Eq. (14) and matches Eq. (15). -/
theorem bellmanCausalKernelSeq_isGibbs_of_product
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    [∀ t, Countable (𝒳 t)] [∀ t, MeasurableSingletonClass (𝒳 t)]
    {n : ℕ} (μ₀ : ∀ t : ℕ, Measure (𝒳 t)) [∀ t, IsProbabilityMeasure (μ₀ t)]
    (hpos : ∀ (t : ℕ) (x : 𝒳 t), 0 < μ₀ t {x})
    (ρ₀ : ∀ i : Fin (n + 1), 𝒳 i.val → 𝒴 i.val → ℝ)
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M)
    (hρ_sl : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      ρ i x y = ρ₀ i (x (Fin.last i.val)) (y (Fin.last i.val)))
    (ν₀ : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν₀ i)]
    (D : ℝ) {s : ℝ} (hs : s ≤ 0) :
    let μ : Measure (PrefixSpace 𝒳 n) := Measure.pi fun i : Fin (n + 1) => μ₀ i.val
    let ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val) :=
      fun i => Kernel.const (PastSpace 𝒴 i.val) (ν₀ i)
    IsGibbsCausalKernelSeq ρ s ν (bellmanCausalKernelSeq μ ρ s ν) ∧
    ∀ (q : CausalKernelSeq 𝒳 𝒴 n), (∀ i, IsMarkovKernel (q i)) →
      s * D + bellmanExpectation μ ρ s ν / (n + 1 : ℝ) =
        gibbsRateDistortionRHS μ ρ D s ν q := by
  intro μ ν
  have hstep : ∀ m (hm : m + 1 ≤ n) (x : PrefixSpace 𝒳 m), prefixStepKernel μ m hm x = μ₀ (m + 1) :=
    fun m hm x => prefixStepKernel_pi_eq_of_singleton_pos μ₀ hpos hm x
  have hν : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val), ν i yPrev = ν₀ i := fun _ _ => rfl
  refine bellmanCausalKernelSeq_isGibbs_of_futureConst μ ρ hρ_meas hM hρ_nonneg hρ_le D hs ν ?_
  intro i
  exact (bellmanFutureValue_const_of_indep_stepKernel μ (fun m _ => μ₀ (m + 1)) hstep ρ₀ ρ hρ_sl
    ν₀ ν hν s (n - i.val) i.val (Nat.le_of_lt_succ i.isLt) rfl).1

end GibbsSpecialCases

section NonVacuityWitness

private noncomputable def bellmanWitnessSource : Measure (PrefixSpace (fun _ => Bool) 1) :=
  Measure.pi (fun _ : Fin 2 => InformationTheory.uniformBoolMeasure)

private instance instIsProbabilityMeasure_bellmanWitnessSource :
    IsProbabilityMeasure bellmanWitnessSource := by
  dsimp only [bellmanWitnessSource]; infer_instance

private def bellmanWitnessDist : DistortionSeq (fun _ => Bool) (fun _ => Bool) 1 :=
  fun i x y => if x (Fin.last i.val) = y (Fin.last i.val) then 0 else 1

private noncomputable def bellmanWitnessRef :
    ∀ i : Fin 2, Kernel (PastSpace (fun _ => Bool) i.val) Bool :=
  fun _ => Kernel.const _ InformationTheory.uniformBoolMeasure

private instance instIsMarkovKernel_bellmanWitnessRef (i : Fin 2) :
    IsMarkovKernel (bellmanWitnessRef i) := by
  dsimp only [bellmanWitnessRef]; infer_instance

private lemma bellmanWitness_causalPastMeasure :
    causalPastMeasure bellmanWitnessRef =
      Measure.pi (fun _ : Fin 2 => InformationTheory.uniformBoolMeasure) := by
  have heq : pastCausalKernelSeq (𝒳 := fun _ => Bool) (𝒴 := fun _ => Bool) bellmanWitnessRef =
      constCausalKernelSeq (𝒳 := fun _ => Bool) (𝒴 := fun _ => Bool)
        (fun _ : Fin 2 => InformationTheory.uniformBoolMeasure) := by
    funext i
    ext p s
    rw [pastCausalKernelSeq_apply, constCausalKernelSeq_apply]
    rfl
  have hconst_m : ∀ i, IsMarkovKernel (constCausalKernelSeq (𝒳 := fun _ => Bool)
      (𝒴 := fun _ => Bool) (fun _ : Fin 2 => InformationTheory.uniformBoolMeasure) i) :=
    fun i => instIsMarkovKernel_constCausalKernelSeq _ i
  have h1 : (bellmanWitnessSource.prod (causalPastMeasure bellmanWitnessRef)).snd =
      causalPastMeasure bellmanWitnessRef := by
    simp [Measure.snd_prod]
  rw [← h1, ← jointMeasure_pastCausalKernelSeq bellmanWitnessSource bellmanWitnessRef, heq,
    jointMeasure_snd, marginalMeasure_causalConvolve_constCausalKernelSeq]

private lemma bellmanWitness_singleton_source (x : PrefixSpace (fun _ => Bool) 1) :
    bellmanWitnessSource {x} = (4 : ℝ≥0∞)⁻¹ := by
  dsimp only [bellmanWitnessSource]
  rw [Measure.pi_singleton, Fin.prod_univ_two, InformationTheory.uniformBoolMeasure_singleton,
    InformationTheory.uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma bellmanWitness_dist_meas (i : Fin 2) :
    Measurable (Function.uncurry (bellmanWitnessDist i)) :=
  Measurable.of_discrete

private lemma bellmanWitness_dist_nonneg (i : Fin 2)
    (x y : PrefixSpace (fun _ => Bool) i.val) : 0 ≤ bellmanWitnessDist i x y := by
  dsimp only [bellmanWitnessDist]; split_ifs <;> norm_num

private lemma bellmanWitness_dist_le (i : Fin 2)
    (x y : PrefixSpace (fun _ => Bool) i.val) : bellmanWitnessDist i x y ≤ 1 := by
  dsimp only [bellmanWitnessDist]; split_ifs <;> norm_num

private lemma bellmanWitness_step1_values
    (p : PastSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1) :
    bellmanPartitionFn bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        1 (le_refl 1) p = 3 / 4 ∧
    bellmanValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        1 (le_refl 1) p = -Real.log (3 / 4) := by
  have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have huT : InformationTheory.uniformBoolMeasure.real {true} = 1 / 2 := by
    rw [measureReal_def, InformationTheory.uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have huF : InformationTheory.uniformBoolMeasure.real {false} = 1 / 2 := by
    rw [measureReal_def, InformationTheory.uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hprob : IsProbabilityMeasure (bellmanWitnessRef ⟨1, by omega⟩ p.1) :=
    (instIsMarkovKernel_bellmanWitnessRef _).isProbabilityMeasure _
  have hZ : bellmanPartitionFn bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
      bellmanWitnessRef 1 (le_refl 1) p = 3 / 4 := by
    rw [bellmanPartitionFn_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    dsimp only [bellmanWitnessRef, Kernel.const_apply]
    simp only [smul_eq_mul, huT, huF, bellmanFutureValue_self, sub_zero,
      bellmanWitnessDist, snocPast_apply_last]
    cases p.2 (Fin.last 1) <;> simp [hexp2] <;> norm_num
  refine ⟨hZ, ?_⟩
  rw [bellmanValue_def, hZ]

private lemma bellmanWitness_step0_values
    (p : PastSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0) :
    bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        0 (snocPast p.1 true, p.2) = -Real.log (3 / 4) ∧
    bellmanPartitionFn bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        0 (Nat.zero_le 1) p = 9 / 16 ∧
    bellmanValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        0 (Nat.zero_le 1) p = -Real.log (9 / 16) := by
  have hW : ∀ (q : PrefixSpace (fun _ => Bool) 0 × PrefixSpace (fun _ => Bool) 0),
      bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef
        0 q = -Real.log (3 / 4) := fun q => by
    rw [bellmanFutureValue_of_lt _ _ _ _ (Nat.le_refl 1) q]
    have hv : ∀ xNext : Bool, bellmanValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
        bellmanWitnessRef 1 (le_refl 1) (q.1, snocPrefix (𝒴 := fun _ => Bool) (q.2, xNext)) =
        -Real.log (3 / 4) := fun xNext => (bellmanWitness_step1_values _).2
    simp_rw [hv]
    have hprob := (instIsMarkovKernel_prefixStepKernel bellmanWitnessSource 0
      (Nat.le_refl 1)).isProbabilityMeasure q.2
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]; norm_num
  have hW_true := hW (snocPast p.1 true, p.2)
  have hexp_a : Real.exp (Real.log (3 / 4)) = 3 / 4 := Real.exp_log (by norm_num)
  have hexp_b : Real.exp (-Real.log 2 + Real.log (3 / 4)) = 3 / 8 := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have huT : InformationTheory.uniformBoolMeasure.real {true} = 1 / 2 := by
    rw [measureReal_def, InformationTheory.uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have huF : InformationTheory.uniformBoolMeasure.real {false} = 1 / 2 := by
    rw [measureReal_def, InformationTheory.uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hprob : IsProbabilityMeasure (bellmanWitnessRef ⟨0, by omega⟩ p.1) :=
    (instIsMarkovKernel_bellmanWitnessRef _).isProbabilityMeasure _
  have hZ : bellmanPartitionFn bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
      bellmanWitnessRef 0 (Nat.zero_le 1) p = 9 / 16 := by
    rw [bellmanPartitionFn_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    dsimp only [bellmanWitnessRef, Kernel.const_apply]
    simp_rw [hW]
    simp only [smul_eq_mul, huT, huF, bellmanWitnessDist, snocPast_apply_last]
    cases p.2 (Fin.last 0) <;> simp [hexp_a, hexp_b] <;> norm_num
  refine ⟨hW_true, hZ, ?_⟩
  rw [bellmanValue_def, hZ]

private lemma bellmanWitness_stepKernel_singleton (i : Fin 2)
    (p : PastSpace (fun _ => Bool) i.val × PrefixSpace (fun _ => Bool) i.val) (b : Bool) :
    bellmanStepKernel bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
        bellmanWitnessRef i p {b} =
      if b = p.2 (Fin.last i.val) then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3) := by
  have hs : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_pos (by norm_num)).le
  have hexp2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hexp34 : Real.exp (Real.log (3 / 4)) = 3 / 4 := Real.exp_log (by norm_num)
  rw [bellmanStepKernel_apply_eq_tilted bellmanWitnessSource bellmanWitnessDist
      bellmanWitness_dist_meas zero_le_one bellmanWitness_dist_nonneg bellmanWitness_dist_le hs
      bellmanWitnessRef i p,
    tilted_apply' _ _ (measurableSet_singleton b), lintegral_singleton]
  dsimp only [bellmanWitnessRef, Kernel.const_apply]
  rw [InformationTheory.uniformBoolMeasure_singleton,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) from by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  fin_cases i
  · dsimp only
    have hW : ∀ y₀ : Bool,
        bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
          bellmanWitnessRef 0 (snocPast p.1 y₀, p.2) = -Real.log (3 / 4) := fun y₀ => by
      rw [bellmanFutureValue_of_lt _ _ _ _ (Nat.le_refl 1)]
      have hv : ∀ xNext : Bool,
          bellmanValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2) bellmanWitnessRef 1
            (le_refl 1) (snocPast p.1 y₀, snocPrefix (𝒴 := fun _ => Bool) (p.2, xNext)) =
            -Real.log (3 / 4) := fun xNext => (bellmanWitness_step1_values _).2
      simp_rw [hv]
      have hprob := (instIsMarkovKernel_prefixStepKernel bellmanWitnessSource 0
        (Nat.le_refl 1)).isProbabilityMeasure p.2
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]; norm_num
    have hden : (∫ y₀ : Bool, Real.exp (-Real.log 2 *
        bellmanWitnessDist ⟨0, by omega⟩ p.2 (snocPast p.1 y₀) -
        bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
          bellmanWitnessRef 0 (snocPast p.1 y₀, p.2))
        ∂InformationTheory.uniformBoolMeasure) = 9 / 16 := by
      have := (bellmanWitness_step0_values p).2.1
      rw [bellmanPartitionFn_def] at this
      exact this
    rw [show (∫ x : Bool, Real.exp (-Real.log 2 *
        bellmanWitnessDist ⟨0, by omega⟩ p.2 (snocPast p.1 x) -
        bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
          bellmanWitnessRef 0 (snocPast p.1 x, p.2))
        ∂InformationTheory.uniformBoolMeasure) = 9 / 16 from hden, hW b]
    dsimp only [bellmanWitnessDist]
    rw [snocPast_apply_last]
    by_cases hb : b = p.2 (Fin.last 0)
    · rw [ite_eq_left hb.symm, ite_eq_left hb, mul_zero, zero_sub, neg_neg, hexp34,
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb, mul_one, sub_neg_eq_add, Real.exp_add,
        hexp2, hexp34, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
  · dsimp only
    have hden : (∫ y₁ : Bool, Real.exp (-Real.log 2 *
        bellmanWitnessDist ⟨1, by omega⟩ p.2 (snocPast p.1 y₁) -
        bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
          bellmanWitnessRef 1 (snocPast p.1 y₁, p.2))
        ∂InformationTheory.uniformBoolMeasure) = 3 / 4 := by
      have := (bellmanWitness_step1_values p).1
      rw [bellmanPartitionFn_def] at this
      exact this
    rw [show (∫ x : Bool, Real.exp (-Real.log 2 *
        bellmanWitnessDist ⟨1, by omega⟩ p.2 (snocPast p.1 x) -
        bellmanFutureValue bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
          bellmanWitnessRef 1 (snocPast p.1 x, p.2))
        ∂InformationTheory.uniformBoolMeasure) = 3 / 4 from hden,
      bellmanFutureValue_self, sub_zero]
    dsimp only [bellmanWitnessDist]
    rw [snocPast_apply_last]
    by_cases hb : b = p.2 (Fin.last 1)
    · rw [ite_eq_left hb.symm, ite_eq_left hb, mul_zero, Real.exp_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb, mul_one, hexp2,
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num

private lemma bellmanWitness_convolve_singleton (x y : PrefixSpace (fun _ => Bool) 1) :
    causalConvolve (bellmanCausalKernelSeq bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
        bellmanWitnessRef) x {y} =
      (if x 0 = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
        (if x 1 = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) := by
  let qStar := bellmanCausalKernelSeq bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
    bellmanWitnessRef
  have hs : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_pos (by norm_num)).le
  have : ∀ i, IsMarkovKernel (qStar i) := fun i => by
    have heq : qStar i = bellmanStepKernel bellmanWitnessSource bellmanWitnessDist (-Real.log 2)
        bellmanWitnessRef i := bellmanCausalKernelSeq_apply _ _ _ _ i
    rw [heq]
    exact isMarkovKernel_bellmanStepKernel bellmanWitnessSource bellmanWitnessDist
      bellmanWitness_dist_meas zero_le_one bellmanWitness_dist_nonneg bellmanWitness_dist_le hs
      bellmanWitnessRef i
  change causalConvolve qStar x {y} = _
  rw [causalConvolve_def, causalConvolveAux_succ,
    Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete,
    Kernel.compProd_apply MeasurableSet.of_discrete, lintegral_fintype]
  let y_match : PrefixSpace (fun _ => Bool) 0 := fun _ => y 0
  have hterm : ∀ y₀ : PrefixSpace (fun _ => Bool) 0,
      ((qStar ⟨0 + 1, by omega⟩).comap
          (fun p : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 => (p.2, p.1))
          measurable_swap) (x, y₀)
          (Prod.mk y₀ ⁻¹' (snocPrefix (𝒴 := fun _ => Bool) ⁻¹' {y})) *
        ((causalConvolveAux qStar 0 (Nat.zero_le 1)).comap
          (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x {y₀} =
        if y₀ = y_match then
          (if x 1 = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (if x 0 = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3))
        else 0 := fun y₀ => by
    by_cases hy : y₀ = y_match
    · subst hy
      rw [ite_eq_left rfl, Kernel.comap_apply, Kernel.comap_apply]
      have hpre1 : Prod.mk y_match ⁻¹' (snocPrefix (𝒴 := fun _ => Bool) ⁻¹' {y}) =
          ({y 1} : Set Bool) := by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h => ?_, fun hb => funext fun k => ?_⟩
        · have h1 := congrFun h (Fin.last 1)
          rwa [snocPrefix_apply_last] at h1
        · fin_cases k
          · exact snocPrefix_apply_castSucc (𝒴 := fun _ => Bool) (y_match, b) 0
          · exact (snocPrefix_apply_last (𝒴 := fun _ => Bool) (y_match, b)).trans hb
      rw [hpre1]
      have hq1 : qStar ⟨0 + 1, by omega⟩ (y_match, x) {y 1} =
          if x 1 = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3) := by
        dsimp only [qStar]
        rw [bellmanCausalKernelSeq_apply, bellmanWitness_stepKernel_singleton]
        dsimp only
        change (if y 1 = x 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) = _
        by_cases h1 : x 1 = y 1
        · rw [ite_eq_left h1.symm, ite_eq_left h1]
        · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1]
      have hq0 : causalConvolveAux qStar 0 (Nat.zero_le 1) (prefixPrev x) {y_match} =
          if x 0 = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3) := by
        rw [causalConvolveAux_zero,
          Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete,
          Kernel.comap_apply]
        have hpre0 :
            ((fun y₀ : Bool => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀) ⁻¹' {y_match}) = {y 0} := by
          ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨fun h => ?_, fun hb => funext fun k => ?_⟩
          · have h0 := congrFun h 0; simpa [y_match] using h0
          · rcases Fin.eq_zero k with rfl; exact hb
        rw [hpre0]
        dsimp only [qStar]
        rw [bellmanCausalKernelSeq_apply, bellmanWitness_stepKernel_singleton]
        dsimp only
        have hx0 : (prefixPrev x) (Fin.last 0) = x 0 := by
          rw [prefixPrev_apply]; rfl
        change (if y 0 = (prefixPrev x) (Fin.last 0) then
            ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) = _
        rw [hx0]
        by_cases h0 : x 0 = y 0
        · rw [ite_eq_left h0.symm, ite_eq_left h0]
        · rw [ite_eq_right (Ne.symm h0), ite_eq_right h0]
      rw [hq1, hq0]
    · have hpre1 : Prod.mk y₀ ⁻¹' (snocPrefix (𝒴 := fun _ => Bool) ⁻¹' {y}) = ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h
        apply hy
        ext k
        rcases Fin.eq_zero k with rfl
        have h0 := congrFun h (Fin.castSucc (0 : Fin 1))
        rw [snocPrefix_apply_castSucc] at h0
        exact h0
      rw [Kernel.comap_apply, hpre1, measure_empty, zero_mul, ite_eq_right hy]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]

private def boolPairEquivPrefixOne : Bool × Bool ≃ PrefixSpace (fun _ => Bool) 1 where
  toFun p k := if k = 0 then p.1 else p.2
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> rfl
  right_inv x := funext fun k => by fin_cases k <;> rfl

/-- **Non-vacuity fixed-point witness**: For horizon $n = 1$, i.i.d. uniform binary source
$X_0, X_1 \sim \mathrm{Bern}(1/2)$, Hamming distortion, $D = 1/3$, $s = -\log 2$, and uniform
reference kernels $\nu_i \equiv \mathrm{Bern}(1/2)$, the Bellman causal kernel sequence `q*`
satisfies the marginal fixed-point equation $P_{\mu, q^*}^{Y} = P_\nu$, achieves expected distortion
$1/3$, satisfies $0 < R_{0,1}^c(1/3) = \frac{5}{3}\log 2 - \log 3 < \infty$, and attains both
the Bellman optimum and the Eq. (14)–(15) Gibbs characterization. -/
theorem exists_bellman_fixedPoint_witness :
    ∃ (μ : Measure (PrefixSpace (fun _ => Bool) 1)) (_ : IsProbabilityMeasure μ)
      (ρ : DistortionSeq (fun _ => Bool) (fun _ => Bool) 1)
      (ν : ∀ i : Fin 2, Kernel (PastSpace (fun _ => Bool) i.val) Bool)
      (_ : ∀ i, IsMarkovKernel (ν i)) (s : ℝ),
      s < 0 ∧
      marginalMeasure μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) = causalPastMeasure ν ∧
      expectedDistortion μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) ρ = 1 / 3 ∧
      0 < causalInfoRateDistortion μ ρ (1 / 3) ∧
      causalInfoRateDistortion μ ρ (1 / 3) ≠ ∞ ∧
      (causalInfoRateDistortion μ ρ (1 / 3)).toReal = (5 / 3 : ℝ) * Real.log 2 - Real.log 3 ∧
      causalMutualInfo μ (causalConvolve (bellmanCausalKernelSeq μ ρ s ν)) / ((1 : ℕ) + 1 : ℝ≥0∞) =
        causalInfoRateDistortion μ ρ (1 / 3) ∧
      IsGibbsCausalKernelSeq ρ s ν (bellmanCausalKernelSeq μ ρ s ν) ∧
      (causalInfoRateDistortion μ ρ (1 / 3)).toReal =
        gibbsRateDistortionRHS μ ρ (1 / 3) s ν (bellmanCausalKernelSeq μ ρ s ν) := by
  let μ := bellmanWitnessSource
  let ρ := bellmanWitnessDist
  let ν := bellmanWitnessRef
  let s : ℝ := -Real.log 2
  have hs_neg : s < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  let qStar := bellmanCausalKernelSeq μ ρ s ν
  have hqStar : ∀ i, IsMarkovKernel (qStar i) := fun i => by
    have heq : qStar i = bellmanStepKernel μ ρ s ν i := bellmanCausalKernelSeq_apply μ ρ s ν i
    rw [heq]
    exact isMarkovKernel_bellmanStepKernel μ ρ bellmanWitness_dist_meas zero_le_one
      bellmanWitness_dist_nonneg bellmanWitness_dist_le hs_neg.le ν i
  have hprob_j : IsProbabilityMeasure (jointMeasure μ (causalConvolve qStar)) := by
    rw [jointMeasure_def]; infer_instance
  have hfix : marginalMeasure μ (causalConvolve qStar) = causalPastMeasure ν := by
    rw [bellmanWitness_causalPastMeasure, Measure.ext_iff_singleton]
    intro y
    rw [marginalMeasure_def, Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _),
      lintegral_fintype]
    dsimp only [μ, qStar, ρ, ν, s]
    simp_rw [bellmanWitness_singleton_source, bellmanWitness_convolve_singleton]
    rw [← Equiv.sum_comp boolPairEquivPrefixOne, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have h0 : ∀ a b : Bool, boolPairEquivPrefixOne (a, b) 0 = a ∧
        boolPairEquivPrefixOne (a, b) 1 = b := fun _ _ => ⟨rfl, rfl⟩
    simp only [h0]
    have hpair_sum : ∀ b₀ : Bool,
        (if b₀ = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
          ((if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) +
            (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3))) =
          if b₀ = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3) := fun b₀ => by
      have h1 : (if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) +
          (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) = 1 := by
        cases hy1 : y 1
        · rw [ite_eq_right (by decide), ite_eq_left rfl,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        · rw [ite_eq_left rfl, ite_eq_right (by decide),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      rw [h1, mul_one]
    have hsum_y1 :
        ((if true = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            ((if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) +
              (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3))) +
          (if false = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            ((if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) +
              (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)))) =
          1 := by
      rw [hpair_sum true, hpair_sum false]
      cases hy0 : y 0
      · rw [ite_eq_right (by decide), ite_eq_left rfl,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · rw [ite_eq_left rfl, ite_eq_right (by decide),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
    have hmul_sum :
        ((if true = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (4 : ℝ≥0∞)⁻¹ +
          (if true = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (4 : ℝ≥0∞)⁻¹) +
          ((if false = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (if true = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (4 : ℝ≥0∞)⁻¹ +
          (if false = y 0 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (if false = y 1 then ENNReal.ofReal (2 / 3) else ENNReal.ofReal (1 / 3)) *
            (4 : ℝ≥0∞)⁻¹) = (4 : ℝ≥0∞)⁻¹ := by
      have hfactor : ∀ A B C D E : ℝ≥0∞,
          (A * B * E + A * C * E) + (D * B * E + D * C * E) =
            (A * (B + C) + D * (B + C)) * E := fun A B C D E => by ring
      rw [hfactor, hsum_y1, one_mul]
    have hpi_y : (Measure.pi fun _ : Fin 2 => InformationTheory.uniformBoolMeasure) {y} =
        (4 : ℝ≥0∞)⁻¹ := bellmanWitness_singleton_source y
    rw [hpi_y]
    exact hmul_sum
  have hdist : expectedDistortion μ (causalConvolve qStar) ρ = 1 / 3 := by
    rw [expectedDistortion_def, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    have hjoint : ∀ x y : PrefixSpace (fun _ => Bool) 1,
        (jointMeasure μ (causalConvolve qStar)).real {(x, y)} =
          (1 / 4 : ℝ) * (if x 0 = y 0 then 2 / 3 else 1 / 3) *
            (if x 1 = y 1 then 2 / 3 else 1 / 3) := fun x y => by
      rw [measureReal_def, jointMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete,
        lintegral_fintype]
      have hterm : ∀ x' : PrefixSpace (fun _ => Bool) 1,
          causalConvolve qStar x' (Prod.mk x' ⁻¹' {(x, y)}) * μ {x'} =
            if x' = x then causalConvolve qStar x {y} * μ {x} else 0 := fun x' => by
        by_cases hx : x' = x
        · subst hx
          have hpre : Prod.mk x' ⁻¹' {(x', y)} = ({y} : Set _) := by ext z; simp
          rw [hpre, ite_eq_left rfl]
        · have hpre : Prod.mk x' ⁻¹' {(x, y)} = ∅ := by ext z; simp [hx]
          rw [hpre, measure_empty, zero_mul, ite_eq_right hx]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp only [μ, qStar, ρ, ν, s]
      rw [bellmanWitness_convolve_singleton, bellmanWitness_singleton_source,
        ENNReal.toReal_mul, show ((4 : ℝ≥0∞)⁻¹).toReal = 1 / 4 by norm_num]
      by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1
      · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
      · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
      · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
      · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
    have havg : ∀ x y : PrefixSpace (fun _ => Bool) 1,
        avgDistortion ρ x y =
          ((if x 0 = y 0 then (0 : ℝ) else 1) + (if x 1 = y 1 then (0 : ℝ) else 1)) / 2 :=
      fun x y => by
        rw [avgDistortion_def, totalDistortion_def, Fin.sum_univ_two]
        dsimp only [ρ, bellmanWitnessDist]
        simp only [prefixTrunc_apply]
        norm_num; rfl
    simp_rw [smul_eq_mul, hjoint, havg]
    rw [← Equiv.sum_comp boolPairEquivPrefixOne]
    simp_rw [← Equiv.sum_comp boolPairEquivPrefixOne]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h0 : ∀ a b : Bool, boolPairEquivPrefixOne (a, b) 0 = a ∧
        boolPairEquivPrefixOne (a, b) 1 = b := fun _ _ => ⟨rfl, rfl⟩
    simp only [h0]
    norm_num
  have hpos_ν : ∀ (i : Fin 2) (yPrev : PastSpace (fun _ => Bool) i.val) (yᵢ : Bool),
      0 < ν i yPrev {yᵢ} := fun _ _ _ => by
    dsimp only [ν, bellmanWitnessRef, Kernel.const_apply]
    rw [InformationTheory.uniformBoolMeasure_singleton]; norm_num
  rcases bellman_attains_rateDistortion_of_fixedPoint_of_pos μ ρ bellmanWitness_dist_meas
      zero_le_one bellmanWitness_dist_nonneg bellmanWitness_dist_le (1 / 3) hs_neg.le ν
      hpos_ν hfix hdist with ⟨_, hopt, hR_real⟩
  have hE_eq : bellmanExpectation μ ρ s ν = -Real.log (9 / 16) := by
    rw [bellmanExpectation_def]
    have hconst : ∀ x₀ : PrefixSpace (fun _ => Bool) 0,
        bellmanValue μ ρ s ν 0 (Nat.zero_le 1) ((fun k : Fin 0 => Fin.elim0 k), x₀) =
          -Real.log (9 / 16) := fun x₀ => (bellmanWitness_step0_values _).2.2
    simp_rw [hconst]
    have hprob0 : IsProbabilityMeasure (μ.map (prefixTrunc (Nat.zero_le 1))) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_prefixTrunc (Nat.zero_le 1)).aemeasurable).mpr inferInstance
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]; norm_num
  have hR_val : (causalInfoRateDistortion μ ρ (1 / 3)).toReal =
      (5 / 3 : ℝ) * Real.log 2 - Real.log 3 := by
    rw [hR_real, hE_eq]
    have h916 : Real.log (9 / 16 : ℝ) = 2 * Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
        Real.log_pow, Real.log_pow]
      norm_num
    dsimp only [s]
    rw [h916]
    norm_num; ring
  have hR_pos_real : 0 < (causalInfoRateDistortion μ ρ (1 / 3)).toReal := by
    rw [hR_val]
    have hpow : (3 : ℝ) ^ 3 < (2 : ℝ) ^ 5 := by norm_num
    have hlt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt; linarith
  have hR_pos : 0 < causalInfoRateDistortion μ ρ (1 / 3) := by
    by_contra h0
    have h0' : causalInfoRateDistortion μ ρ (1 / 3) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [h0', ENNReal.toReal_zero] at hR_pos_real
    linarith
  have hR_fin : causalInfoRateDistortion μ ρ (1 / 3) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hR_pos_real
    linarith
  have hgibbs_res := bellmanCausalKernelSeq_isGibbs_of_product
    (fun _ : ℕ => InformationTheory.uniformBoolMeasure)
    (fun _ _ => by rw [InformationTheory.uniformBoolMeasure_singleton]; norm_num)
    (fun (_ : Fin 2) a b => if a = b then (0 : ℝ) else 1) ρ bellmanWitness_dist_meas
    zero_le_one bellmanWitness_dist_nonneg bellmanWitness_dist_le (fun _ _ _ => rfl)
    (fun _ : Fin 2 => InformationTheory.uniformBoolMeasure) (1 / 3) hs_neg.le
  refine ⟨μ, inferInstance, ρ, ν, inferInstance, s, hs_neg, hfix, hdist, hR_pos, hR_fin, hR_val,
    hopt, hgibbs_res.1, ?_⟩
  have hgibbs_eq : s * (1 / 3) + bellmanExpectation μ ρ s ν / ((1 : ℕ) + 1 : ℝ) =
      gibbsRateDistortionRHS μ ρ (1 / 3) s ν (bellmanCausalKernelSeq μ ρ s ν) :=
    hgibbs_res.2 qStar hqStar
  rw [hR_real, hgibbs_eq]

end NonVacuityWitness

end Papers.arxiv_1202_0895

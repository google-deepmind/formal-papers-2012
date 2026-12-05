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

public import Papers.arxiv_1202_0895.OptimalGibbsCounterexample

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Backward Bellman Recursion and Sequential Prefix KL Chain Rule

This module provides the recursive dynamic programming definitions, regularity bounds, and
sequential Kullback–Leibler chain rule underlying the repaired Theorem 4.3 (`th6`) in
`Papers.arxiv_1202_0895.BellmanOptimal`:

* **Source transition kernel and reference past-output measure**: `prefixStepKernel` (regular
  conditional distribution $X_{m+1} \mid X^m = x^m$), `causalPastMeasure` ($P_\nu$), and
  `pastCausalKernelSeq` (embedding source-independent $\nu$ into `CausalKernelSeq`).
* **Backward Bellman value-function recursion**: `bellmanFutureValue` ($W_i$),
  `bellmanPartitionFn` ($Z_i$), `bellmanValue` ($V_i = -\log Z_i$), `bellmanStepKernel`
  ($q^*_i$), and `bellmanCausalKernelSeq` ($q^*$), with measurability, uniform bounds, tilted
  representation (`bellmanStepKernel_apply_eq_tilted`), and Markov kernel property
  (`isMarkovKernel_bellmanStepKernel`).
* **Sequential causal prefix KL chain rule**: `klDiv_jointMeasure_causalConvolve` and its
  companion step-expectation bridge lemmas `integral_pastJointMeasure_zero`,
  `integral_snocPast_pastJointMeasure`, and
  `integral_bellmanFutureValue_eq_integral_bellmanValue_succ`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section SourceAndReference

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_snocPrefix' {m : ℕ} :
    (prefixPrev (𝒳 := 𝒳) (m := m)) ∘ (snocPrefix (𝒴 := 𝒳) (m := m)) = Prod.fst := by
  ext p k
  simp only [Function.comp_apply, prefixPrev_apply, snocPrefix_apply_castSucc]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_prefixTrunc' {n m : ℕ} (hm : m + 1 ≤ n) :
    (prefixPrev (𝒳 := 𝒳) (m := m)) ∘ (prefixTrunc hm) =
      prefixTrunc (Nat.le_of_succ_le hm) := by
  ext x k
  simp only [Function.comp_apply, prefixPrev_apply, prefixTrunc_apply]
  rfl

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixTrunc_le_refl_id' {n : ℕ} :
    prefixTrunc (𝒳 := 𝒳) (le_refl n) = id := by
  ext x k
  simp only [prefixTrunc_apply, id_eq]

omit [∀ t, MeasurableSpace (𝒴 t)] in
private lemma snocPrefix_prefixPrev_last' {m : ℕ} (y : PrefixSpace 𝒴 (m + 1)) :
    snocPrefix (prefixPrev y, y (Fin.last (m + 1))) = y := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · exact snocPrefix_apply_last _
  · intro j
    rw [snocPrefix_apply_castSucc]
    exact prefixPrev_apply y j

private def zeroPrefixEquiv (𝒴 : ℕ → Type*) [∀ t, MeasurableSpace (𝒴 t)] :
    𝒴 0 ≃ᵐ PrefixSpace 𝒴 0 where
  toFun y₀ k := (Fin.eq_zero k) ▸ y₀
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := funext fun k => by rcases Fin.eq_zero k with rfl; rfl
  measurable_toFun := by
    refine Measurable.of_eval fun k => ?_
    rcases Fin.eq_zero k with rfl
    exact measurable_id
  measurable_invFun := measurable_pi_apply 0

private def zeroJointEquiv (𝒳 𝒴 : ℕ → Type*)
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] :
    (PastSpace 𝒴 0 × PrefixSpace 𝒳 0) × 𝒴 0 ≃ᵐ PrefixSpace 𝒳 0 × PrefixSpace 𝒴 0 where
  toFun p := (p.1.2, zeroPrefixEquiv 𝒴 p.2)
  invFun z := ((fun k : Fin 0 => Fin.elim0 k, z.1), (zeroPrefixEquiv 𝒴).symm z.2)
  left_inv p := Prod.ext (Prod.ext (funext fun k => Fin.elim0 k) rfl)
    ((zeroPrefixEquiv 𝒴).left_inv p.2)
  right_inv z := Prod.ext rfl ((zeroPrefixEquiv 𝒴).right_inv z.2)
  measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
    ((zeroPrefixEquiv 𝒴).measurable.comp measurable_snd)
  measurable_invFun := ((Measurable.of_eval fun k => Fin.elim0 k).prodMk measurable_fst).prodMk
    ((zeroPrefixEquiv 𝒴).symm.measurable.comp measurable_snd)

private def pastPrefixSwapEquiv (𝒳 𝒴 : ℕ → Type*)
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] (m : ℕ) :
    (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) × 𝒳 (m + 1) ≃ᵐ
      PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m where
  toFun p := (snocPrefix (p.1.1, p.2), p.1.2)
  invFun z := ((prefixPrev z.1, z.2), z.1 (Fin.last (m + 1)))
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext k; dsimp only; rw [prefixPrev_apply, snocPrefix_apply_castSucc]
    · exact snocPrefix_apply_last (p.1.1, p.2)
  right_inv z := Prod.ext (snocPrefix_prefixPrev_last' z.1) rfl
  measurable_toFun := (measurable_snocPrefix.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)
  measurable_invFun := ((measurable_prefixPrev.comp measurable_fst).prodMk measurable_snd).prodMk
    ((measurable_pi_apply _).comp measurable_fst)

private def succJointEquiv (𝒳 𝒴 : ℕ → Type*)
    [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)] (m : ℕ) :
    (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) ≃ᵐ
      PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 (m + 1) where
  toFun p := (p.1.2, snocPrefix (p.1.1, p.2))
  invFun z := ((prefixPrev z.2, z.1), z.2 (Fin.last (m + 1)))
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext k; dsimp only; rw [prefixPrev_apply, snocPrefix_apply_castSucc]
    · exact snocPrefix_apply_last (p.1.1, p.2)
  right_inv z := Prod.ext rfl (snocPrefix_prefixPrev_last' z.2)
  measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
    (measurable_snocPrefix.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  measurable_invFun := ((measurable_prefixPrev.comp measurable_snd).prodMk measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd)

/-- Regular conditional source transition kernel
$x^m \mapsto \mu(dx_{m+1} \mid X^m = x^m)$ for $m + 1 \le n$. -/
noncomputable def prefixStepKernel [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ] (m : ℕ) (hm : m + 1 ≤ n) :
    Kernel (PrefixSpace 𝒳 m) (𝒳 (m + 1)) :=
  condDistrib (fun x : PrefixSpace 𝒳 n => x ⟨m + 1, Nat.lt_succ_of_le hm⟩)
    (prefixTrunc (Nat.le_of_succ_le hm)) μ

instance instIsMarkovKernel_prefixStepKernel [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : m + 1 ≤ n) :
    IsMarkovKernel (prefixStepKernel μ m hm) := by
  unfold prefixStepKernel
  infer_instance

theorem prefixStepKernel_eq_of_map_prod [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] [∀ t, MeasurableSingletonClass (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : m + 1 ≤ n) (η : Measure (𝒳 (m + 1))) [IsProbabilityMeasure η]
    (hprod : μ.map (fun x : PrefixSpace 𝒳 n =>
        (prefixTrunc (Nat.le_of_succ_le hm) x, x ⟨m + 1, Nat.lt_succ_of_le hm⟩)) =
      (μ.map (prefixTrunc (Nat.le_of_succ_le hm))).prod η)
    (x₀ : PrefixSpace 𝒳 m) (hx₀ : (μ.map (prefixTrunc (Nat.le_of_succ_le hm))) {x₀} ≠ 0) :
    prefixStepKernel μ m hm x₀ = η := by
  have hm_prev : Measurable (prefixTrunc (𝒳 := 𝒳) (Nat.le_of_succ_le hm)) :=
    measurable_prefixTrunc _
  have hm_next : Measurable (fun x : PrefixSpace 𝒳 n => x ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
    measurable_pi_apply _
  have hcd := compProd_map_condDistrib (μ := μ) hm_prev.aemeasurable hm_next.aemeasurable
  rw [← show prefixStepKernel μ m hm = condDistrib
      (fun x : PrefixSpace 𝒳 n => x ⟨m + 1, Nat.lt_succ_of_le hm⟩)
      (prefixTrunc (Nat.le_of_succ_le hm)) μ from rfl, hprod] at hcd
  ext s hs
  have hmeas_prod : MeasurableSet (({x₀} : Set (PrefixSpace 𝒳 m)) ×ˢ s) :=
    (measurableSet_singleton x₀).prod hs
  have h_eval := congrArg (fun M : Measure (PrefixSpace 𝒳 m × 𝒳 (m + 1)) =>
      M (({x₀} : Set (PrefixSpace 𝒳 m)) ×ˢ s)) hcd
  have : IsMarkovKernel (prefixStepKernel μ m hm) := instIsMarkovKernel_prefixStepKernel μ m hm
  rw [Measure.compProd_apply hmeas_prod, Measure.prod_prod] at h_eval
  have hind : (fun x : PrefixSpace 𝒳 m =>
      prefixStepKernel μ m hm x (Prod.mk x ⁻¹' (({x₀} : Set (PrefixSpace 𝒳 m)) ×ˢ s))) =
      ({x₀} : Set (PrefixSpace 𝒳 m)).indicator (fun _ => prefixStepKernel μ m hm x₀ s) := by
    ext x
    by_cases hx : x = x₀
    · subst hx
      have hpre : Prod.mk x ⁻¹' (({x} : Set (PrefixSpace 𝒳 m)) ×ˢ s) = s := by ext y; simp
      simp [hpre]
    · have hpre : Prod.mk x ⁻¹' (({x₀} : Set (PrefixSpace 𝒳 m)) ×ˢ s) = ∅ := by
        ext y; simp [hx]
      simp [hpre, hx]
  rw [hind, lintegral_indicator_const (measurableSet_singleton x₀),
    mul_comm (prefixStepKernel μ m hm x₀ s)] at h_eval
  exact (ENNReal.mul_right_inj hx₀ (measure_ne_top _ _)).mp h_eval

private lemma map_prefixTrunc_succ_eq_compProd [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : m + 1 ≤ n) :
    μ.map (prefixTrunc hm) =
      ((μ.map (prefixTrunc (Nat.le_of_succ_le hm))) ⊗ₘ prefixStepKernel μ m hm).map
        (snocPrefix (𝒴 := 𝒳)) := by
  have hm_prev : Measurable (prefixTrunc (𝒳 := 𝒳) (Nat.le_of_succ_le hm)) :=
    measurable_prefixTrunc _
  have hm_next : Measurable (fun x : PrefixSpace 𝒳 n => x ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
    measurable_pi_apply _
  have hcd := compProd_map_condDistrib (μ := μ) hm_prev.aemeasurable hm_next.aemeasurable
  rw [← show prefixStepKernel μ m hm = condDistrib
      (fun x : PrefixSpace 𝒳 n => x ⟨m + 1, Nat.lt_succ_of_le hm⟩)
      (prefixTrunc (Nat.le_of_succ_le hm)) μ from rfl] at hcd
  rw [hcd, Measure.map_map measurable_snocPrefix (hm_prev.prodMk hm_next)]
  congr 1
  ext x k
  refine Fin.lastCases ?_ ?_ k
  · simp [snocPrefix_apply_last, prefixTrunc_apply]
  · intro j; simp [snocPrefix_apply_castSucc, prefixTrunc_apply]

/-- Auxiliary prefix marginals of the causal reference output measure $P_\nu$. -/
noncomputable def causalPastMeasureAux {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) :
    ∀ (m : ℕ), m ≤ n → Measure (PrefixSpace 𝒴 m)
  | 0, hm =>
      ((ν ⟨0, Nat.lt_succ_of_le hm⟩) (fun k : Fin 0 => Fin.elim0 k)).map
        (zeroPrefixEquiv 𝒴)
  | m + 1, hm =>
      (causalPastMeasureAux ν m (Nat.le_of_succ_le hm) ⊗ₘ
        ν ⟨m + 1, Nat.lt_succ_of_le hm⟩).map (snocPrefix (𝒴 := 𝒴))

instance instIsProbabilityMeasure_causalPastMeasureAux
    {n : ℕ} (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] :
    ∀ (m : ℕ) (hm : m ≤ n), IsProbabilityMeasure (causalPastMeasureAux ν m hm)
  | 0, hm => by
      dsimp only [causalPastMeasureAux]
      have : IsProbabilityMeasure
          ((ν ⟨0, Nat.lt_succ_of_le hm⟩) (fun k : Fin 0 => Fin.elim0 k)) :=
        (hν _).isProbabilityMeasure _
      exact (Measure.isProbabilityMeasure_map_iff (zeroPrefixEquiv 𝒴).measurable.aemeasurable).mpr
        inferInstance
  | m + 1, hm => by
      dsimp only [causalPastMeasureAux]
      have : IsProbabilityMeasure (causalPastMeasureAux ν m (Nat.le_of_succ_le hm)) :=
        instIsProbabilityMeasure_causalPastMeasureAux ν m (Nat.le_of_succ_le hm)
      have : IsMarkovKernel (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hν _
      exact (Measure.isProbabilityMeasure_map_iff measurable_snocPrefix.aemeasurable).mpr
        inferInstance

/-- Reference past-output probability measure $P_\nu = \otimes_{i=0}^n \nu_i(dy_i; y^{i-1})$
on $\mathcal{Y}_{0,n}$. -/
noncomputable def causalPastMeasure {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) :
    Measure (PrefixSpace 𝒴 n) :=
  causalPastMeasureAux ν n (le_refl n)

theorem causalPastMeasure_def {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) :
    causalPastMeasure ν = causalPastMeasureAux ν n (le_refl n) := by
  unfold causalPastMeasure; rfl

instance instIsProbabilityMeasure_causalPastMeasure {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    IsProbabilityMeasure (causalPastMeasure ν) := by
  rw [causalPastMeasure_def]
  exact instIsProbabilityMeasure_causalPastMeasureAux ν n (le_refl n)

private lemma causalPastMeasureAux_singleton_pos [∀ t, MeasurableSingletonClass (𝒴 t)]
    {n : ℕ} (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)]
    (hpos : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val) (yᵢ : 𝒴 i.val),
      0 < ν i yPrev {yᵢ}) :
    ∀ (m : ℕ) (hm : m ≤ n) (y : PrefixSpace 𝒴 m), 0 < causalPastMeasureAux ν m hm {y}
  | 0, hm, y => by
      dsimp only [causalPastMeasureAux]
      rw [Measure.map_apply (zeroPrefixEquiv 𝒴).measurable (measurableSet_singleton y)]
      have hpre : (zeroPrefixEquiv 𝒴) ⁻¹' {y} = {y 0} := by
        ext b
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h => ?_, fun hb => funext fun k => ?_⟩
        · have h0 := congrFun h 0; simpa [zeroPrefixEquiv] using h0
        · rcases Fin.eq_zero k with rfl; exact hb
      rw [hpre]
      exact hpos ⟨0, Nat.lt_succ_of_le hm⟩ _ _
  | m + 1, hm, y => by
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have ih := causalPastMeasureAux_singleton_pos ν hpos m hm' (prefixPrev y)
      have hprob_m : IsProbabilityMeasure (causalPastMeasureAux ν m hm') :=
        instIsProbabilityMeasure_causalPastMeasureAux ν m hm'
      have hmark_m1 : IsMarkovKernel (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hν _
      dsimp only [causalPastMeasureAux]
      rw [Measure.map_apply measurable_snocPrefix (measurableSet_singleton y)]
      have hpre : (snocPrefix (𝒴 := 𝒴)) ⁻¹' {y} =
          {(prefixPrev y, y (Fin.last (m + 1)))} := by
        ext p
        rcases p with ⟨p1, p2⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
        refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
        · ext k; rw [prefixPrev_apply, ← h, snocPrefix_apply_castSucc]
        · rw [← h, snocPrefix_apply_last]
        · rw [h.1, h.2]; exact snocPrefix_prefixPrev_last' y
      rw [hpre, Measure.compProd_apply (measurableSet_singleton _)]
      have hlt : 0 < (causalPastMeasureAux ν m hm') {prefixPrev y} *
          ν ⟨m + 1, Nat.lt_succ_of_le hm⟩ (prefixPrev y) {y (Fin.last (m + 1))} :=
        ENNReal.mul_pos ih.ne' (hpos ⟨m + 1, Nat.lt_succ_of_le hm⟩ _ _).ne'
      refine lt_of_lt_of_le hlt ?_
      have hsub :
          (∫⁻ yPrev in ({prefixPrev y} : Set (PrefixSpace 𝒴 m)),
              ν ⟨m + 1, Nat.lt_succ_of_le hm⟩ yPrev
                (Prod.mk yPrev ⁻¹' {(prefixPrev y, y (Fin.last (m + 1)))})
              ∂causalPastMeasureAux ν m hm') ≤
            ∫⁻ yPrev,
              ν ⟨m + 1, Nat.lt_succ_of_le hm⟩ yPrev
                (Prod.mk yPrev ⁻¹' {(prefixPrev y, y (Fin.last (m + 1)))})
              ∂causalPastMeasureAux ν m hm' :=
        setLIntegral_le_lintegral _ _
      refine le_trans ?_ hsub
      rw [lintegral_singleton]
      have hpre_y :
          Prod.mk (prefixPrev y) ⁻¹' {(prefixPrev y, y (Fin.last (m + 1)))} =
            {y (Fin.last (m + 1))} := by
        ext z; simp [Prod.ext_iff]
      rw [hpre_y, mul_comm]

theorem causalPastMeasure_singleton_pos [∀ t, MeasurableSingletonClass (𝒴 t)]
    {n : ℕ} (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (hpos : ∀ (i : Fin (n + 1)) (yPrev : PastSpace 𝒴 i.val) (yᵢ : 𝒴 i.val),
      0 < ν i yPrev {yᵢ})
    (y : PrefixSpace 𝒴 n) :
    0 < causalPastMeasure ν {y} := by
  rw [causalPastMeasure_def]
  exact causalPastMeasureAux_singleton_pos ν hpos n (le_refl n) y

/-- Embedding a source-independent reference kernel family $\nu$ as a causal kernel sequence
$q_i(dy_i; y^{i-1}, x^i) = \nu_i(dy_i; y^{i-1})$. -/
noncomputable def pastCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val)) :
    CausalKernelSeq 𝒳 𝒴 n :=
  fun i => (ν i).comap Prod.fst measurable_fst

instance instIsMarkovKernel_pastCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    IsMarkovKernel (pastCausalKernelSeq (𝒳 := 𝒳) ν i) := by
  unfold pastCausalKernelSeq; infer_instance

theorem pastCausalKernelSeq_apply {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : Fin (n + 1)) (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :
    pastCausalKernelSeq (𝒳 := 𝒳) ν i p = ν i p.1 := by
  unfold pastCausalKernelSeq
  rw [Kernel.comap_apply]

private lemma causalConvolveAux_pastCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (m : ℕ) (hm : m ≤ n) :
    causalConvolveAux (pastCausalKernelSeq (𝒳 := 𝒳) ν) m hm =
      Kernel.const (PrefixSpace 𝒳 m) (causalPastMeasureAux ν m hm) := by
  induction m with
  | zero =>
      ext x : 1
      rw [causalConvolveAux_zero,
        show (fun y₀ : 𝒴 0 => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀) = zeroPrefixEquiv 𝒴 from rfl,
        Kernel.map_apply _ (zeroPrefixEquiv 𝒴).measurable,
        Kernel.comap_apply, pastCausalKernelSeq, Kernel.comap_apply, Kernel.const_apply]
      rfl
  | succ m ih =>
      have : IsMarkovKernel (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hν _
      have : IsMarkovKernel (pastCausalKernelSeq (𝒳 := 𝒳) ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) :=
        instIsMarkovKernel_pastCausalKernelSeq ν _
      have : IsProbabilityMeasure (causalPastMeasureAux ν m (Nat.le_of_succ_le hm)) :=
        instIsProbabilityMeasure_causalPastMeasureAux ν m (Nat.le_of_succ_le hm)
      ext x s hs
      rw [causalConvolveAux_succ, Kernel.map_apply' _ measurable_snocPrefix _ hs,
        Kernel.const_apply, causalPastMeasureAux,
        Measure.map_apply measurable_snocPrefix hs,
        Kernel.compProd_apply (measurable_snocPrefix hs),
        Measure.compProd_apply (measurable_snocPrefix hs),
        Kernel.comap_apply, ih (Nat.le_of_succ_le hm), Kernel.const_apply]
      refine lintegral_congr fun y => ?_
      rw [Kernel.comap_apply, pastCausalKernelSeq, Kernel.comap_apply]

theorem causalConvolve_pastCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν) =
      Kernel.const (PrefixSpace 𝒳 n) (causalPastMeasure ν) := by
  rw [causalConvolve_def, causalConvolveAux_pastCausalKernelSeq, ← causalPastMeasure_def]

theorem jointMeasure_pastCausalKernelSeq {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    jointMeasure μ (causalConvolve (pastCausalKernelSeq (𝒳 := 𝒳) ν)) =
      μ.prod (causalPastMeasure ν) := by
  have : IsProbabilityMeasure (causalPastMeasure ν) :=
    instIsProbabilityMeasure_causalPastMeasure ν
  rw [jointMeasure_def, causalConvolve_pastCausalKernelSeq, Measure.compProd_const]

end SourceAndReference

section BellmanRecursion

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private noncomputable def bellmanStepPartition {i : ℕ}
    (ρi : PrefixSpace 𝒳 i → PrefixSpace 𝒴 i → ℝ) (s : ℝ)
    (νi : Kernel (PastSpace 𝒴 i) (𝒴 i))
    (Wi : PrefixSpace 𝒴 i × PrefixSpace 𝒳 i → ℝ)
    (p : PastSpace 𝒴 i × PrefixSpace 𝒳 i) : ℝ :=
  ∫ yᵢ : 𝒴 i, Real.exp (s * ρi p.2 (snocPast p.1 yᵢ) - Wi (snocPast p.1 yᵢ, p.2)) ∂(νi p.1)

/-- Backward Bellman continuation value $W_i(y^i, x^i) = \mathbb{E}[V_{i+1}(y^i, X^{i+1}) \mid
X^i = x^i]$ (vanishing at the terminal step $i = n$). -/
noncomputable def bellmanFutureValue [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : ℕ) (p : PrefixSpace 𝒴 i × PrefixSpace 𝒳 i) : ℝ :=
  if h : i + 1 ≤ n then
    ∫ xNext : 𝒳 (i + 1),
      -Real.log (bellmanStepPartition (ρ ⟨i + 1, Nat.lt_succ_of_le h⟩) s
        (ν ⟨i + 1, Nat.lt_succ_of_le h⟩) (bellmanFutureValue μ ρ s ν (i + 1))
        (p.1, snocPrefix (𝒴 := 𝒳) (p.2, xNext)))
      ∂(prefixStepKernel μ i h p.2)
  else 0
termination_by n - i
decreasing_by omega

/-- Step-$i$ Bellman-tilted partition function
$Z_i(y^{i-1}, x^i) = \int \exp(s \rho_i(x^i, y^i) - W_i(y^i, x^i)) \, \nu_i(dy_i; y^{i-1})$. -/
noncomputable def bellmanPartitionFn [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : ℕ) (hi : i ≤ n) (p : PastSpace 𝒴 i × PrefixSpace 𝒳 i) : ℝ :=
  bellmanStepPartition (ρ ⟨i, Nat.lt_succ_of_le hi⟩) s (ν ⟨i, Nat.lt_succ_of_le hi⟩)
    (bellmanFutureValue μ ρ s ν i) p

/-- Step-$i$ Bellman value function $V_i(y^{i-1}, x^i) = -\log Z_i(y^{i-1}, x^i)$. -/
noncomputable def bellmanValue [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : ℕ) (hi : i ≤ n) (p : PastSpace 𝒴 i × PrefixSpace 𝒳 i) : ℝ :=
  -Real.log (bellmanPartitionFn μ ρ s ν i hi p)

theorem bellmanFutureValue_self [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (p : PrefixSpace 𝒴 n × PrefixSpace 𝒳 n) :
    bellmanFutureValue μ ρ s ν n p = 0 := by
  rw [bellmanFutureValue]
  split_ifs with h
  · omega
  · rfl

theorem bellmanFutureValue_of_lt [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    {i : ℕ} (h : i + 1 ≤ n) (p : PrefixSpace 𝒴 i × PrefixSpace 𝒳 i) :
    bellmanFutureValue μ ρ s ν i p =
      ∫ xNext : 𝒳 (i + 1),
        bellmanValue μ ρ s ν (i + 1) h (p.1, snocPrefix (𝒴 := 𝒳) (p.2, xNext))
        ∂(prefixStepKernel μ i h p.2) := by
  conv_lhs => rw [bellmanFutureValue]
  split_ifs
  rfl

theorem bellmanPartitionFn_def [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : ℕ) (hi : i ≤ n) (p : PastSpace 𝒴 i × PrefixSpace 𝒳 i) :
    bellmanPartitionFn μ ρ s ν i hi p =
      ∫ yᵢ : 𝒴 i, Real.exp (s * ρ ⟨i, Nat.lt_succ_of_le hi⟩ p.2 (snocPast p.1 yᵢ) -
        bellmanFutureValue μ ρ s ν i (snocPast p.1 yᵢ, p.2))
        ∂(ν ⟨i, Nat.lt_succ_of_le hi⟩ p.1) := by
  rfl

theorem bellmanValue_def [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : ℕ) (hi : i ≤ n) (p : PastSpace 𝒴 i × PrefixSpace 𝒳 i) :
    bellmanValue μ ρ s ν i hi p = -Real.log (bellmanPartitionFn μ ρ s ν i hi p) := by
  rfl

private lemma measurable_and_bounds_kernel_integral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (η : Kernel α β) [hη : IsMarkovKernel η]
    {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f)) {B : ℝ}
    (hf_nonneg : ∀ a b, 0 ≤ f a b) (hf_le : ∀ a b, f a b ≤ B) :
    Measurable (fun a => ∫ b, f a b ∂(η a)) ∧
      ∀ a, 0 ≤ (∫ b, f a b ∂(η a)) ∧ (∫ b, f a b ∂(η a)) ≤ B := by
  have hf_int : ∀ a, Integrable (fun b => f a b) (η a) := fun a => by
    have : IsProbabilityMeasure (η a) := hη.isProbabilityMeasure a
    exact Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (Eventually.of_forall fun b => by
        rw [Real.norm_of_nonneg (hf_nonneg a b)]; exact hf_le a b)
  refine ⟨?_, fun a => ?_⟩
  · have hlint_meas : Measurable fun a => ∫⁻ b, ENNReal.ofReal (f a b) ∂(η a) :=
      Measurable.lintegral_kernel_prod_right hf_meas.ennreal_ofReal
    have heq : (fun a => ∫ b, f a b ∂(η a)) =
        fun a => (∫⁻ b, ENNReal.ofReal (f a b) ∂(η a)).toReal := by
      ext a
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int a)
          (Eventually.of_forall (hf_nonneg a)),
        ENNReal.toReal_ofReal (integral_nonneg (hf_nonneg a))]
    rw [heq]
    exact hlint_meas.ennreal_toReal
  · have : IsProbabilityMeasure (η a) := hη.isProbabilityMeasure a
    refine ⟨integral_nonneg (hf_nonneg a), ?_⟩
    calc ∫ b, f a b ∂(η a)
        ≤ ∫ _b : β, B ∂(η a) := integral_mono (hf_int a) (integrable_const B) (hf_le a)
      _ = B := by simp [probReal_univ]

theorem bellman_measurable_and_bounds [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (_hM : 0 ≤ M)
    (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M)
    {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] :
    ∀ (d i : ℕ) (hi : i ≤ n), n - i = d →
      Measurable (bellmanFutureValue μ ρ s ν i) ∧
      (∀ p, 0 ≤ bellmanFutureValue μ ρ s ν i p ∧
        bellmanFutureValue μ ρ s ν i p ≤ (d : ℝ) * ((-s) * M)) ∧
      Measurable (bellmanPartitionFn μ ρ s ν i hi) ∧
      (∀ p, Real.exp (-(((d + 1 : ℕ) : ℝ) * ((-s) * M))) ≤ bellmanPartitionFn μ ρ s ν i hi p ∧
        bellmanPartitionFn μ ρ s ν i hi p ≤ 1) ∧
      Measurable (bellmanValue μ ρ s ν i hi) ∧
      (∀ p, 0 ≤ bellmanValue μ ρ s ν i hi p ∧
        bellmanValue μ ρ s ν i hi p ≤ ((d + 1 : ℕ) : ℝ) * ((-s) * M)) := by
  intro d
  induction d with
  | zero =>
      intro i hi hni
      have h_in : i = n := by omega
      subst i
      have hW_meas : Measurable (bellmanFutureValue μ ρ s ν n) := by
        have hzero : bellmanFutureValue μ ρ s ν n = fun _ => (0 : ℝ) := by
          ext p; exact bellmanFutureValue_self μ ρ s ν p
        rw [hzero]; exact measurable_const
      have hW_bd : ∀ p, 0 ≤ bellmanFutureValue μ ρ s ν n p ∧
          bellmanFutureValue μ ρ s ν n p ≤ (0 : ℕ) * ((-s) * M) := fun p => by
        rw [bellmanFutureValue_self]; simp
      let iFin : Fin (n + 1) := ⟨n, Nat.lt_succ_of_le hi⟩
      let f : (PastSpace 𝒴 n × PrefixSpace 𝒳 n) × 𝒴 n → ℝ := fun q =>
        Real.exp (s * ρ iFin q.1.2 (snocPast q.1.1 q.2) -
          bellmanFutureValue μ ρ s ν n (snocPast q.1.1 q.2, q.1.2))
      have hf_meas : Measurable f :=
        Real.continuous_exp.measurable.comp (((measurable_const.mul ((hρ_meas iFin).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).sub
          (hW_meas.comp ((measurable_snocPast.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))))
      have hf_lo : ∀ p yᵢ, Real.exp (-(((0 + 1 : ℕ) : ℝ) * ((-s) * M))) ≤ f (p, yᵢ) :=
        fun p yᵢ => by
          dsimp only [f]
          rw [bellmanFutureValue_self, sub_zero]
          refine Real.exp_le_exp.mpr ?_
          have h1 : -((-s) * M) ≤ s * ρ iFin p.2 (snocPast p.1 yᵢ) := by
            nlinarith [hρ_le iFin p.2 (snocPast p.1 yᵢ), hs]
          norm_num; linarith
      have hf_hi : ∀ p yᵢ, f (p, yᵢ) ≤ 1 := fun p yᵢ => by
        dsimp only [f]
        rw [bellmanFutureValue_self, sub_zero]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg iFin _ _))
      let η : Kernel (PastSpace 𝒴 n × PrefixSpace 𝒳 n) (𝒴 n) :=
        (ν iFin).comap (Prod.fst : PastSpace 𝒴 n × PrefixSpace 𝒳 n → PastSpace 𝒴 n)
          measurable_fst
      have hZ := measurable_and_bounds_kernel_integral η (f := fun p yᵢ => f (p, yᵢ)) hf_meas
        (fun p yᵢ => (Real.exp_pos _).le) hf_hi
      have hZ_eq : (fun p : PastSpace 𝒴 n × PrefixSpace 𝒳 n => ∫ yᵢ, f (p, yᵢ) ∂(η p)) =
          bellmanPartitionFn μ ρ s ν n hi := by
        ext p
        have hη : η p = ν iFin p.1 := by dsimp only [η]; rw [Kernel.comap_apply]
        rw [hη, bellmanPartitionFn_def]
      rw [hZ_eq] at hZ
      have hZ_lo : ∀ p, Real.exp (-(((0 + 1 : ℕ) : ℝ) * ((-s) * M))) ≤
          bellmanPartitionFn μ ρ s ν n hi p := fun p => by
        have hprob : IsProbabilityMeasure (ν iFin p.1) := (hν iFin).isProbabilityMeasure p.1
        rw [bellmanPartitionFn_def]
        have hf_int : Integrable (fun yᵢ => f (p, yᵢ)) (ν iFin p.1) :=
          Integrable.of_bound
            (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            1 (Eventually.of_forall fun yᵢ => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf_hi p yᵢ)
        calc Real.exp (-(((0 + 1 : ℕ) : ℝ) * ((-s) * M)))
            = (ν iFin p.1).real Set.univ •
                Real.exp (-(((0 + 1 : ℕ) : ℝ) * ((-s) * M))) := by
                  rw [Measure.real, @measure_univ _ _ _ hprob, ENNReal.toReal_one, one_smul]
          _ = ∫ _yᵢ : 𝒴 n, Real.exp (-(((0 + 1 : ℕ) : ℝ) * ((-s) * M))) ∂(ν iFin p.1) :=
                (integral_const _).symm
          _ ≤ ∫ yᵢ, f (p, yᵢ) ∂(ν iFin p.1) :=
                integral_mono (integrable_const _) hf_int (hf_lo p)
      have hV_meas : Measurable (bellmanValue μ ρ s ν n hi) := by
        have hv : bellmanValue μ ρ s ν n hi =
            fun p => -Real.log (bellmanPartitionFn μ ρ s ν n hi p) := rfl
        rw [hv]
        exact (Real.measurable_log.comp hZ.1).neg
      refine ⟨hW_meas, hW_bd, hZ.1, fun p => ⟨hZ_lo p, (hZ.2 p).2⟩, hV_meas, fun p => ?_⟩
      have hzp : 0 < bellmanPartitionFn μ ρ s ν n hi p :=
        lt_of_lt_of_le (Real.exp_pos _) (hZ_lo p)
      rw [bellmanValue_def]
      refine ⟨neg_nonneg.mpr (Real.log_nonpos hzp.le (hZ.2 p).2), ?_⟩
      have hlog := Real.log_le_log (Real.exp_pos _) (hZ_lo p)
      rw [Real.log_exp] at hlog
      linarith
  | succ d ih =>
      intro i hi hni
      have h_lt : i + 1 ≤ n := by omega
      rcases ih (i + 1) h_lt (by omega) with ⟨_, _, _, _, hV1_meas, hV1_bd⟩
      let κX : Kernel (PrefixSpace 𝒴 i × PrefixSpace 𝒳 i) (𝒳 (i + 1)) :=
        (prefixStepKernel μ i h_lt).comap Prod.snd measurable_snd
      have hκX : IsMarkovKernel κX := inferInstance
      let g : (PrefixSpace 𝒴 i × PrefixSpace 𝒳 i) × 𝒳 (i + 1) → ℝ := fun q =>
        bellmanValue μ ρ s ν (i + 1) h_lt (q.1.1, snocPrefix (𝒴 := 𝒳) (q.1.2, q.2))
      have hg_meas : Measurable g :=
        hV1_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snocPrefix.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      have hW_int := measurable_and_bounds_kernel_integral κX (f := fun p xNext => g (p, xNext))
        hg_meas (fun p xNext => (hV1_bd _).1) (fun p xNext => (hV1_bd _).2)
      have hW_eq : (fun p => ∫ xNext, g (p, xNext) ∂(κX p)) =
          bellmanFutureValue μ ρ s ν i := by
        ext p
        rw [bellmanFutureValue_of_lt μ ρ s ν h_lt]
        dsimp only [κX, g]
        rw [Kernel.comap_apply]
      rw [hW_eq] at hW_int
      have hW_meas : Measurable (bellmanFutureValue μ ρ s ν i) := hW_int.1
      have hW_bd : ∀ p, 0 ≤ bellmanFutureValue μ ρ s ν i p ∧
          bellmanFutureValue μ ρ s ν i p ≤ ((d + 1 : ℕ) : ℝ) * ((-s) * M) := fun p => by
        simpa only [← congrFun hW_eq p] using hW_int.2 p
      let iFin : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      let f : (PastSpace 𝒴 i × PrefixSpace 𝒳 i) × 𝒴 i → ℝ := fun q =>
        Real.exp (s * ρ iFin q.1.2 (snocPast q.1.1 q.2) -
          bellmanFutureValue μ ρ s ν i (snocPast q.1.1 q.2, q.1.2))
      have hf_meas : Measurable f :=
        Real.continuous_exp.measurable.comp (((measurable_const.mul ((hρ_meas iFin).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).sub
          (hW_meas.comp ((measurable_snocPast.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))))
      have hf_lo : ∀ p yᵢ,
          Real.exp (-(((d + 1 + 1 : ℕ) : ℝ) * ((-s) * M))) ≤ f (p, yᵢ) := fun p yᵢ => by
        dsimp only [f]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -((-s) * M) ≤ s * ρ iFin p.2 (snocPast p.1 yᵢ) := by
          nlinarith [hρ_le iFin p.2 (snocPast p.1 yᵢ), hs]
        have h2 : bellmanFutureValue μ ρ s ν i (snocPast p.1 yᵢ, p.2) ≤
            ((d + 1 : ℕ) : ℝ) * ((-s) * M) := (hW_bd _).2
        push_cast at h2 ⊢
        linarith
      have hf_hi : ∀ p yᵢ, f (p, yᵢ) ≤ 1 := fun p yᵢ => by
        dsimp only [f]
        refine Real.exp_le_one_iff.mpr ?_
        have h1 : s * ρ iFin p.2 (snocPast p.1 yᵢ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg iFin _ _)
        have h2 : 0 ≤ bellmanFutureValue μ ρ s ν i (snocPast p.1 yᵢ, p.2) := (hW_bd _).1
        linarith
      let η : Kernel (PastSpace 𝒴 i × PrefixSpace 𝒳 i) (𝒴 i) :=
        (ν iFin).comap (Prod.fst : PastSpace 𝒴 i × PrefixSpace 𝒳 i → PastSpace 𝒴 i)
          measurable_fst
      have hZ := measurable_and_bounds_kernel_integral η (f := fun p yᵢ => f (p, yᵢ)) hf_meas
        (fun p yᵢ => (Real.exp_pos _).le) hf_hi
      have hZ_eq : (fun p : PastSpace 𝒴 i × PrefixSpace 𝒳 i => ∫ yᵢ, f (p, yᵢ) ∂(η p)) =
          bellmanPartitionFn μ ρ s ν i hi := by
        ext p
        have hη : η p = ν iFin p.1 := by dsimp only [η]; rw [Kernel.comap_apply]
        rw [hη, bellmanPartitionFn_def]
      rw [hZ_eq] at hZ
      have hZ_lo : ∀ p, Real.exp (-(((d + 1 + 1 : ℕ) : ℝ) * ((-s) * M))) ≤
          bellmanPartitionFn μ ρ s ν i hi p := fun p => by
        have hprob : IsProbabilityMeasure (ν iFin p.1) := (hν iFin).isProbabilityMeasure p.1
        rw [bellmanPartitionFn_def]
        have hf_int : Integrable (fun yᵢ => f (p, yᵢ)) (ν iFin p.1) :=
          Integrable.of_bound
            (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            1 (Eventually.of_forall fun yᵢ => by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf_hi p yᵢ)
        calc Real.exp (-(((d + 1 + 1 : ℕ) : ℝ) * ((-s) * M)))
            = (ν iFin p.1).real Set.univ •
                Real.exp (-(((d + 1 + 1 : ℕ) : ℝ) * ((-s) * M))) := by
                  rw [Measure.real, @measure_univ _ _ _ hprob, ENNReal.toReal_one, one_smul]
          _ = ∫ _yᵢ : 𝒴 i, Real.exp (-(((d + 1 + 1 : ℕ) : ℝ) * ((-s) * M))) ∂(ν iFin p.1) :=
                (integral_const _).symm
          _ ≤ ∫ yᵢ, f (p, yᵢ) ∂(ν iFin p.1) :=
                integral_mono (integrable_const _) hf_int (hf_lo p)
      have hV_meas : Measurable (bellmanValue μ ρ s ν i hi) := by
        have hv : bellmanValue μ ρ s ν i hi =
            fun p => -Real.log (bellmanPartitionFn μ ρ s ν i hi p) := rfl
        rw [hv]
        exact (Real.measurable_log.comp hZ.1).neg
      refine ⟨hW_meas, hW_bd, hZ.1, fun p => ⟨hZ_lo p, (hZ.2 p).2⟩, hV_meas, fun p => ?_⟩
      have hzp : 0 < bellmanPartitionFn μ ρ s ν i hi p :=
        lt_of_lt_of_le (Real.exp_pos _) (hZ_lo p)
      rw [bellmanValue_def]
      refine ⟨neg_nonneg.mpr (Real.log_nonpos hzp.le (hZ.2 p).2), ?_⟩
      have hlog := Real.log_le_log (Real.exp_pos _) (hZ_lo p)
      rw [Real.log_exp] at hlog
      linarith

/-- Step-$i$ Bellman-optimal conditional output kernel
$q^*_i(dy_i; y^{i-1}, x^i) = \frac{e^{s \rho_i(x^i, y^i) - W_i(y^i, x^i)}
\nu_i(dy_i; y^{i-1})}{Z_i(y^{i-1}, x^i)}$. -/
noncomputable def bellmanStepKernel [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    Kernel (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) (𝒴 i.val) :=
  ((ν i).comap Prod.fst measurable_fst).withDensity fun p yᵢ =>
    ENNReal.ofReal (Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ) -
      bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) /
      bellmanPartitionFn μ ρ s ν i.val (Nat.le_of_lt_succ i.isLt) p)

/-- Sequence of Bellman-optimal causal transition kernels $q^* = (q^*_0, \ldots, q^*_n)$. -/
noncomputable def bellmanCausalKernelSeq [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] :
    CausalKernelSeq 𝒳 𝒴 n :=
  fun i => bellmanStepKernel μ ρ s ν i

theorem bellmanCausalKernelSeq_apply [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsFiniteMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    bellmanCausalKernelSeq μ ρ s ν i = bellmanStepKernel μ ρ s ν i := by
  rfl

theorem bellmanStepKernel_apply_eq_tilted [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1))
    (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :
    bellmanStepKernel μ ρ s ν i p =
      (ν i p.1).tilted fun yᵢ =>
        s * ρ i p.2 (snocPast p.1 yᵢ) -
          bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2) := by
  have hi := Nat.le_of_lt_succ i.isLt
  have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
    (n - i.val) i.val hi rfl
  have hd_meas : Measurable (Function.uncurry fun p (yᵢ : 𝒴 i.val) =>
      ENNReal.ofReal (Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ) -
        bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2)) /
        bellmanPartitionFn μ ρ s ν i.val hi p)) :=
    ((Real.continuous_exp.measurable.comp (((measurable_const.mul ((hρ_meas i).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).sub
      (hb.1.comp ((measurable_snocPast.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))))).div
      (hb.2.2.1.comp measurable_fst)).ennreal_ofReal
  ext t ht
  rw [bellmanStepKernel, Kernel.withDensity_apply _ hd_meas p, Kernel.comap_apply,
    withDensity_apply _ ht, tilted_apply' _ _ ht, ← bellmanPartitionFn_def]

theorem isMarkovKernel_bellmanStepKernel [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    IsMarkovKernel (bellmanStepKernel μ ρ s ν i) := by
  refine ⟨fun p => ?_⟩
  rw [bellmanStepKernel_apply_eq_tilted μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν i p]
  have hi := Nat.le_of_lt_succ i.isLt
  have hb := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
    (n - i.val) i.val hi rfl
  have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
  have hf_meas : Measurable (fun yᵢ : 𝒴 i.val => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ) -
      bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul ((hρ_meas i).comp
      (measurable_const.prodMk (measurable_snocPast.comp
        (measurable_const.prodMk measurable_id))))).sub
      (hb.1.comp ((measurable_snocPast.comp
        (measurable_const.prodMk measurable_id)).prodMk measurable_const)))
  have hf_int : Integrable (fun yᵢ : 𝒴 i.val => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ) -
      bellmanFutureValue μ ρ s ν i.val (snocPast p.1 yᵢ, p.2))) (ν i p.1) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun yᵢ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg i _ _)) (hb.2.1 _).1)))
  exact isProbabilityMeasure_tilted hf_int

end BellmanRecursion

section SequentialPrefixChainRule

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private noncomputable def prefixJointMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (q : CausalKernelSeq 𝒳 𝒴 n) (m : ℕ) (hm : m ≤ n) :
    Measure (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) :=
  (μ.map (prefixTrunc hm)) ⊗ₘ causalConvolveAux q m hm

private noncomputable def liftJointMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (q : CausalKernelSeq 𝒳 𝒴 n) (m : ℕ) (hm : m + 1 ≤ n) :
    Measure (PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m) :=
  (μ.map (prefixTrunc hm)) ⊗ₘ
    ((causalConvolveAux q m (Nat.le_of_succ_le hm)).comap (prefixPrev (𝒳 := 𝒳))
      measurable_prefixPrev)

private def pastProj {n : ℕ} (i : Fin (n + 1)) (z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) :
    PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val :=
  ((fun k : Fin i.val => z.2 ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩),
    prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)

private lemma measurable_pastProj {n : ℕ} (i : Fin (n + 1)) :
    Measurable (pastProj (𝒳 := 𝒳) (𝒴 := 𝒴) i) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd).prodMk
    ((measurable_prefixTrunc _).comp measurable_fst)

/-- Joint law of the causal history $(Y^{i-1}, X^i)$ at step $i$ under source $\mu$ and causal
kernel sequence $q$. -/
noncomputable def pastJointMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (q : CausalKernelSeq 𝒳 𝒴 n) (i : Fin (n + 1)) :
    Measure (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :=
  (jointMeasure μ (causalConvolve q)).map (pastProj i)

private lemma isProbabilityMeasure_prefixJointMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm : m ≤ n) :
    IsProbabilityMeasure (prefixJointMeasure μ q m hm) := by
  rw [prefixJointMeasure]; infer_instance

instance instIsProbabilityMeasure_pastJointMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (i : Fin (n + 1)) :
    IsProbabilityMeasure (pastJointMeasure μ q i) := by
  have : IsProbabilityMeasure (jointMeasure μ (causalConvolve q)) := by
    rw [jointMeasure_def]; infer_instance
  rw [pastJointMeasure]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pastProj i).aemeasurable).mpr
    inferInstance

private lemma map_causalConvolveAux_prefixPrev' {n m : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [hq : ∀ i, IsMarkovKernel (q i)] (hm : m + 1 ≤ n) :
    (causalConvolveAux q (m + 1) hm).map (prefixPrev (𝒳 := 𝒴)) =
      (causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
  rw [causalConvolveAux_succ,
    ← Kernel.map_comp_right _ measurable_snocPrefix measurable_prefixPrev,
    prefixPrev_comp_snocPrefix']
  have : IsMarkovKernel (q ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hq _
  rw [← Kernel.fst_eq]
  exact Kernel.fst_compProd
    ((causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
      (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev)
    ((q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
      (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) measurable_swap)

private lemma prefixJointMeasure_eq_map_jointMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    ∀ (d m : ℕ) (hdm : m + d = n),
      (jointMeasure μ (causalConvolve q)).map (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc (by omega : m ≤ n) z.1, prefixTrunc (by omega : m ≤ n) z.2)) =
        prefixJointMeasure μ q m (by omega) := by
  intro d
  induction d with
  | zero =>
      intro m hdm
      have h0 : m = n := by omega
      subst m
      have hid : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc (by omega : n ≤ n) z.1, prefixTrunc (by omega : n ≤ n) z.2)) = id := by
        ext z k <;> simp [prefixTrunc_apply]
      have hμ_id : μ.map (prefixTrunc (by omega : n ≤ n)) = μ := by
        rw [show prefixTrunc (𝒳 := 𝒳) (by omega : n ≤ n) = id from prefixTrunc_le_refl_id',
          Measure.map_id]
      rw [hid, Measure.map_id, prefixJointMeasure, hμ_id, jointMeasure_def, causalConvolve_def]
  | succ d ih =>
      intro m hdm
      have hm1 : m + 1 ≤ n := by omega
      have hm : m ≤ n := by omega
      have hsucc := ih (m + 1) (by omega)
      have hm1_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2) :=
        ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
          ((measurable_prefixTrunc hm1).comp measurable_snd)
      have hprev_y :
          (jointMeasure μ (causalConvolve q)).map (fun z =>
              (prefixTrunc hm1 z.1, prefixTrunc hm z.2)) =
            liftJointMeasure μ q m hm1 := by
        have hcomp :
            Prod.map (id : PrefixSpace 𝒳 (m + 1) → PrefixSpace 𝒳 (m + 1)) (prefixPrev (𝒳 := 𝒴)) ∘
              (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
                (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2)) =
              fun z => (prefixTrunc hm1 z.1, prefixTrunc hm z.2) := by
          ext z k <;> simp [prefixPrev_apply, prefixTrunc_apply]
        have hmp := congrArg (Measure.map (Prod.map id (prefixPrev (𝒳 := 𝒴)))) hsucc
        rw [Measure.map_map (measurable_id.prodMap measurable_prefixPrev) hm1_pair,
          hcomp, prefixJointMeasure, ← Measure.compProd_map measurable_prefixPrev,
          map_causalConvolveAux_prefixPrev' q hm1] at hmp
        exact hmp
      have hcomp_x :
          Prod.map (prefixPrev (𝒳 := 𝒳)) (id : PrefixSpace 𝒴 m → PrefixSpace 𝒴 m) ∘
            (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
              (prefixTrunc hm1 z.1, prefixTrunc hm z.2)) =
            fun z => (prefixTrunc hm z.1, prefixTrunc hm z.2) := by
        ext z k <;> simp [prefixPrev_apply, prefixTrunc_apply]
      have hm_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc hm1 z.1, prefixTrunc hm z.2) :=
        ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
          ((measurable_prefixTrunc hm).comp measurable_snd)
      have hmp2 := congrArg (Measure.map (Prod.map (prefixPrev (𝒳 := 𝒳)) id)) hprev_y
      rw [Measure.map_map (measurable_prefixPrev.prodMap measurable_id) hm_pair,
        hcomp_x, liftJointMeasure, Measure.map_prodMap_compProd_comap _ _ measurable_prefixPrev,
        Measure.map_map measurable_prefixPrev (measurable_prefixTrunc hm1),
        prefixPrev_comp_prefixTrunc'] at hmp2
      exact hmp2

private lemma liftJointMeasure_eq_map_jointMeasure {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm1 : m + 1 ≤ n) :
    (jointMeasure μ (causalConvolve q)).map (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (prefixTrunc hm1 z.1, prefixTrunc (Nat.le_of_succ_le hm1) z.2)) =
      liftJointMeasure μ q m hm1 := by
  have hm := Nat.le_of_succ_le hm1
  have hsucc := prefixJointMeasure_eq_map_jointMeasure μ q (n - (m + 1)) (m + 1) (by omega)
  have hcomp :
      Prod.map (id : PrefixSpace 𝒳 (m + 1) → PrefixSpace 𝒳 (m + 1)) (prefixPrev (𝒳 := 𝒴)) ∘
        (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2)) =
        fun z => (prefixTrunc hm1 z.1, prefixTrunc hm z.2) := by
    ext z k <;> simp [prefixPrev_apply, prefixTrunc_apply]
  have hm1_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc hm1 z.1, prefixTrunc hm1 z.2) :=
    ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
      ((measurable_prefixTrunc hm1).comp measurable_snd)
  have hmp := congrArg (Measure.map (Prod.map id (prefixPrev (𝒳 := 𝒴)))) hsucc
  rw [Measure.map_map (measurable_id.prodMap measurable_prefixPrev) hm1_pair,
    hcomp, prefixJointMeasure, ← Measure.compProd_map measurable_prefixPrev,
    map_causalConvolveAux_prefixPrev' q hm1] at hmp
  exact hmp

private lemma pastJointMeasure_zero {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    pastJointMeasure μ q ⟨0, Nat.zero_lt_succ n⟩ =
      (μ.map (prefixTrunc (Nat.zero_le n))).map
        (fun x : PrefixSpace 𝒳 0 => ((fun k : Fin 0 => Fin.elim0 k), x)) := by
  have hfn : pastProj (𝒳 := 𝒳) (𝒴 := 𝒴) ⟨0, Nat.zero_lt_succ n⟩ =
      (fun x : PrefixSpace 𝒳 0 => ((fun k : Fin 0 => Fin.elim0 k), x)) ∘
        (prefixTrunc (Nat.zero_le n) ∘ Prod.fst) := by
    ext z
    · exact Fin.elim0 ‹_›
    · rfl
  have hm0 : Measurable (fun x : PrefixSpace 𝒳 0 =>
      ((fun k : Fin 0 => Fin.elim0 k : PastSpace 𝒴 0), x)) :=
    measurable_const.prodMk measurable_id
  rw [pastJointMeasure, hfn,
    ← Measure.map_map hm0 ((measurable_prefixTrunc _).comp measurable_fst),
    ← Measure.map_map (measurable_prefixTrunc _) measurable_fst]
  have hfst : (jointMeasure μ (causalConvolve q)).map Prod.fst = μ :=
    jointMeasure_fst μ (causalConvolve q)
  rw [hfst]

private lemma pastJointMeasure_succ {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm1 : m + 1 ≤ n) :
    pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩ =
      (liftJointMeasure μ q m hm1).map Prod.swap := by
  have hm_pair : Measurable fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc hm1 z.1, prefixTrunc (Nat.le_of_succ_le hm1) z.2) :=
    ((measurable_prefixTrunc hm1).comp measurable_fst).prodMk
      ((measurable_prefixTrunc _).comp measurable_snd)
  have hcomp : Prod.swap ∘ (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        (prefixTrunc hm1 z.1, prefixTrunc (Nat.le_of_succ_le hm1) z.2)) =
      pastProj ⟨m + 1, Nat.lt_succ_of_le hm1⟩ := by
    ext z k <;> simp [pastProj, prefixTrunc_apply]
  rw [← liftJointMeasure_eq_map_jointMeasure μ q m hm1,
    Measure.map_map measurable_swap hm_pair, hcomp, pastJointMeasure]

private lemma liftJointMeasure_eq_map_compProd_prefixStep [∀ t, StandardBorelSpace (𝒳 t)]
    [∀ t, Nonempty (𝒳 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm1 : m + 1 ≤ n) :
    ((prefixJointMeasure μ q m (Nat.le_of_succ_le hm1)) ⊗ₘ
        ((prefixStepKernel μ m hm1).comap Prod.fst measurable_fst)).map
        (pastPrefixSwapEquiv 𝒳 𝒴 m) =
      liftJointMeasure μ q m hm1 := by
  have hm := Nat.le_of_succ_le hm1
  let μm := μ.map (prefixTrunc hm)
  let K := causalConvolveAux q m hm
  let κX := prefixStepKernel μ m hm1
  have : IsProbabilityMeasure μm := inferInstance
  have : IsMarkovKernel K := inferInstance
  have : IsMarkovKernel κX := inferInstance
  have hpm : IsProbabilityMeasure (prefixJointMeasure μ q m hm) :=
    isProbabilityMeasure_prefixJointMeasure μ q m hm
  have he_meas : Measurable (pastPrefixSwapEquiv 𝒳 𝒴 m) := (pastPrefixSwapEquiv 𝒳 𝒴 m).measurable
  ext s hs
  rw [Measure.map_apply he_meas hs, Measure.compProd_apply (he_meas hs),
    liftJointMeasure, Measure.compProd_apply hs]
  have hL_inner : ∀ p : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m,
      ((κX.comap (Prod.fst : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m → PrefixSpace 𝒳 m)
          (measurable_fst :
            Measurable (Prod.fst : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m → PrefixSpace 𝒳 m))) p)
        (Prod.mk p ⁻¹' (pastPrefixSwapEquiv 𝒳 𝒴 m ⁻¹' s)) =
        ∫⁻ x' : 𝒳 (m + 1), s.indicator 1 (snocPrefix (p.1, x'), p.2) ∂(κX p.1) := fun p => by
    rw [Kernel.comap_apply, ← lintegral_indicator_one
      ((he_meas hs).preimage measurable_prodMk_left)]
    refine lintegral_congr fun x' => ?_
    rfl
  change (∫⁻ p, ((κX.comap Prod.fst measurable_fst) p)
      (Prod.mk p ⁻¹' (pastPrefixSwapEquiv 𝒳 𝒴 m ⁻¹' s)) ∂(prefixJointMeasure μ q m hm)) =
    ∫⁻ x1, (K.comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev x1) (Prod.mk x1 ⁻¹' s)
      ∂(μ.map (prefixTrunc hm1))
  simp_rw [hL_inner]
  have hmL : Measurable (fun p : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m =>
      ∫⁻ x' : 𝒳 (m + 1), s.indicator 1 (snocPrefix (p.1, x'), p.2) ∂(κX p.1)) := by
    have hm_ind : Measurable (Function.uncurry fun (p : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m)
        (x' : 𝒳 (m + 1)) =>
        s.indicator (1 : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m → ℝ≥0∞)
          (snocPrefix (p.1, x'), p.2)) :=
      (Measurable.indicator measurable_const hs).comp he_meas
    let κX_p : Kernel (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) (𝒳 (m + 1)) :=
      κX.comap Prod.fst measurable_fst
    have h_eq : (fun p : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m =>
        ∫⁻ x' : 𝒳 (m + 1), s.indicator 1 (snocPrefix (p.1, x'), p.2) ∂(κX p.1)) =
        fun p => ∫⁻ x' : 𝒳 (m + 1), s.indicator 1 (snocPrefix (p.1, x'), p.2) ∂(κX_p p) :=
      funext fun p => by dsimp only [κX_p]; rw [Kernel.comap_apply]
    rw [h_eq]
    exact Measurable.lintegral_kernel_prod_right hm_ind
  rw [show prefixJointMeasure μ q m hm = μm ⊗ₘ K from rfl, Measure.lintegral_compProd hmL]
  have hswap : ∀ x : PrefixSpace 𝒳 m,
      (∫⁻ y : PrefixSpace 𝒴 m, ∫⁻ x' : 𝒳 (m + 1),
          s.indicator 1 (snocPrefix (x, x'), y) ∂(κX x) ∂(K x)) =
        ∫⁻ x' : 𝒳 (m + 1), ∫⁻ y : PrefixSpace 𝒴 m,
          s.indicator 1 (snocPrefix (x, x'), y) ∂(K x) ∂(κX x) := fun x => by
    have hm_xy : Measurable (Function.uncurry fun y x' =>
        s.indicator (1 : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m → ℝ≥0∞)
          (snocPrefix (x, x'), y)) :=
      (measurable_const.indicator hs).comp
        ((measurable_snocPrefix.comp
          (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
    exact lintegral_lintegral_swap hm_xy.aemeasurable
  simp_rw [hswap]
  have hK_comap : ∀ x x',
      (∫⁻ y : PrefixSpace 𝒴 m, s.indicator 1 (snocPrefix (x, x'), y) ∂(K x)) =
        (K.comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev (snocPrefix (x, x')))
          (Prod.mk (snocPrefix (x, x')) ⁻¹' s) := fun x x' => by
    rw [Kernel.comap_apply, show prefixPrev (snocPrefix (x, x')) = x from
      congrFun prefixPrev_comp_snocPrefix' (x, x')]
    rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
    rfl
  simp_rw [hK_comap]
  rw [map_prefixTrunc_succ_eq_compProd μ m hm1, lintegral_map _ measurable_snocPrefix]
  · rw [Measure.lintegral_compProd]
    exact (Kernel.measurable_kernel_prodMk_left hs).comp measurable_snocPrefix
  · exact Kernel.measurable_kernel_prodMk_left hs

private lemma prefixJointMeasure_zero_eq_map_compProd {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] :
    ((pastJointMeasure μ q ⟨0, Nat.zero_lt_succ n⟩) ⊗ₘ q ⟨0, Nat.zero_lt_succ n⟩).map
        (zeroJointEquiv 𝒳 𝒴) =
      prefixJointMeasure μ q 0 (Nat.zero_le n) := by
  let g0 : PrefixSpace 𝒳 0 → PastSpace 𝒴 0 × PrefixSpace 𝒳 0 :=
    fun x => ((fun k : Fin 0 => Fin.elim0 k), x)
  have hg0 : Measurable g0 :=
    (Measurable.of_eval fun k => Fin.elim0 k).prodMk measurable_id
  have hcomp : ((zeroJointEquiv 𝒳 𝒴 : _ → _) ∘ Prod.map g0 id) =
      Prod.map id (zeroPrefixEquiv 𝒴) := by
    ext p <;> rfl
  rw [pastJointMeasure_zero, ← Measure.map_prodMap_compProd_comap _ _ hg0,
    Measure.map_map (zeroJointEquiv 𝒳 𝒴).measurable (hg0.prodMap measurable_id),
    hcomp, ← Measure.compProd_map (zeroPrefixEquiv 𝒴).measurable, prefixJointMeasure,
    causalConvolveAux_zero]
  rfl

private lemma compProd_compProd_map_arrange' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (η : Kernel (β × α) γ) [IsSFiniteKernel η] :
    (μ ⊗ₘ (κ ⊗ₖ (η.comap Prod.swap measurable_swap))).map
        (fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) =
      ((μ ⊗ₘ κ).map Prod.swap) ⊗ₘ η := by
  have hmeas : Measurable (fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  ext st hst
  rw [Measure.map_apply hmeas hst, Measure.compProd_apply (hmeas hst),
    Measure.compProd_apply hst]
  simp_rw [Kernel.compProd_apply ((hmeas hst).preimage measurable_prodMk_left),
    Kernel.comap_apply, Prod.swap_prod_mk]
  have h1 : ∀ a : α, (∫⁻ b : β, η (b, a) (Prod.mk b ⁻¹' (Prod.mk a ⁻¹'
      ((fun p : α × (β × γ) => ((p.2.1, p.1), p.2.2)) ⁻¹' st))) ∂κ a) =
      ∫⁻ b : β, η (b, a) (Prod.mk (b, a) ⁻¹' st) ∂κ a := fun _ => rfl
  simp_rw [h1]
  have hmeas_fun : Measurable (fun q : β × α => η q (Prod.mk q ⁻¹' st)) :=
    Kernel.measurable_kernel_prodMk_left hst
  rw [lintegral_map hmeas_fun measurable_swap]
  exact (Measure.lintegral_compProd (hmeas_fun.comp measurable_swap)).symm

private lemma prefixJointMeasure_succ_eq_map_compProd {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm1 : m + 1 ≤ n) :
    ((pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) ⊗ₘ
        q ⟨m + 1, Nat.lt_succ_of_le hm1⟩).map (succJointEquiv 𝒳 𝒴 m) =
      prefixJointMeasure μ q (m + 1) hm1 := by
  let τ : PrefixSpace 𝒳 (m + 1) × (PrefixSpace 𝒴 m × 𝒴 (m + 1)) →
      (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) :=
    fun p => ((p.2.1, p.1), p.2.2)
  have hτ : Measurable τ :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomp : ((succJointEquiv 𝒳 𝒴 m : _ → _) ∘ τ) = Prod.map id (snocPrefix (𝒴 := 𝒴)) := by
    ext p <;> rfl
  rw [pastJointMeasure_succ μ q m hm1, liftJointMeasure,
    ← compProd_compProd_map_arrange' (μ.map (prefixTrunc hm1)) _ (q ⟨m + 1, Nat.lt_succ_of_le hm1⟩),
    Measure.map_map (succJointEquiv 𝒳 𝒴 m).measurable hτ, hcomp,
    ← Measure.compProd_map measurable_snocPrefix, prefixJointMeasure, causalConvolveAux_succ]
  rfl

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have hle := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at hle
  have hid : (e.symm ∘ e) = id := funext e.left_inv
  rwa [hid, Measure.map_id, Measure.map_id] at hle

private lemma klDiv_prefixJointMeasure_eq_sum
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q r : CausalKernelSeq 𝒳 𝒴 n) [hq : ∀ i, IsMarkovKernel (q i)]
    [hr : ∀ i, IsMarkovKernel (r i)] :
    ∀ (m : ℕ) (hm : m ≤ n),
      klDiv (prefixJointMeasure μ q m hm) (prefixJointMeasure μ r m hm) =
        ∑ i : Fin (m + 1), ∫⁻ p,
          klDiv (q ⟨i.val, by omega⟩ p) (r ⟨i.val, by omega⟩ p)
          ∂(pastJointMeasure μ q ⟨i.val, by omega⟩) := by
  intro m
  induction m with
  | zero =>
      intro hm
      rw [Fin.sum_univ_one]
      have hq0 := prefixJointMeasure_zero_eq_map_compProd μ q
      have hr0 := prefixJointMeasure_zero_eq_map_compProd μ r
      have hprob_pq : IsProbabilityMeasure
          (pastJointMeasure μ q ⟨0, Nat.zero_lt_succ n⟩) :=
        instIsProbabilityMeasure_pastJointMeasure μ q _
      have hprob_pr : IsProbabilityMeasure
          (pastJointMeasure μ r ⟨0, Nat.zero_lt_succ n⟩) :=
        instIsProbabilityMeasure_pastJointMeasure μ r _
      have : IsMarkovKernel (q ⟨0, Nat.zero_lt_succ n⟩) := hq _
      have : IsMarkovKernel (r ⟨0, Nat.zero_lt_succ n⟩) := hr _
      rw [← hq0, ← hr0, klDiv_map_measurableEquiv (zeroJointEquiv 𝒳 𝒴)]
      have heq_past : pastJointMeasure μ r ⟨0, Nat.zero_lt_succ n⟩ =
          pastJointMeasure μ q ⟨0, Nat.zero_lt_succ n⟩ := by
        rw [pastJointMeasure_zero, pastJointMeasure_zero]
      rw [heq_past, TauCeti.klDiv_compProd_right]
      rfl
  | succ m ih =>
      intro hm1
      have hm := Nat.le_of_succ_le hm1
      have hq_succ := prefixJointMeasure_succ_eq_map_compProd μ q m hm1
      have hr_succ := prefixJointMeasure_succ_eq_map_compProd μ r m hm1
      have hprob_pq : IsProbabilityMeasure
          (pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) :=
        instIsProbabilityMeasure_pastJointMeasure μ q _
      have hprob_pr : IsProbabilityMeasure
          (pastJointMeasure μ r ⟨m + 1, Nat.lt_succ_of_le hm1⟩) :=
        instIsProbabilityMeasure_pastJointMeasure μ r _
      have : IsMarkovKernel (q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) := hq _
      have : IsMarkovKernel (r ⟨m + 1, Nat.lt_succ_of_le hm1⟩) := hr _
      have hstep1 : klDiv (prefixJointMeasure μ q (m + 1) hm1)
          (prefixJointMeasure μ r (m + 1) hm1) =
          klDiv (pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩)
            (pastJointMeasure μ r ⟨m + 1, Nat.lt_succ_of_le hm1⟩) +
          ∫⁻ p, klDiv (q ⟨m + 1, Nat.lt_succ_of_le hm1⟩ p)
            (r ⟨m + 1, Nat.lt_succ_of_le hm1⟩ p)
            ∂(pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) := by
        rw [← hq_succ, ← hr_succ, klDiv_map_measurableEquiv (succJointEquiv 𝒳 𝒴 m)]
        exact TauCeti.klDiv_compProd_eq_add_lintegral
      have hstep2 : klDiv (pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩)
            (pastJointMeasure μ r ⟨m + 1, Nat.lt_succ_of_le hm1⟩) =
          klDiv (prefixJointMeasure μ q m hm) (prefixJointMeasure μ r m hm) := by
        have hlift_q := liftJointMeasure_eq_map_compProd_prefixStep μ q m hm1
        have hlift_r := liftJointMeasure_eq_map_compProd_prefixStep μ r m hm1
        have hprob_mq : IsProbabilityMeasure (prefixJointMeasure μ q m hm) :=
          isProbabilityMeasure_prefixJointMeasure μ q m hm
        have hprob_mr : IsProbabilityMeasure (prefixJointMeasure μ r m hm) :=
          isProbabilityMeasure_prefixJointMeasure μ r m hm
        let κX_prod : Kernel (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) (𝒳 (m + 1)) :=
          (prefixStepKernel μ m hm1).comap Prod.fst measurable_fst
        have : IsMarkovKernel κX_prod := Kernel.IsMarkovKernel.comap _ _
        have hprob_lq : IsProbabilityMeasure (liftJointMeasure μ q m hm1) := by
          rw [liftJointMeasure]; infer_instance
        have hprob_lr : IsProbabilityMeasure (liftJointMeasure μ r m hm1) := by
          rw [liftJointMeasure]; infer_instance
        rw [pastJointMeasure_succ μ q m hm1, pastJointMeasure_succ μ r m hm1,
          show (Prod.swap :
              PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m →
                PrefixSpace 𝒴 m × PrefixSpace 𝒳 (m + 1)) = ⇑(MeasurableEquiv.prodComm) from rfl,
          klDiv_map_measurableEquiv (MeasurableEquiv.prodComm), ← hlift_q, ← hlift_r,
          klDiv_map_measurableEquiv (pastPrefixSwapEquiv 𝒳 𝒴 m),
          TauCeti.klDiv_compProd_eq_add_lintegral]
        have hzero : (∫⁻ p : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m,
            klDiv (κX_prod p) (κX_prod p) ∂(prefixJointMeasure μ q m hm)) = 0 := by
          refine lintegral_eq_zero_of_ae_eq_zero ?_
          exact ae_of_all _ fun p => InformationTheory.klDiv_self _
        rw [hzero, add_zero]
      rw [hstep1, hstep2, ih hm]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rfl

/-- **Sequential causal prefix KL chain rule**: For any two Markov causal kernel sequences
$q, r$ on standard Borel alphabets,
$$\mathbb{D}(P_{\mu, q} \parallel P_{\mu, r}) =
\sum_{i=0}^n \int \mathbb{D}(q_i(y^{i-1}, x^i) \parallel r_i(y^{i-1}, x^i))
\, dP_{q, (Y^{i-1}, X^i)}.$$ -/
theorem klDiv_jointMeasure_causalConvolve
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q r : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)] [∀ i, IsMarkovKernel (r i)] :
    klDiv (jointMeasure μ (causalConvolve q)) (jointMeasure μ (causalConvolve r)) =
      ∑ i : Fin (n + 1), ∫⁻ p, klDiv (q i p) (r i p) ∂(pastJointMeasure μ q i) := by
  have hq : prefixJointMeasure μ q n (le_refl n) = jointMeasure μ (causalConvolve q) := by
    rw [prefixJointMeasure, prefixTrunc_le_refl_id', Measure.map_id,
      ← causalConvolve_def, ← jointMeasure_def]
  have hr : prefixJointMeasure μ r n (le_refl n) = jointMeasure μ (causalConvolve r) := by
    rw [prefixJointMeasure, prefixTrunc_le_refl_id', Measure.map_id,
      ← causalConvolve_def, ← jointMeasure_def]
  rw [← hq, ← hr]
  exact klDiv_prefixJointMeasure_eq_sum μ q r n (le_refl n)

theorem integral_pastJointMeasure_zero {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    {f : PastSpace 𝒴 0 × PrefixSpace 𝒳 0 → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (_hf_nonneg : ∀ p, 0 ≤ f p) (_hf_le : ∀ p, f p ≤ B) :
    ∫ p, f p ∂(pastJointMeasure μ q ⟨0, Nat.zero_lt_succ n⟩) =
      ∫ x₀ : PrefixSpace 𝒳 0, f ((fun k : Fin 0 => Fin.elim0 k), x₀)
        ∂(μ.map (prefixTrunc (Nat.zero_le n))) := by
  have hm0 : Measurable (fun x : PrefixSpace 𝒳 0 =>
      ((fun k : Fin 0 => Fin.elim0 k : PastSpace 𝒴 0), x)) :=
    measurable_const.prodMk measurable_id
  rw [pastJointMeasure_zero, integral_map hm0.aemeasurable hf_meas.aestronglyMeasurable]

theorem integral_snocPast_pastJointMeasure {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (i : Fin (n + 1)) {g : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_nonneg : ∀ w, 0 ≤ g w) (hg_le : ∀ w, g w ≤ B) :
    ∫ p, (∫ yᵢ, g (p.2, snocPast p.1 yᵢ) ∂(q i p)) ∂(pastJointMeasure μ q i) =
      ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
        g (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
          prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)
        ∂(jointMeasure μ (causalConvolve q)) := by
  have hprob_p : IsProbabilityMeasure (pastJointMeasure μ q i) :=
    instIsProbabilityMeasure_pastJointMeasure μ q i
  have hprob_j : IsProbabilityMeasure (jointMeasure μ (causalConvolve q)) := by
    rw [jointMeasure_def]; infer_instance
  have hcomp_int : Integrable (fun p : (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) × 𝒴 i.val =>
      g (p.1.2, snocPast p.1.1 p.2)) ((pastJointMeasure μ q i) ⊗ₘ q i) := by
    refine Integrable.of_bound (hg_meas.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snocPast.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)))).aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hg_nonneg _)]; exact hg_le _
  have htrunc_meas : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
        prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) :=
    ((measurable_prefixTrunc _).comp measurable_fst).prodMk
      ((measurable_prefixTrunc _).comp measurable_snd)
  rw [← Measure.integral_compProd hcomp_int]
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
      let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      change ∫ p : (PastSpace 𝒴 0 × PrefixSpace 𝒳 0) × 𝒴 0, g (p.1.2, snocPast p.1.1 p.2)
          ∂((pastJointMeasure μ q i0) ⊗ₘ q i0) = _
      have hmap_g : (fun p : (PastSpace 𝒴 0 × PrefixSpace 𝒳 0) × 𝒴 0 =>
          g (p.1.2, snocPast p.1.1 p.2)) = fun p => g (zeroJointEquiv 𝒳 𝒴 p) := by
        ext p; congr 1
        refine Prod.ext rfl ?_
        ext k
        rcases Fin.eq_zero k with rfl
        have hk0 : (0 : Fin 1) = Fin.last 0 := rfl
        dsimp only
        rw [hk0, snocPast_apply_last]
        rfl
      rw [hmap_g, ← integral_map (zeroJointEquiv 𝒳 𝒴).measurable.aemeasurable
          hg_meas.aestronglyMeasurable, prefixJointMeasure_zero_eq_map_compProd μ q,
        ← prefixJointMeasure_eq_map_jointMeasure μ q n 0 (by omega),
        integral_map htrunc_meas.aemeasurable hg_meas.aestronglyMeasurable]
  | succ m =>
      have hm1 : m + 1 ≤ n := Nat.le_of_lt_succ hm
      have hmap_g : (fun p : (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) =>
          g (p.1.2, snocPast p.1.1 p.2)) = fun p => g (succJointEquiv 𝒳 𝒴 m p) := by
        ext p; congr 1
        refine Prod.ext rfl ?_
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp only [snocPast_apply_last]; exact (snocPrefix_apply_last (p.1.1, p.2)).symm
        · intro j
          simp only [snocPast_apply_castSucc]; exact (snocPrefix_apply_castSucc (p.1.1, p.2) j).symm
      rw [hmap_g, ← integral_map (succJointEquiv 𝒳 𝒴 m).measurable.aemeasurable
          hg_meas.aestronglyMeasurable, prefixJointMeasure_succ_eq_map_compProd μ q m hm1,
        ← prefixJointMeasure_eq_map_jointMeasure μ q (n - (m + 1)) (m + 1) (by omega),
        integral_map htrunc_meas.aemeasurable hg_meas.aestronglyMeasurable]

theorem integral_bellmanFutureValue_eq_integral_bellmanValue_succ
    [∀ t, StandardBorelSpace (𝒳 t)] [∀ t, Nonempty (𝒳 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {M : ℝ} (hM : 0 ≤ M) (hρ_nonneg : ∀ (i : Fin (n + 1)) x y, 0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) x y, ρ i x y ≤ M) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)]
    (q : CausalKernelSeq 𝒳 𝒴 n) [∀ i, IsMarkovKernel (q i)]
    (m : ℕ) (hm1 : m + 1 ≤ n) :
    ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
        bellmanFutureValue μ ρ s ν m
          (prefixTrunc (Nat.le_of_succ_le hm1) z.2,
            prefixTrunc (Nat.le_of_succ_le hm1) z.1)
        ∂(jointMeasure μ (causalConvolve q)) =
      ∫ p, bellmanValue μ ρ s ν (m + 1) hm1 p
        ∂(pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) := by
  have hm := Nat.le_of_succ_le hm1
  have hbW := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν (n - m) m hm rfl
  have hbV := bellman_measurable_and_bounds μ ρ hρ_meas hM hρ_nonneg hρ_le hs ν
    (n - (m + 1)) (m + 1) hm1 rfl
  have hprob_pm : IsProbabilityMeasure (prefixJointMeasure μ q m hm) :=
    isProbabilityMeasure_prefixJointMeasure μ q m hm
  have hprob_pq : IsProbabilityMeasure (pastJointMeasure μ q ⟨m + 1, Nat.lt_succ_of_le hm1⟩) :=
    instIsProbabilityMeasure_pastJointMeasure μ q _
  have hprob_l : IsProbabilityMeasure (liftJointMeasure μ q m hm1) := by
    rw [liftJointMeasure]; infer_instance
  have htrunc_meas : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      (prefixTrunc hm z.1, prefixTrunc hm z.2)) :=
    ((measurable_prefixTrunc hm).comp measurable_fst).prodMk
      ((measurable_prefixTrunc hm).comp measurable_snd)
  have hbW_swap : Measurable (fun w : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m =>
      bellmanFutureValue μ ρ s ν m w.swap) :=
    hbW.1.comp measurable_swap
  change ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
      (fun w : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m => bellmanFutureValue μ ρ s ν m w.swap)
        (prefixTrunc hm z.1, prefixTrunc hm z.2)
      ∂(jointMeasure μ (causalConvolve q)) = _
  rw [← integral_map htrunc_meas.aemeasurable hbW_swap.aestronglyMeasurable,
    prefixJointMeasure_eq_map_jointMeasure μ q (n - m) m (by omega)]
  let κX_prod : Kernel (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) (𝒳 (m + 1)) :=
    (prefixStepKernel μ m hm1).comap Prod.fst measurable_fst
  have hW_eq : (fun w : PrefixSpace 𝒳 m × PrefixSpace 𝒴 m =>
      bellmanFutureValue μ ρ s ν m w.swap) =
      fun w => ∫ xNext : 𝒳 (m + 1),
        bellmanValue μ ρ s ν (m + 1) hm1 (w.2, snocPrefix (𝒴 := 𝒳) (w.1, xNext))
        ∂(κX_prod w) := by
    ext w
    rw [bellmanFutureValue_of_lt μ ρ s ν hm1 w.swap]
    dsimp only [κX_prod]
    rw [Kernel.comap_apply]
    rfl
  rw [hW_eq]
  have hV_int : Integrable (fun u : (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) × 𝒳 (m + 1) =>
      bellmanValue μ ρ s ν (m + 1) hm1 (u.1.2, snocPrefix (𝒴 := 𝒳) (u.1.1, u.2)))
      ((prefixJointMeasure μ q m hm) ⊗ₘ κX_prod) := by
    refine Integrable.of_bound (hbV.2.2.2.2.1.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snocPrefix.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)))).aestronglyMeasurable ((n - (m + 1) + 1 : ℕ) * ((-s) * M))
      (Eventually.of_forall fun u => ?_)
    have hb := hbV.2.2.2.2.2 (u.1.2, snocPrefix (𝒴 := 𝒳) (u.1.1, u.2))
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  rw [← Measure.integral_compProd hV_int]
  have hbV_swap : Measurable (fun v : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m =>
      bellmanValue μ ρ s ν (m + 1) hm1 v.swap) :=
    hbV.2.2.2.2.1.comp measurable_swap
  change ∫ u : (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) × 𝒳 (m + 1),
      (fun v : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m =>
        bellmanValue μ ρ s ν (m + 1) hm1 v.swap) (pastPrefixSwapEquiv 𝒳 𝒴 m u)
      ∂((prefixJointMeasure μ q m hm) ⊗ₘ κX_prod) = _
  rw [← integral_map (pastPrefixSwapEquiv 𝒳 𝒴 m).measurable.aemeasurable
      hbV_swap.aestronglyMeasurable,
    liftJointMeasure_eq_map_compProd_prefixStep μ q m hm1,
    pastJointMeasure_succ μ q m hm1]
  exact (integral_map measurable_swap.aemeasurable hbV.2.2.2.2.1.aestronglyMeasurable).symm

theorem pastJointMeasure_eq_map_swap_causalPrefixPastKernel {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (q : CausalKernelSeq 𝒳 𝒴 n) [hq : ∀ i, IsMarkovKernel (q i)] (i : Fin (n + 1)) :
    pastJointMeasure μ q i =
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) ⊗ₘ
        (causalPrefixPastKernel q i)).map Prod.swap := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero =>
      rw [pastJointMeasure_zero, causalPrefixPastKernel_zero]
      let μ0 : Measure (PrefixSpace 𝒳 0) := μ.map (prefixTrunc (Nat.zero_le n))
      let y0 : PastSpace 𝒴 0 := fun k => Fin.elim0 k
      change μ0.map (fun x : PrefixSpace 𝒳 0 => (y0, x)) =
        (μ0 ⊗ₘ Kernel.const (PrefixSpace 𝒳 0) (Measure.dirac y0)).map Prod.swap
      have hm0 : Measurable (fun x : PrefixSpace 𝒳 0 => (y0, x)) :=
        (Measurable.of_eval fun k => Fin.elim0 k).prodMk measurable_id
      ext s hs
      rw [Measure.map_apply hm0 hs, Measure.map_apply measurable_swap hs,
        Measure.compProd_apply (measurable_swap hs), ← lintegral_indicator_one (hm0 hs)]
      refine lintegral_congr fun x => ?_
      rw [Kernel.const_apply, Measure.dirac_apply' _ (measurable_prodMk_left (measurable_swap hs))]
      rfl
  | succ m =>
      have hm1 : m + 1 ≤ n := Nat.le_of_lt_succ hm
      rw [pastJointMeasure_succ μ q m hm1, causalPrefixPastKernel_succ]
      rfl

end SequentialPrefixChainRule

end Papers.arxiv_1202_0895

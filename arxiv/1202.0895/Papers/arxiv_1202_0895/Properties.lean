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
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
public import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Properties of the Finite-Horizon Causal Information Rate-Distortion Function

This module formalizes Theorem 4.4 (`\label{prop1}`, Section 4.2) of Stavrou, Charalambous,
and Kourtellaris (`arXiv:1202.0895v1`):

1. Antitonicity (`causalInfoRateDistortion_antitone`) and convexity
   (`causalInfoRateDistortion_mix_le`, `convexOn_toReal_causalInfoRateDistortion`) of
   $R_{0,n}^c(D)$ with respect to the distortion threshold $D$.
2. Vanishing of $R_{0,n}^c(D)$ at and above the product-measure expected distortion
   (`causalInfoRateDistortion_eq_zero_of_ge_prodExpectedDistortion`) and antitonicity on
   $[0, D_{\max}]$ (`antitoneOn_causalInfoRateDistortion_Icc`).
3. Vanishing of $R_{0,n}^c(D)$ at and above the minimum deterministic-reproduction distortion
   (`causalInfoRateDistortion_eq_zero_of_ge_min`) and strict positivity for all $D < D_{\max}$
   (`causalInfoRateDistortion_pos_of_lt_min`) via Pinsker's inequality.
4. Non-vacuity witness on a binary source (`exists_nondegenerate_causal_rd_witness`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1202_0895

section MonotonicityAndConvexity

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- **Theorem 4.4(1)** (`\label{prop1}`, antitonicity): The finite-horizon causal information
rate-distortion function $R_{0,n}^c(D)$ is non-increasing in $D$. -/
theorem causalInfoRateDistortion_antitone {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    Antitone (causalInfoRateDistortion μ ρ) := by
  intro D₁ D₂ hD
  rw [causalInfoRateDistortion_def, causalInfoRateDistortion_def]
  refine le_iInf fun κ => le_iInf fun hκ => ?_
  rw [mem_feasibleCausalKernels_iff] at hκ
  have hκ₂ : κ ∈ feasibleCausalKernels μ ρ D₂ := by
    rw [mem_feasibleCausalKernels_iff]
    exact ⟨hκ.1, hκ.2.1, hκ.2.2.trans hD⟩
  exact iInf_le_of_le κ (iInf_le_of_le hκ₂ le_rfl)

private noncomputable def mixKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (κ₁ κ₂ : Kernel α β) : Kernel α β :=
  { toFun := fun x => (a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x
    measurable' := Measure.measurable_of_measurable_coe _ fun _s hs =>
      Measurable.add ((Kernel.measurable_coe κ₁ hs).const_mul (a : ℝ≥0∞))
        ((Kernel.measurable_coe κ₂ hs).const_mul (b : ℝ≥0∞)) }

private lemma mixKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (κ₁ κ₂ : Kernel α β) (x : α) :
    mixKernel a b κ₁ κ₂ x = (a : ℝ≥0∞) • κ₁ x + (b : ℝ≥0∞) • κ₂ x :=
  rfl

private lemma isMarkovKernel_mixKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (mixKernel a b κ₁ κ₂) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [mixKernel_apply, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact_mod_cast hab

private lemma compProd_mixKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel α β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    μ ⊗ₘ mixKernel a b κ₁ κ₂ = (a : ℝ≥0∞) • (μ ⊗ₘ κ₁) + (b : ℝ≥0∞) • (μ ⊗ₘ κ₂) := by
  have : IsMarkovKernel (mixKernel a b κ₁ κ₂) := isMarkovKernel_mixKernel hab κ₁ κ₂
  ext s hs
  rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply,
    Measure.compProd_apply hs, Measure.compProd_apply hs, smul_eq_mul, smul_eq_mul]
  have hm1 : Measurable (fun x : α => κ₁ x (Prod.mk x ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hm2 : Measurable (fun x : α => κ₂ x (Prod.mk x ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  simp_rw [mixKernel_apply, add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left (hm1.const_mul _),
    lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_snocPrefix {m : ℕ} :
    (prefixPrev (𝒳 := 𝒳) (m := m)) ∘ (snocPrefix (𝒴 := 𝒳) (m := m)) = Prod.fst := by
  ext p k
  simp only [Function.comp_apply, prefixPrev_apply, snocPrefix_apply_castSucc]

private lemma map_causalConvolveAux_prefixPrev {n m : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [hq : ∀ i, IsMarkovKernel (q i)] (hm : m + 1 ≤ n) :
    (causalConvolveAux q (m + 1) hm).map (prefixPrev (𝒳 := 𝒴)) =
      (causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
  rw [causalConvolveAux_succ,
    ← Kernel.map_comp_right _ measurable_snocPrefix measurable_prefixPrev,
    prefixPrev_comp_snocPrefix]
  have : IsMarkovKernel (q ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hq _
  rw [← Kernel.fst_eq]
  exact Kernel.fst_compProd
    ((causalConvolveAux q m (Nat.le_of_succ_le hm)).comap
      (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev)
    ((q ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
      (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) measurable_swap)

private lemma map_mixKernel_prefixPrev {n m : ℕ} (a b : ℝ≥0) (q₁ q₂ : CausalKernelSeq 𝒳 𝒴 n)
    [∀ i, IsMarkovKernel (q₁ i)] [∀ i, IsMarkovKernel (q₂ i)] (hm : m + 1 ≤ n) :
    (mixKernel a b (causalConvolveAux q₁ (m + 1) hm)
        (causalConvolveAux q₂ (m + 1) hm)).map (prefixPrev (𝒳 := 𝒴)) =
      (mixKernel a b (causalConvolveAux q₁ m (Nat.le_of_succ_le hm))
        (causalConvolveAux q₂ m (Nat.le_of_succ_le hm))).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
  ext x s hs
  rw [Kernel.map_apply' _ measurable_prefixPrev _ hs, mixKernel_apply,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Kernel.comap_apply, mixKernel_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 := congr_arg (fun κ => κ x s) (map_causalConvolveAux_prefixPrev q₁ hm)
  have h2 := congr_arg (fun κ => κ x s) (map_causalConvolveAux_prefixPrev q₂ hm)
  rw [Kernel.map_apply' _ measurable_prefixPrev _ hs, Kernel.comap_apply] at h1 h2
  rw [h1, h2]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixTrunc_le_refl_eq_id {n : ℕ} :
    prefixTrunc (𝒳 := 𝒳) (le_refl n) = id := by
  ext x i
  simp only [prefixTrunc_apply, id_eq]

omit [∀ t, MeasurableSpace (𝒳 t)] in
private lemma prefixPrev_comp_prefixTrunc {n m : ℕ} (hm : m + 1 ≤ n) :
    (prefixPrev (𝒳 := 𝒳) (m := m)) ∘ (prefixTrunc hm) =
      prefixTrunc (Nat.le_of_succ_le hm) := by
  ext x k
  simp only [Function.comp_apply, prefixPrev_apply, prefixTrunc_apply]
  rfl

omit [∀ t, MeasurableSpace (𝒴 t)] in
private lemma snocPrefix_prefixPrev_last {m : ℕ} (y : PrefixSpace 𝒴 (m + 1)) :
    snocPrefix (prefixPrev y, y (Fin.last (m + 1))) = y := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · exact snocPrefix_apply_last _
  · intro j
    rw [snocPrefix_apply_castSucc]
    dsimp only
    rw [prefixPrev_apply]

private lemma compProd_compProd_map_arrange {α β γ : Type*}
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

private lemma exists_causalChannel_jointMeasure_eq_mix
    [∀ t, StandardBorelSpace (𝒴 t)] [∀ t, Nonempty (𝒴 t)]
    {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1)
    {κ₁ κ₂ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ₁ : κ₁ ∈ CausalChannelSet 𝒳 𝒴 n) (hκ₂ : κ₂ ∈ CausalChannelSet 𝒳 𝒴 n) :
    ∃ κ ∈ CausalChannelSet 𝒳 𝒴 n,
      jointMeasure μ κ = (a : ℝ≥0∞) • jointMeasure μ κ₁ + (b : ℝ≥0∞) • jointMeasure μ κ₂ := by
  rw [mem_causalChannelSet_iff] at hκ₁ hκ₂
  rcases hκ₁ with ⟨q₁, hq₁, rfl⟩
  rcases hκ₂ with ⟨q₂, hq₂, rfl⟩
  let K : ∀ (m : ℕ), m ≤ n → Kernel (PrefixSpace 𝒳 m) (PrefixSpace 𝒴 m) :=
    fun m hm => mixKernel a b (causalConvolveAux q₁ m hm) (causalConvolveAux q₂ m hm)
  have hK_markov : ∀ (m : ℕ) (hm : m ≤ n), IsMarkovKernel (K m hm) :=
    fun m hm => isMarkovKernel_mixKernel hab _ _
  let μm : ∀ (m : ℕ), m ≤ n → Measure (PrefixSpace 𝒳 m) :=
    fun m hm => μ.map (prefixTrunc hm)
  have hμm_prob : ∀ (m : ℕ) (hm : m ≤ n), IsProbabilityMeasure (μm m hm) :=
    fun m hm => inferInstance
  let Pm : ∀ (m : ℕ), m ≤ n → Measure (PrefixSpace 𝒳 m × PrefixSpace 𝒴 m) :=
    fun m hm => μm m hm ⊗ₘ K m hm
  have hPm_prob : ∀ (m : ℕ) (hm : m ≤ n), IsProbabilityMeasure (Pm m hm) := by
    intro m hm
    have : IsProbabilityMeasure (μm m hm) := hμm_prob m hm
    have : IsMarkovKernel (K m hm) := hK_markov m hm
    infer_instance
  let U : ∀ (i : Fin (n + 1)),
      PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val →
        PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val :=
    fun i z => ((fun k : Fin i.val => z.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩), z.1)
  let V : ∀ (i : Fin (n + 1)),
      PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val → 𝒴 i.val :=
    fun i z => z.2 ⟨i.val, Nat.lt_succ_self i.val⟩
  have hU_meas : ∀ i, Measurable (U i) := by
    intro i
    exact Measurable.prodMk
      (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd)
      measurable_fst
  have hV_meas : ∀ i, Measurable (V i) :=
    fun i => (measurable_pi_apply _).comp measurable_snd
  let q : CausalKernelSeq 𝒳 𝒴 n :=
    fun i => condDistrib (V i) (U i) (Pm i.val (Nat.le_of_lt_succ i.isLt))
  have hq_markov : ∀ i, IsMarkovKernel (q i) := by
    intro i
    have : IsProbabilityMeasure (Pm i.val (Nat.le_of_lt_succ i.isLt)) :=
      hPm_prob i.val (Nat.le_of_lt_succ i.isLt)
    infer_instance
  have hPm_eq : ∀ (m : ℕ) (hm : m ≤ n),
      μm m hm ⊗ₘ causalConvolveAux q m hm = Pm m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : IsProbabilityMeasure (Pm 0 hm) := hPm_prob 0 hm
      have : IsProbabilityMeasure (μm 0 hm) := hμm_prob 0 hm
      have : IsMarkovKernel (K 0 hm) := hK_markov 0 hm
      let i0 : Fin (n + 1) := ⟨0, Nat.lt_succ_of_le hm⟩
      have hcd : (Pm 0 hm).map (U i0) ⊗ₘ q i0 =
          (Pm 0 hm).map (fun z => (U i0 z, V i0 z)) :=
        @compProd_map_condDistrib _ _ _ _ _ _ _ (Pm 0 hm)
          (inferInstance : IsFiniteMeasure (Pm 0 hm)) (U i0) (V i0) _
          (hU_meas i0).aemeasurable (hV_meas i0).aemeasurable
      let g0 : PrefixSpace 𝒳 0 → PastSpace 𝒴 0 × PrefixSpace 𝒳 0 :=
        fun x => ((fun k : Fin 0 => Fin.elim0 k), x)
      have hg0 : Measurable g0 :=
        Measurable.prodMk (Measurable.of_eval fun k => Fin.elim0 k) measurable_id
      let f0 : 𝒴 0 → PrefixSpace 𝒴 0 :=
        fun y₀ => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀
      have hf0 : Measurable f0 := by
        refine Measurable.of_eval fun k => ?_
        rcases Fin.eq_zero k with rfl
        exact measurable_id
      let φ : (PastSpace 𝒴 0 × PrefixSpace 𝒳 0) × 𝒴 0 →
          PrefixSpace 𝒳 0 × PrefixSpace 𝒴 0 :=
        fun p => (p.1.2, f0 p.2)
      have hφ : Measurable φ :=
        (measurable_snd.comp measurable_fst).prodMk (hf0.comp measurable_snd)
      have hU0 : (Pm 0 hm).map (U i0) = (μm 0 hm).map g0 := by
        have hU0_eq : U i0 = g0 ∘ Prod.fst := by
          ext z
          · exact Fin.elim0 ‹_›
          · rfl
        rw [hU0_eq, ← Measure.map_map hg0 measurable_fst]
        change Measure.map g0 (μm 0 hm ⊗ₘ K 0 hm).fst = Measure.map g0 (μm 0 hm)
        rw [Measure.fst_compProd]
      have hφ_comp : φ ∘ (Prod.map g0 id) = Prod.map id f0 := by
        ext p <;> rfl
      have hφ_UV : φ ∘ (fun z => (U i0 z, V i0 z)) = id := by
        ext z
        · rfl
        · rcases Fin.eq_zero ‹_› with rfl
          rfl
      rw [causalConvolveAux_zero, Measure.compProd_map hf0, ← hφ_comp,
        ← Measure.map_map hφ (hg0.prodMap measurable_id),
        Measure.map_prodMap_compProd_comap _ _ hg0, ← hU0, hcd,
        Measure.map_map hφ ((hU_meas i0).prodMk (hV_meas i0)), hφ_UV, Measure.map_id]
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have : IsProbabilityMeasure (Pm (m + 1) hm) := hPm_prob (m + 1) hm
      have : IsProbabilityMeasure (μm (m + 1) hm) := hμm_prob (m + 1) hm
      have : IsMarkovKernel (K (m + 1) hm) := hK_markov (m + 1) hm
      have : IsProbabilityMeasure (Pm m hm') := hPm_prob m hm'
      have : IsProbabilityMeasure (μm m hm') := hμm_prob m hm'
      have : IsMarkovKernel (K m hm') := hK_markov m hm'
      let i : Fin (n + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hcd : (Pm (m + 1) hm).map (U i) ⊗ₘ q i =
          (Pm (m + 1) hm).map (fun z => (U i z, V i z)) :=
        @compProd_map_condDistrib _ _ _ _ _ _ _ (Pm (m + 1) hm)
          (inferInstance : IsFiniteMeasure (Pm (m + 1) hm)) (U i) (V i) _
          (hU_meas i).aemeasurable (hV_meas i).aemeasurable
      have hae_prev :
          (causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev
            =ᵐ[μm (m + 1) hm]
          (K m hm').comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
        have hfst : (Pm m hm').map Prod.fst = μm m hm' := Measure.fst_compProd _ _
        have h1 : condDistrib Prod.snd Prod.fst (Pm m hm') =ᵐ[(Pm m hm').map Prod.fst]
            causalConvolveAux q m hm' :=
          condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
            measurable_fst measurable_snd (by rw [Measure.map_id', hfst]; exact (ih hm').symm)
        have h2 : condDistrib Prod.snd Prod.fst (Pm m hm') =ᵐ[(Pm m hm').map Prod.fst]
            K m hm' :=
          condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
            measurable_fst measurable_snd (by rw [Measure.map_id', hfst])
        rw [hfst] at h1 h2
        have h12 : causalConvolveAux q m hm' =ᵐ[μm m hm'] K m hm' := h1.symm.trans h2
        have hμ_prev : μm m hm' = (μm (m + 1) hm).map (prefixPrev (𝒳 := 𝒳)) := by
          dsimp only [μm]
          rw [Measure.map_map measurable_prefixPrev (measurable_prefixTrunc hm),
            prefixPrev_comp_prefixTrunc]
        rw [hμ_prev] at h12
        filter_upwards [ae_of_ae_map measurable_prefixPrev.aemeasurable h12] with x hx
        rw [Kernel.comap_apply, Kernel.comap_apply]
        exact hx
      have hcomp_prev :
          μm (m + 1) hm ⊗ₘ
              ((causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev) =
            (Pm (m + 1) hm).map (Prod.map id (prefixPrev (𝒳 := 𝒴))) := by
        rw [Measure.compProd_congr hae_prev, ← map_mixKernel_prefixPrev a b q₁ q₂ hm,
          Measure.compProd_map measurable_prefixPrev]
      have hUi : (Pm (m + 1) hm).map (U i) =
          (μm (m + 1) hm ⊗ₘ
            ((causalConvolveAux q m hm').comap (prefixPrev (𝒳 := 𝒳))
              measurable_prefixPrev)).map Prod.swap := by
        have hUi_eq : U i = Prod.swap ∘ Prod.map id (prefixPrev (𝒳 := 𝒴)) := by
          ext z
          · simp only [Function.comp_apply, Prod.fst_swap, Prod.map_snd, prefixPrev_apply]
            rfl
          · rfl
        rw [hUi_eq, ← Measure.map_map measurable_swap
          (measurable_id.prodMap measurable_prefixPrev), ← hcomp_prev]
      let ψ : (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) →
          PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 (m + 1) :=
        fun p => (p.1.2, snocPrefix (𝒴 := 𝒴) (p.1.1, p.2))
      have hψ : Measurable ψ :=
        (measurable_snd.comp measurable_fst).prodMk
          (measurable_snocPrefix.comp
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      let σ : PrefixSpace 𝒳 (m + 1) × (PrefixSpace 𝒴 m × 𝒴 (m + 1)) →
          (PastSpace 𝒴 (m + 1) × PrefixSpace 𝒳 (m + 1)) × 𝒴 (m + 1) :=
        fun p => ((p.2.1, p.1), p.2.2)
      have hσ : Measurable σ := by fun_prop
      have hψ_comp : ψ ∘ σ = Prod.map id (snocPrefix (𝒴 := 𝒴)) := by
        ext p <;> rfl
      have hψ_UV : ψ ∘ (fun z => (U i z, V i z)) = id := by
        ext z
        · rfl
        · simp only [Function.comp_apply]
          dsimp only [ψ, U, V, i]
          have hprev_eq : (fun k : Fin (m + 1) => z.2 ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
              prefixPrev z.2 := by ext k; rw [prefixPrev_apply]; rfl
          rw [hprev_eq]
          exact congr_fun (snocPrefix_prefixPrev_last z.2) ‹_›
      have hswap_eq :
          (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) = Prod.swap :=
        rfl
      rw [causalConvolveAux_succ, Measure.compProd_map measurable_snocPrefix, ← hψ_comp,
        ← Measure.map_map hψ hσ]
      dsimp only [σ]
      simp_rw [hswap_eq]
      rw [compProd_compProd_map_arrange, ← hUi, hcd,
        Measure.map_map hψ ((hU_meas i).prodMk (hV_meas i)), hψ_UV, Measure.map_id]
  refine ⟨causalConvolve q, causalConvolve_mem_causalChannelSet q, ?_⟩
  have hn := hPm_eq n (le_refl n)
  have hμn : μm n (le_refl n) = μ := by
    dsimp only [μm]
    rw [prefixTrunc_le_refl_eq_id, Measure.map_id]
  rw [causalConvolve_def, jointMeasure_def, jointMeasure_def, jointMeasure_def,
    ← hμn, hn]
  dsimp only [Pm, K]
  rw [hμn, compProd_mixKernel μ hab, causalConvolve_def, causalConvolve_def]

private lemma marginalMeasure_eq_mix {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] {a b : ℝ≥0}
    {κ₁ κ₂ κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel κ]
    (hmix : jointMeasure μ κ = (a : ℝ≥0∞) • jointMeasure μ κ₁ + (b : ℝ≥0∞) • jointMeasure μ κ₂) :
    marginalMeasure μ κ =
      (a : ℝ≥0∞) • marginalMeasure μ κ₁ + (b : ℝ≥0∞) • marginalMeasure μ κ₂ := by
  rw [← jointMeasure_snd μ κ, ← jointMeasure_snd μ κ₁, ← jointMeasure_snd μ κ₂, hmix]
  ext s hs
  simp only [Measure.snd_apply hs, add_apply, smul_apply]

private lemma productMeasure_eq_mix {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    [IsProbabilityMeasure μ] {a b : ℝ≥0}
    {κ₁ κ₂ κ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel κ]
    (hmix : jointMeasure μ κ = (a : ℝ≥0∞) • jointMeasure μ κ₁ + (b : ℝ≥0∞) • jointMeasure μ κ₂) :
    productMeasure μ κ =
      (a : ℝ≥0∞) • productMeasure μ κ₁ + (b : ℝ≥0∞) • productMeasure μ κ₂ := by
  have h1 : IsProbabilityMeasure (marginalMeasure μ κ₁) := by
    rw [marginalMeasure_def]; infer_instance
  have h2 : IsProbabilityMeasure (marginalMeasure μ κ₂) := by
    rw [marginalMeasure_def]; infer_instance
  have h12 : IsFiniteMeasure
      ((a : ℝ≥0∞) • marginalMeasure μ κ₁ + (b : ℝ≥0∞) • marginalMeasure μ κ₂) :=
    ⟨by rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]; simp⟩
  rw [productMeasure_def, productMeasure_def, productMeasure_def, marginalMeasure_eq_mix μ hmix]
  ext st hst
  rw [Measure.prod_apply hst, add_apply, smul_apply, smul_apply,
    Measure.prod_apply hst, Measure.prod_apply hst, smul_eq_mul, smul_eq_mul]
  have hm1 : Measurable (fun x : PrefixSpace 𝒳 n =>
      marginalMeasure μ κ₁ (Prod.mk x ⁻¹' st)) :=
    measurable_measure_prodMk_left hst
  have hm2 : Measurable (fun x : PrefixSpace 𝒳 n =>
      marginalMeasure μ κ₂ (Prod.mk x ⁻¹' st)) :=
    measurable_measure_prodMk_left hst
  simp_rw [add_apply, smul_apply, smul_eq_mul]
  rw [lintegral_add_left (hm1.const_mul _),
    lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]

/-- **Theorem 4.4(1)** (`\label{prop1}`, convex combination bound): On standard Borel
reproduction spaces, $R_{0,n}^c(D)$ satisfies the convex-combination inequality in
$\mathbb{R}_{\ge 0}\infty$. -/
theorem causalInfoRateDistortion_mix_le [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒴 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) {D₁ D₂ : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    {κ₁ κ₂ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)}
    (hκ₁ : κ₁ ∈ feasibleCausalKernels μ ρ D₁) (hκ₂ : κ₂ ∈ feasibleCausalKernels μ ρ D₂) :
    causalInfoRateDistortion μ ρ ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₁ +
        (b : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₂ := by
  have hpoint : ∀ (η₁ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)),
      η₁ ∈ feasibleCausalKernels μ ρ D₁ →
      ∀ (η₂ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)),
      η₂ ∈ feasibleCausalKernels μ ρ D₂ →
      causalInfoRateDistortion μ ρ ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
        (a : ℝ≥0∞) * (causalMutualInfo μ η₁ / (n + 1 : ℝ≥0∞)) +
          (b : ℝ≥0∞) * (causalMutualInfo μ η₂ / (n + 1 : ℝ≥0∞)) := by
    intro η₁ hη₁ η₂ hη₂
    rw [mem_feasibleCausalKernels_iff] at hη₁ hη₂
    have hη₁_m : IsMarkovKernel η₁ := isMarkovKernel_of_mem_causalChannelSet hη₁.1
    have hη₂_m : IsMarkovKernel η₂ := isMarkovKernel_of_mem_causalChannelSet hη₂.1
    rcases exists_causalChannel_jointMeasure_eq_mix μ hab hη₁.1 hη₂.1 with ⟨κ, hκ_chan, hmix⟩
    have hκ_m : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ_chan
    have hprod_mix := productMeasure_eq_mix μ hmix
    have hint_smul1 : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        avgDistortion ρ z.1 z.2) ((a : ℝ≥0∞) • jointMeasure μ η₁) :=
      hη₁.2.1.smul_measure ENNReal.coe_ne_top
    have hint_smul2 : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        avgDistortion ρ z.1 z.2) ((b : ℝ≥0∞) • jointMeasure μ η₂) :=
      hη₂.2.1.smul_measure ENNReal.coe_ne_top
    have hint_mix : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        avgDistortion ρ z.1 z.2) (jointMeasure μ κ) := by
      rw [hmix]
      exact hint_smul1.add_measure hint_smul2
    have hexp_mix : expectedDistortion μ κ ρ ≤ (a : ℝ) * D₁ + (b : ℝ) * D₂ := by
      rw [expectedDistortion_def, hmix, integral_add_measure hint_smul1 hint_smul2,
        integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal,
        ENNReal.coe_toReal, ← expectedDistortion_def, ← expectedDistortion_def]
      exact add_le_add (mul_le_mul_of_nonneg_left hη₁.2.2 a.coe_nonneg)
        (mul_le_mul_of_nonneg_left hη₂.2.2 b.coe_nonneg)
    have hκ_feas : κ ∈ feasibleCausalKernels μ ρ ((a : ℝ) * D₁ + (b : ℝ) * D₂) := by
      rw [mem_feasibleCausalKernels_iff]
      exact ⟨hκ_chan, hint_mix, hexp_mix⟩
    have hm1 : IsProbabilityMeasure (marginalMeasure μ η₁) := by
      rw [marginalMeasure_def]; infer_instance
    have hm2 : IsProbabilityMeasure (marginalMeasure μ η₂) := by
      rw [marginalMeasure_def]; infer_instance
    have : IsFiniteMeasure (jointMeasure μ η₁) := by rw [jointMeasure_def]; infer_instance
    have : IsFiniteMeasure (jointMeasure μ η₂) := by rw [jointMeasure_def]; infer_instance
    have : IsFiniteMeasure (productMeasure μ η₁) := by rw [productMeasure_def]; infer_instance
    have : IsFiniteMeasure (productMeasure μ η₂) := by rw [productMeasure_def]; infer_instance
    have hkl : causalMutualInfo μ κ ≤
        (a : ℝ≥0∞) * causalMutualInfo μ η₁ + (b : ℝ≥0∞) * causalMutualInfo μ η₂ := by
      rw [causalMutualInfo_def, causalMutualInfo_def, causalMutualInfo_def, hmix, hprod_mix]
      exact InformationTheory.klDiv_smul_add_smul_le_add hab
    calc
      causalInfoRateDistortion μ ρ ((a : ℝ) * D₁ + (b : ℝ) * D₂)
        ≤ causalMutualInfo μ κ / (n + 1 : ℝ≥0∞) := by
          rw [causalInfoRateDistortion_def]
          exact iInf_le_of_le κ (iInf_le_of_le hκ_feas le_rfl)
      _ ≤ ((a : ℝ≥0∞) * causalMutualInfo μ η₁ + (b : ℝ≥0∞) * causalMutualInfo μ η₂) /
            (n + 1 : ℝ≥0∞) :=
          ENNReal.div_le_div_right hkl _
      _ = (a : ℝ≥0∞) * (causalMutualInfo μ η₁ / (n + 1 : ℝ≥0∞)) +
            (b : ℝ≥0∞) * (causalMutualInfo μ η₂ / (n + 1 : ℝ≥0∞)) := by
          rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
  have hstep1 : ∀ (η₁ : ProbabilityTheory.Kernel (PrefixSpace 𝒳 n) (PrefixSpace 𝒴 n)),
      η₁ ∈ feasibleCausalKernels μ ρ D₁ →
      causalInfoRateDistortion μ ρ ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
        (a : ℝ≥0∞) * (causalMutualInfo μ η₁ / (n + 1 : ℝ≥0∞)) +
          (b : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₂ := by
    intro η₁ hη₁
    by_cases hb : b = 0
    · subst hb
      simpa using hpoint η₁ hη₁ κ₂ hκ₂
    · have hb_inf : (b : ℝ≥0∞) = ∞ → (⨅ η₂ ∈ feasibleCausalKernels μ ρ D₂,
          causalMutualInfo μ η₂ / (n + 1 : ℝ≥0∞)) = 0 →
          ∃ η₂, (⨅ (_ : η₂ ∈ feasibleCausalKernels μ ρ D₂),
            causalMutualInfo μ η₂ / (n + 1 : ℝ≥0∞)) = 0 :=
        fun h => absurd h ENNReal.coe_ne_top
      conv_rhs => rw [causalInfoRateDistortion_def]
      rw [ENNReal.mul_iInf hb_inf, ENNReal.add_iInf]
      refine le_iInf fun η₂ => ?_
      by_cases hη₂ : η₂ ∈ feasibleCausalKernels μ ρ D₂
      · rw [iInf_pos hη₂]
        exact hpoint η₁ hη₁ η₂ hη₂
      · rw [iInf_neg hη₂, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb), add_top]
        exact le_top
  by_cases ha : a = 0
  · subst ha
    simpa using hstep1 κ₁ hκ₁
  · have ha_inf : (a : ℝ≥0∞) = ∞ → (⨅ η₁ ∈ feasibleCausalKernels μ ρ D₁,
        causalMutualInfo μ η₁ / (n + 1 : ℝ≥0∞)) = 0 →
        ∃ η₁, (⨅ (_ : η₁ ∈ feasibleCausalKernels μ ρ D₁),
          causalMutualInfo μ η₁ / (n + 1 : ℝ≥0∞)) = 0 :=
      fun h => absurd h ENNReal.coe_ne_top
    conv_rhs => rw [causalInfoRateDistortion_def]
    rw [ENNReal.mul_iInf ha_inf, ENNReal.iInf_add]
    refine le_iInf fun η₁ => ?_
    by_cases hη₁ : η₁ ∈ feasibleCausalKernels μ ρ D₁
    · rw [iInf_pos hη₁]
      exact hstep1 η₁ hη₁
    · rw [iInf_neg hη₁, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha), top_add]
      exact le_top

/-- **Theorem 4.4(1)** (`\label{prop1}`, convexity): On standard Borel reproduction spaces,
$D \mapsto R_{0,n}^c(D)$ is convex on its effective domain. -/
theorem convexOn_toReal_causalInfoRateDistortion [∀ t, StandardBorelSpace (𝒴 t)]
    [∀ t, Nonempty (𝒴 t)] {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    ConvexOn ℝ
      {D : ℝ | (feasibleCausalKernels μ ρ D).Nonempty ∧ causalInfoRateDistortion μ ρ D ≠ ∞}
      (fun D => (causalInfoRateDistortion μ ρ D).toReal) := by
  refine ⟨?_, ?_⟩
  · intro D₁ hD₁ D₂ hD₂ x y hx hy hxy
    rcases hD₁ with ⟨⟨κ₁, hκ₁⟩, hfin₁⟩
    rcases hD₂ with ⟨⟨κ₂, hκ₂⟩, hfin₂⟩
    let a : ℝ≥0 := ⟨x, hx⟩
    let b : ℝ≥0 := ⟨y, hy⟩
    have hab : a + b = 1 := NNReal.eq hxy
    have hmix_le := causalInfoRateDistortion_mix_le μ ρ hab hκ₁ hκ₂
    have hfin_mix : causalInfoRateDistortion μ ρ (x * D₁ + y * D₂) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ hmix_le
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁,
          ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂⟩
    have hfeas_mix : (feasibleCausalKernels μ ρ (x * D₁ + y * D₂)).Nonempty := by
      rw [mem_feasibleCausalKernels_iff] at hκ₁ hκ₂
      have hκ₁_m := isMarkovKernel_of_mem_causalChannelSet hκ₁.1
      have hκ₂_m := isMarkovKernel_of_mem_causalChannelSet hκ₂.1
      rcases exists_causalChannel_jointMeasure_eq_mix μ hab hκ₁.1 hκ₂.1 with ⟨κ, hκ_chan, hmix⟩
      have hκ_m := isMarkovKernel_of_mem_causalChannelSet hκ_chan
      have hint_smul1 := hκ₁.2.1.smul_measure (c := (a : ℝ≥0∞)) ENNReal.coe_ne_top
      have hint_smul2 := hκ₂.2.1.smul_measure (c := (b : ℝ≥0∞)) ENNReal.coe_ne_top
      refine ⟨κ, ?_⟩
      rw [mem_feasibleCausalKernels_iff]
      refine ⟨hκ_chan, ?_, ?_⟩
      · rw [hmix]
        exact hint_smul1.add_measure hint_smul2
      · rw [expectedDistortion_def, hmix, integral_add_measure hint_smul1 hint_smul2,
          integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal,
          ENNReal.coe_toReal, ← expectedDistortion_def, ← expectedDistortion_def]
        exact add_le_add (mul_le_mul_of_nonneg_left hκ₁.2.2 hx)
          (mul_le_mul_of_nonneg_left hκ₂.2.2 hy)
    exact ⟨hfeas_mix, hfin_mix⟩
  · intro D₁ hD₁ D₂ hD₂ x y hx hy hxy
    rcases hD₁ with ⟨⟨κ₁, hκ₁⟩, hfin₁⟩
    rcases hD₂ with ⟨⟨κ₂, hκ₂⟩, hfin₂⟩
    let a : ℝ≥0 := ⟨x, hx⟩
    let b : ℝ≥0 := ⟨y, hy⟩
    have hab : a + b = 1 := NNReal.eq hxy
    have hmix_le := causalInfoRateDistortion_mix_le μ ρ hab hκ₁ hκ₂
    have hrhs_fin : (a : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₁ +
        (b : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₂ ≠ ∞ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁,
          ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂⟩
    calc
      (causalInfoRateDistortion μ ρ (x * D₁ + y * D₂)).toReal
        ≤ ((a : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₁ +
            (b : ℝ≥0∞) * causalInfoRateDistortion μ ρ D₂).toReal :=
          ENNReal.toReal_mono hrhs_fin hmix_le
      _ = x * (causalInfoRateDistortion μ ρ D₁).toReal +
            y * (causalInfoRateDistortion μ ρ D₂).toReal := by
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁)
            (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂),
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.coe_toReal, ENNReal.coe_toReal]
          rfl

end MonotonicityAndConvexity

section ProductDistortionThreshold

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i) x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.sum_apply, integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    congr 1
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- Constant causal kernel sequence $q_i(dy_i; y^{i-1}, x^i) = \nu_i(dy_i)$ independent of
past outputs and source symbols. -/
noncomputable def constCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) : CausalKernelSeq 𝒳 𝒴 n :=
  fun i => ProbabilityTheory.Kernel.const _ (ν i)

theorem constCausalKernelSeq_def {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) :
    constCausalKernelSeq (𝒳 := 𝒳) ν = fun i => ProbabilityTheory.Kernel.const _ (ν i) := by
  unfold constCausalKernelSeq; rfl

@[simp]
theorem constCausalKernelSeq_apply {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) (i : Fin (n + 1)) :
    constCausalKernelSeq (𝒳 := 𝒳) ν i = ProbabilityTheory.Kernel.const _ (ν i) := by
  unfold constCausalKernelSeq; rfl

instance instIsMarkovKernel_constCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin (n + 1)) :
    IsMarkovKernel (constCausalKernelSeq (𝒳 := 𝒳) ν i) := by
  rw [constCausalKernelSeq_apply]; infer_instance

private lemma compProd_const_right {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel α β) [IsSFiniteKernel κ] (η : Measure γ) [IsProbabilityMeasure η] (x : α) :
    (κ ⊗ₖ Kernel.const (α × β) η) x = (κ x).prod η := by
  ext st hst
  rw [Kernel.compProd_apply hst, Measure.prod_apply hst]
  simp only [Kernel.const_apply]

private lemma causalConvolveAux_constCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)]
    (m : ℕ) (hm : m ≤ n) :
    causalConvolveAux (constCausalKernelSeq (𝒳 := 𝒳) ν) m hm =
      ProbabilityTheory.Kernel.const _
        (Measure.pi (fun k : Fin (m + 1) =>
          ν ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hm)⟩)) := by
  induction m with
  | zero =>
    ext x : 1
    rw [causalConvolveAux_zero, Kernel.const_apply]
    let f0 : 𝒴 0 → PrefixSpace 𝒴 0 :=
      fun y₀ => fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀
    have hf0 : Measurable f0 := by
      refine Measurable.of_eval fun k => ?_
      rcases Fin.eq_zero k with rfl
      exact measurable_id
    rw [Kernel.map_apply _ hf0, Kernel.comap_apply, constCausalKernelSeq_apply,
      Kernel.const_apply]
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hf0 (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
    have hpre : f0 ⁻¹' (Set.univ.pi s) = s ⟨0, Nat.zero_lt_succ 0⟩ := by
      ext y₀
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      refine ⟨fun h => ?_, fun hy k => ?_⟩
      · exact h ⟨0, Nat.zero_lt_succ 0⟩
      · rcases Fin.eq_zero k with rfl
        exact hy
    rw [hpre]
    rfl
  | succ m ih =>
    ext x : 1
    have hlast_eq :
        (constCausalKernelSeq (𝒳 := 𝒳) ν ⟨m + 1, Nat.lt_succ_of_le hm⟩).comap
          (fun p : PrefixSpace 𝒳 (m + 1) × PrefixSpace 𝒴 m => (p.2, p.1)) measurable_swap =
        Kernel.const _ (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
      ext p : 1
      rw [Kernel.comap_apply, constCausalKernelSeq_apply, Kernel.const_apply, Kernel.const_apply]
    rw [causalConvolveAux_succ, Kernel.map_apply _ measurable_snocPrefix, hlast_eq,
      compProd_const_right _ (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩),
      Kernel.comap_apply, ih (Nat.le_of_succ_le hm), Kernel.const_apply, Kernel.const_apply]
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply measurable_snocPrefix (MeasurableSet.univ_pi hs)]
    have hpre :
        snocPrefix (𝒴 := 𝒴) (m := m) ⁻¹' (Set.univ.pi s) =
          (Set.univ.pi (fun k : Fin (m + 1) => s k.castSucc)) ×ˢ s (Fin.last (m + 1)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      refine ⟨fun h => ⟨fun k => ?_, ?_⟩, fun ⟨h1, h2⟩ k => ?_⟩
      · have hk := h k.castSucc
        rwa [snocPrefix_apply_castSucc] at hk
      · have hl := h (Fin.last (m + 1))
        rwa [snocPrefix_apply_last] at hl
      · refine Fin.lastCases ?_ ?_ k
        · rwa [snocPrefix_apply_last]
        · intro j
          rw [snocPrefix_apply_castSucc]
          exact h1 j
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have hfin :
        (∏ i : Fin (m + 1), (ν ⟨i.castSucc.val,
            Nat.lt_of_lt_of_le i.castSucc.isLt (Nat.succ_le_succ hm)⟩) (s i.castSucc)) *
          (ν ⟨m + 1, Nat.lt_succ_of_le hm⟩) (s (Fin.last (m + 1))) =
        ∏ i : Fin (m + 2),
          (ν ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩) (s i) :=
      (Fin.prod_univ_castSucc (fun i : Fin (m + 2) =>
        (ν ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩) (s i))).symm
    exact hfin

theorem causalConvolve_constCausalKernelSeq {n : ℕ}
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)] :
    causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν) =
      ProbabilityTheory.Kernel.const _ (Measure.pi ν) := by
  rw [causalConvolve_def, causalConvolveAux_constCausalKernelSeq]

theorem marginalMeasure_causalConvolve_constCausalKernelSeq {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)] :
    marginalMeasure μ (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν)) = Measure.pi ν := by
  rw [marginalMeasure_def, causalConvolve_constCausalKernelSeq]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [Kernel.const_apply, lintegral_const, measure_univ, mul_one]

theorem jointMeasure_causalConvolve_constCausalKernelSeq {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)] :
    jointMeasure μ (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν)) =
      productMeasure μ (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν)) := by
  rw [jointMeasure_def, productMeasure_def, marginalMeasure_causalConvolve_constCausalKernelSeq,
    causalConvolve_constCausalKernelSeq]
  ext st hst
  rw [Measure.compProd_apply hst, Measure.prod_apply hst]
  simp only [Kernel.const_apply]

theorem causalMutualInfo_causalConvolve_constCausalKernelSeq {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)] :
    causalMutualInfo μ (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν)) = 0 := by
  rw [causalMutualInfo_def, jointMeasure_causalConvolve_constCausalKernelSeq]
  have : IsFiniteMeasure
      (productMeasure μ (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν))) := by
    rw [productMeasure_def, marginalMeasure_causalConvolve_constCausalKernelSeq]
    infer_instance
  exact InformationTheory.klDiv_self _

/-- Expected normalized distortion under the independent product measure
$\mu_{0,n} \times \pi_{0,n}$ induced by a constant causal kernel sequence. -/
noncomputable def prodExpectedDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) (ρ : DistortionSeq 𝒳 𝒴 n) : ℝ :=
  (∑ i : Fin (n + 1),
    ∫ z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val, ρ i z.1 z.2
      ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((marginalMeasure μ (causalConvolve (constCausalKernelSeq ν))).map
          (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) / (n + 1 : ℝ)

theorem prodExpectedDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) (ρ : DistortionSeq 𝒳 𝒴 n) :
    prodExpectedDistortion μ ν ρ =
      (∑ i : Fin (n + 1),
        ∫ z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val, ρ i z.1 z.2
          ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
            ((marginalMeasure μ (causalConvolve (constCausalKernelSeq ν))).map
              (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) / (n + 1 : ℝ) := by
  unfold prodExpectedDistortion
  rfl

private lemma prod_map_prefixTrunc {n m : ℕ} (hm : m ≤ n)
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

private lemma expectedDistortion_causalConvolve_constCausalKernelSeq {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((marginalMeasure μ (causalConvolve (constCausalKernelSeq ν))).map
          (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) :
    Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2)
      (jointMeasure μ (causalConvolve (constCausalKernelSeq ν))) ∧
    expectedDistortion μ (causalConvolve (constCausalKernelSeq ν)) ρ =
      prodExpectedDistortion μ ν ρ := by
  let η : Measure (PrefixSpace 𝒴 n) :=
    marginalMeasure μ (causalConvolve (constCausalKernelSeq ν))
  have hη_prob : IsProbabilityMeasure η := by
    dsimp only [η]
    rw [marginalMeasure_causalConvolve_constCausalKernelSeq]
    infer_instance
  have hjoint : jointMeasure μ (causalConvolve (constCausalKernelSeq ν)) = μ.prod η := by
    rw [jointMeasure_causalConvolve_constCausalKernelSeq, productMeasure_def]
  have hstep_int : ∀ i : Fin (n + 1),
      Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2))
        (jointMeasure μ (causalConvolve (constCausalKernelSeq ν))) := by
    intro i
    rw [hjoint]
    have hmap := prod_map_prefixTrunc (Nat.le_of_lt_succ i.isLt) μ η
    have hi := hρ i
    change Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val => ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        (η.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) at hi
    rw [← hmap] at hi
    exact hi.comp_measurable
      ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMap
        (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)))
  have htot_int : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      totalDistortion ρ z.1 z.2)
      (jointMeasure μ (causalConvolve (constCausalKernelSeq ν))) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => totalDistortion ρ z.1 z.2) =
        ∑ i : Fin (n + 1), fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) := by
      ext z
      rw [totalDistortion_def, Finset.sum_apply]
    rw [hfn]
    exact integrable_finset_sum' Finset.univ fun i _ => hstep_int i
  have havg_int : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      avgDistortion ρ z.1 z.2)
      (jointMeasure μ (causalConvolve (constCausalKernelSeq ν))) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => totalDistortion ρ z.1 z.2 / (n + 1 : ℝ) := by
      ext z
      rw [avgDistortion_def]
    rw [hfn]
    exact htot_int.div_const (n + 1 : ℝ)
  refine ⟨havg_int, ?_⟩
  rw [expectedDistortion_def, prodExpectedDistortion_def]
  have havg_eq :
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2
        ∂(jointMeasure μ (causalConvolve (constCausalKernelSeq ν)))) =
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, totalDistortion ρ z.1 z.2
        ∂(jointMeasure μ (causalConvolve (constCausalKernelSeq ν)))) / (n + 1 : ℝ) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => totalDistortion ρ z.1 z.2 / (n + 1 : ℝ) := by
      ext z
      rw [avgDistortion_def]
    rw [hfn, integral_div]
  rw [havg_eq]
  congr 1
  have htot_eq :
      (∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, totalDistortion ρ z.1 z.2
        ∂(jointMeasure μ (causalConvolve (constCausalKernelSeq ν)))) =
      ∑ i : Fin (n + 1),
        ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n,
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)
          ∂(jointMeasure μ (causalConvolve (constCausalKernelSeq ν))) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => totalDistortion ρ z.1 z.2) =
        ∑ i : Fin (n + 1), fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
          ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2) := by
      ext z
      rw [totalDistortion_def, Finset.sum_apply]
    rw [hfn, integral_finset_sum' Finset.univ fun i _ => hstep_int i]
  rw [htot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod_eq := prod_map_prefixTrunc (Nat.le_of_lt_succ i.isLt) μ η
  dsimp only [η] at hprod_eq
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

/-- **Theorem 4.4(2a)** (`\label{prop1}`, vanishing above product-measure distortion): If each
per-step distortion is integrable under the product marginal induced by step marginals $\nu_i$,
then $R_{0,n}^c(D) = 0$ for every $D \ge \frac{1}{n+1} \sum_{i=0}^n \mathbb{E}_{\pi_i}[\rho_i]$.
-/
theorem causalInfoRateDistortion_eq_zero_of_ge_prodExpectedDistortion {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ : ∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((marginalMeasure μ (causalConvolve (constCausalKernelSeq ν))).map
          (prefixTrunc (Nat.le_of_lt_succ i.isLt)))))
    {D : ℝ} (hD : prodExpectedDistortion μ ν ρ ≤ D) :
    causalInfoRateDistortion μ ρ D = 0 := by
  rcases expectedDistortion_causalConvolve_constCausalKernelSeq μ ν ρ hρ with ⟨hint, hexp⟩
  have hfeas : causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) ν) ∈
      feasibleCausalKernels μ ρ D := by
    rw [mem_feasibleCausalKernels_iff]
    exact ⟨causalConvolve_mem_causalChannelSet _, hint, hexp.le.trans hD⟩
  rw [← nonpos_iff_eq_zero, causalInfoRateDistortion_def]
  calc
    (⨅ κ ∈ feasibleCausalKernels μ ρ D, causalMutualInfo μ κ / (n + 1 : ℝ≥0∞))
      ≤ causalMutualInfo μ (causalConvolve (constCausalKernelSeq ν)) / (n + 1 : ℝ≥0∞) :=
        iInf_le_of_le (causalConvolve (constCausalKernelSeq ν)) (iInf_le_of_le hfeas le_rfl)
    _ = 0 := by
        rw [causalMutualInfo_causalConvolve_constCausalKernelSeq, ENNReal.zero_div]

/-- **Theorem 4.4(2b)** (`\label{prop1}`, antitonicity on $[0, D_{\max}]$): The finite-horizon
causal information rate-distortion function $R_{0,n}^c(D)$ is non-increasing on
$[0, D_{\max}]$. -/
theorem antitoneOn_causalInfoRateDistortion_Icc {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) (ν : ∀ i : Fin (n + 1), Measure (𝒴 i.val))
    (ρ : DistortionSeq 𝒳 𝒴 n) :
    AntitoneOn (causalInfoRateDistortion μ ρ) (Set.Icc 0 (prodExpectedDistortion μ ν ρ)) :=
  (causalInfoRateDistortion_antitone μ ρ).antitoneOn _

end ProductDistortionThreshold

section DeterministicDistortionThreshold

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- Deterministic causal kernel sequence concentrating at $y_i^*$ at each step $i$. -/
noncomputable def diracCausalKernelSeq {n : ℕ}
    (yStar : PrefixSpace 𝒴 n) : CausalKernelSeq 𝒳 𝒴 n :=
  fun i => ProbabilityTheory.Kernel.const _ (Measure.dirac (yStar i))

theorem diracCausalKernelSeq_def {n : ℕ}
    (yStar : PrefixSpace 𝒴 n) :
    diracCausalKernelSeq (𝒳 := 𝒳) yStar =
      fun i => ProbabilityTheory.Kernel.const _ (Measure.dirac (yStar i)) := by
  unfold diracCausalKernelSeq
  rfl

@[simp]
theorem diracCausalKernelSeq_apply {n : ℕ}
    (yStar : PrefixSpace 𝒴 n) (i : Fin (n + 1)) :
    diracCausalKernelSeq (𝒳 := 𝒳) yStar i =
      ProbabilityTheory.Kernel.const _ (Measure.dirac (yStar i)) := by
  unfold diracCausalKernelSeq
  rfl

omit [∀ t, MeasurableSpace (𝒴 t)] in
/-- Expected normalized distortion achieved by a deterministic reproduction sequence
$y^n \in \mathcal{Y}_{0,n}$. -/
noncomputable def detExpectedDistortion {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (yStar : PrefixSpace 𝒴 n) : ℝ :=
  (∑ i : Fin (n + 1),
    ∫ x : PrefixSpace 𝒳 i.val, ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar)
      ∂(μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) / (n + 1 : ℝ)

omit [∀ t, MeasurableSpace (𝒴 t)] in
theorem detExpectedDistortion_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (yStar : PrefixSpace 𝒴 n) :
    detExpectedDistortion μ ρ yStar =
      (∑ i : Fin (n + 1),
        ∫ x : PrefixSpace 𝒳 i.val, ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar)
          ∂(μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) / (n + 1 : ℝ) := by
  unfold detExpectedDistortion
  rfl

private lemma pi_dirac_eq_dirac {n : ℕ} (yStar : PrefixSpace 𝒴 n) :
    Measure.pi (fun i : Fin (n + 1) => Measure.dirac (yStar i)) = Measure.dirac yStar := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hy : yStar ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hy i trivial), Pi.one_apply]
  · rw [Set.indicator_of_notMem hy]
    simp only [Set.mem_univ_pi, not_forall] at hy
    rcases hy with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

private lemma prodExpectedDistortion_dirac_eq_detExpectedDistortion {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (yStar : PrefixSpace 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ : ∀ i : Fin (n + 1),
      Integrable (fun x : PrefixSpace 𝒳 i.val =>
        ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar))
        (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) :
    (∀ i : Fin (n + 1), Integrable (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val =>
      ρ i z.1 z.2)
      ((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))).prod
        ((marginalMeasure μ
          (causalConvolve (constCausalKernelSeq (fun i => Measure.dirac (yStar i))))).map
            (prefixTrunc (Nat.le_of_lt_succ i.isLt))))) ∧
    prodExpectedDistortion μ (fun i => Measure.dirac (yStar i)) ρ =
      detExpectedDistortion μ ρ yStar := by
  have hmarg :
      marginalMeasure μ
        (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) (fun i => Measure.dirac (yStar i)))) =
      Measure.dirac yStar := by
    rw [marginalMeasure_causalConvolve_constCausalKernelSeq, pi_dirac_eq_dirac]
  have hmarg_trunc : ∀ i : Fin (n + 1),
      (marginalMeasure μ
        (causalConvolve (constCausalKernelSeq (𝒳 := 𝒳) (fun i => Measure.dirac (yStar i))))).map
          (prefixTrunc (Nat.le_of_lt_succ i.isLt)) =
      Measure.dirac (prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar) := by
    intro i
    rw [hmarg, Measure.map_dirac' (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)) yStar]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hmarg_trunc i, Measure.prod_dirac]
    have hmap_meas : Measurable (fun x : PrefixSpace 𝒳 i.val =>
        (x, prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar)) :=
      measurable_id.prodMk measurable_const
    change Integrable (Function.uncurry (ρ i))
      (Measure.map (fun x : PrefixSpace 𝒳 i.val =>
        (x, prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar))
        (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))
    rw [integrable_map_measure (hρ_meas i).aestronglyMeasurable hmap_meas.aemeasurable]
    exact hρ i
  · rw [prodExpectedDistortion_def, detExpectedDistortion_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmap_meas : Measurable (fun x : PrefixSpace 𝒳 i.val =>
        (x, prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar)) :=
      measurable_id.prodMk measurable_const
    have huncurry :
        (fun z : PrefixSpace 𝒳 i.val × PrefixSpace 𝒴 i.val => ρ i z.1 z.2) =
          Function.uncurry (ρ i) := rfl
    rw [hmarg_trunc i, Measure.prod_dirac, huncurry,
      integral_map hmap_meas.aemeasurable (hρ_meas i).aestronglyMeasurable]
    rfl

/-- **Theorem 4.4(3)** (`\label{prop1}`, vanishing above deterministic minimum): If a
deterministic sequence $y^*$ achieves $D_{\max} = \frac{1}{n+1} \sum_{i=0}^n
\int \rho_i(x^i, y^{*i}) \mu_{0,i}(dx^i)$ and $D \ge D_{\max}$, then $R_{0,n}^c(D) = 0$. -/
theorem causalInfoRateDistortion_eq_zero_of_ge_min {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n) (yStar : PrefixSpace 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ : ∀ i : Fin (n + 1),
      Integrable (fun x : PrefixSpace 𝒳 i.val =>
        ρ i x (prefixTrunc (Nat.le_of_lt_succ i.isLt) yStar))
        (μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))))
    {D_max D : ℝ} (hmin : detExpectedDistortion μ ρ yStar = D_max) (hD : D_max ≤ D) :
    causalInfoRateDistortion μ ρ D = 0 := by
  rcases prodExpectedDistortion_dirac_eq_detExpectedDistortion μ ρ yStar hρ_meas hρ with
    ⟨hρ_prod, hprod_eq⟩
  exact causalInfoRateDistortion_eq_zero_of_ge_prodExpectedDistortion
    μ (fun i => Measure.dirac (yStar i)) ρ hρ_prod (hprod_eq ▸ hmin.le.trans hD)

private lemma integral_sub_integral_le_mul_tvDist {α : Type*} [MeasurableSpace α]
    (P π : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure π]
    {f : α → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hfP : Integrable f P) (hfπ : Integrable f π)
    (hf0 : ∀ z, 0 ≤ f z) (hfK : ∀ z, f z ≤ K) :
    ∫ z, f z ∂π - ∫ z, f z ∂P ≤ K * tvDist P π := by
  rcases MeasureTheory.exists_isHahnDecomposition P π with ⟨s, hs⟩
  have hs_meas : MeasurableSet s := hs.measurableSet
  rw [← integral_add_compl hs_meas hfπ, ← integral_add_compl hs_meas hfP, hs.tvDist_eq]
  have hsc_le : ∫ z in sᶜ, f z ∂π ≤ ∫ z in sᶜ, f z ∂P :=
    integral_mono_measure hs.ge_on_compl (ae_of_all _ hf0) hfP.integrableOn
  have hs_K_le :
      ∫ z in s, (K - f z) ∂P ≤ ∫ z in s, (K - f z) ∂π :=
    integral_mono_measure hs.le_on (ae_of_all _ fun z => sub_nonneg.mpr (hfK z))
      ((integrableOn_const (hs := measure_ne_top π s)).sub hfπ.integrableOn)
  rw [integral_sub (integrableOn_const (hs := measure_ne_top P s)) hfP.integrableOn,
    integral_sub (integrableOn_const (hs := measure_ne_top π s)) hfπ.integrableOn,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hs_K_le
  have hs_diff :
      ∫ z in s, f z ∂π - ∫ z in s, f z ∂P ≤ K * (π.real s - P.real s) := by
    rw [Measure.real_def, Measure.real_def]
    linarith [hs_K_le]
  have hcompl_nonneg : 0 ≤ P.real sᶜ - π.real sᶜ := by
    have hle := hs.ge_on_compl Set.univ
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hle
    rw [sub_nonneg, Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top P sᶜ) hle
  nlinarith

/-- **Theorem 4.4(3)** (`\label{prop1}`, strict positivity below $D_{\max}$): When the per-step
distortions are measurable and uniformly bounded in $[0, K]$ ($K > 0$) and $D < D_{\max} \le
\inf_{y^n} \frac{1}{n+1} \sum_{i=0}^n \int \rho_i(x^i, y^i) \mu_{0,i}(dx^i)$, we have
$R_{0,n}^c(D) > 0$. -/
theorem causalInfoRateDistortion_pos_of_lt_min {n : ℕ}
    (μ : Measure (PrefixSpace 𝒳 n)) [IsProbabilityMeasure μ]
    (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    {K D_max D : ℝ} (hK : 0 < K)
    (hρ_nonneg : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      0 ≤ ρ i x y)
    (hρ_le : ∀ (i : Fin (n + 1)) (x : PrefixSpace 𝒳 i.val) (y : PrefixSpace 𝒴 i.val),
      ρ i x y ≤ K)
    (hmin : ∀ y : PrefixSpace 𝒴 n, D_max ≤ detExpectedDistortion μ ρ y)
    (hD : D < D_max) :
    0 < causalInfoRateDistortion μ ρ D := by
  let δ : ℝ := ((D_max - D) / K) ^ 2 / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hq : 0 < (D_max - D) / K := div_pos (sub_pos.mpr hD) hK
    positivity
  let c : ℝ≥0∞ := ENNReal.ofReal δ / (n + 1 : ℝ≥0∞)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact ENNReal.div_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne' (by simp)
  rw [causalInfoRateDistortion_def]
  refine hc_pos.trans_le (le_iInf fun κ => le_iInf fun hκ => ?_)
  rw [mem_feasibleCausalKernels_iff] at hκ
  have hκ_m : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ.1
  let P : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) := jointMeasure μ κ
  let ν : Measure (PrefixSpace 𝒴 n) := marginalMeasure μ κ
  let π : Measure (PrefixSpace 𝒳 n × PrefixSpace 𝒴 n) := productMeasure μ κ
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]; rw [jointMeasure_def]; infer_instance
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp only [ν]; rw [marginalMeasure_def]; infer_instance
  have hπ_prob : IsProbabilityMeasure π := by
    dsimp only [π]; rw [productMeasure_def]; infer_instance
  have havg_meas : Measurable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      avgDistortion ρ z.1 z.2) := by
    have hfn : (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n => avgDistortion ρ z.1 z.2) =
        fun z => (∑ i : Fin (n + 1),
          Function.uncurry (ρ i)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1,
              prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2)) / (n + 1 : ℝ) := by
      ext z
      rw [avgDistortion_def, totalDistortion_def]
      rfl
    rw [hfn]
    refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ => ?_) _
    exact (hρ_meas i).comp
      ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMap
        (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)))
  have havg_nonneg : ∀ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, 0 ≤ avgDistortion ρ z.1 z.2 := by
    intro z
    rw [avgDistortion_def, totalDistortion_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ => hρ_nonneg i _ _) (by positivity)
  have havg_le_K : ∀ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ≤ K := by
    intro z
    rw [avgDistortion_def, totalDistortion_def, div_le_iff₀ (by positivity)]
    calc
      (∑ i : Fin (n + 1), ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.1)
          (prefixTrunc (Nat.le_of_lt_succ i.isLt) z.2))
        ≤ ∑ _i : Fin (n + 1), K := Finset.sum_le_sum fun i _ => hρ_le i _ _
      _ = K * (n + 1 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
            Nat.cast_one, nsmul_eq_mul, mul_comm]
  have havg_int_π : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
      avgDistortion ρ z.1 z.2) π := by
    refine Integrable.of_bound havg_meas.aestronglyMeasurable K (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (havg_nonneg z)]
    exact havg_le_K z
  have hπ_ge : D_max ≤ ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂π := by
    have hπ_eq : π = μ.prod ν := productMeasure_def μ κ
    rw [hπ_eq, integral_prod_symm _ (by rwa [← hπ_eq])]
    have hinner : ∀ y : PrefixSpace 𝒴 n,
        (∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ) = detExpectedDistortion μ ρ y := by
      intro y
      have hstep_int_x : ∀ i : Fin (n + 1),
          Integrable (fun x : PrefixSpace 𝒳 n =>
            ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
              (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) μ := by
        refine fun i => Integrable.of_bound ?_ K (ae_of_all _ fun x => ?_)
        · exact ((hρ_meas i).comp
            ((measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).prodMk
              measurable_const)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (hρ_nonneg i _ _)]
          exact hρ_le i _ _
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
      rw [hfn, integral_div, hsum_fn, integral_finset_sum' Finset.univ fun i _ => hstep_int_x i,
        detExpectedDistortion_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmeas_xi : Measurable (fun xᵢ : PrefixSpace 𝒳 i.val =>
          ρ i xᵢ (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) :=
        (hρ_meas i).comp (measurable_id.prodMk measurable_const)
      rw [integral_map (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).aemeasurable
        hmeas_xi.aestronglyMeasurable]
    have hπ_int' : Integrable (fun z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n =>
        avgDistortion ρ z.1 z.2) (μ.prod ν) := by
      rwa [← hπ_eq]
    have hleft : Integrable (fun y : PrefixSpace 𝒴 n =>
        ∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ) ν :=
      hπ_int'.integral_prod_right
    have hconst : D_max = ∫ _ : PrefixSpace 𝒴 n, D_max ∂ν := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono (integrable_const D_max) hleft fun y => ?_
    change D_max ≤ ∫ x : PrefixSpace 𝒳 n, avgDistortion ρ x y ∂μ
    rw [hinner y]
    exact hmin y
  have hdiff_tv : (D_max - D) / K ≤ tvDist P π := by
    have htv :=
      integral_sub_integral_le_mul_tvDist P π hK.le hκ.2.1 havg_int_π havg_nonneg havg_le_K
    have hP_le : ∫ z : PrefixSpace 𝒳 n × PrefixSpace 𝒴 n, avgDistortion ρ z.1 z.2 ∂P ≤ D := by
      dsimp only [P]
      rw [← expectedDistortion_def]
      exact hκ.2.2
    rw [div_le_iff₀ hK]
    nlinarith
  have hkl_ge : ENNReal.ofReal δ ≤ causalMutualInfo μ κ := by
    rw [causalMutualInfo_def]
    change ENNReal.ofReal δ ≤ klDiv P π
    by_cases hfin : klDiv P π = ∞
    · rw [hfin]
      exact le_top
    · have hpin := InformationTheory.fedotovPinsker_tvDist_le_toReal_klDiv hfin
      have htv0 : 0 ≤ tvDist P π := MeasureTheory.tvDist_nonneg
      have h12 : 1 / 2 * tvDist P π ^ 2 ≤ (klDiv P π).toReal := by
        have h4 : 0 ≤ 1 / 36 * tvDist P π ^ 4 := by positivity
        have h6 : 0 ≤ 1 / 270 * tvDist P π ^ 6 := by positivity
        have h8 : 0 ≤ 221 / 340200 * tvDist P π ^ 8 := by positivity
        linarith
      have hδ_le : δ ≤ (klDiv P π).toReal := by
        dsimp only [δ]
        have hq0 : 0 ≤ (D_max - D) / K := div_nonneg (sub_nonneg.mpr hD.le) hK.le
        have hsq : ((D_max - D) / K) ^ 2 ≤ tvDist P π ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hq0, abs_of_nonneg htv0])
        linarith
      calc
        ENNReal.ofReal δ ≤ ENNReal.ofReal (klDiv P π).toReal := ENNReal.ofReal_le_ofReal hδ_le
        _ = klDiv P π := ENNReal.ofReal_toReal hfin
  exact ENNReal.div_le_div_right hkl_ge _

end DeterministicDistortionThreshold

section NonVacuity

private noncomputable def uniformBoolMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = ENNReal.ofReal (1 / 2) := by
  cases b <;> simp [uniformBoolMeasure]

private lemma uniformBoolMeasure_univ_eq :
    uniformBoolMeasure Set.univ = 1 := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  exact measure_univ

private noncomputable def noiselessBoolCausalSeq :
    CausalKernelSeq (fun _ : ℕ => Bool) (fun _ : ℕ => Bool) 1 :=
  fun i => Kernel.deterministic
    (fun p : PastSpace (fun _ : ℕ => Bool) i.val × PrefixSpace (fun _ : ℕ => Bool) i.val =>
      p.2 ⟨i.val, Nat.lt_succ_self i.val⟩)
    Measurable.of_discrete

private instance instIsMarkovKernel_noiselessBoolCausalSeq (i : Fin 2) :
    IsMarkovKernel (noiselessBoolCausalSeq i) := by
  dsimp only [noiselessBoolCausalSeq]
  infer_instance

private lemma causalConvolve_noiselessBoolCausalSeq :
    causalConvolve noiselessBoolCausalSeq =
      Kernel.deterministic (id : PrefixSpace (fun _ : ℕ => Bool) 1 →
        PrefixSpace (fun _ : ℕ => Bool) 1) measurable_id := by
  have h0 : causalConvolveAux noiselessBoolCausalSeq 0 (Nat.zero_le 1) =
      Kernel.deterministic (id : PrefixSpace (fun _ : ℕ => Bool) 0 →
        PrefixSpace (fun _ : ℕ => Bool) 0) measurable_id := by
    ext x : 1
    rw [causalConvolveAux_zero, Kernel.map_apply _ Measurable.of_discrete,
      Kernel.comap_apply, noiselessBoolCausalSeq, Kernel.deterministic_apply,
      Measure.map_dirac' Measurable.of_discrete, Kernel.deterministic_apply]
    congr 1
    ext k
    rcases Fin.eq_zero k with rfl
    rfl
  rw [causalConvolve_def]
  ext x : 1
  refine Measure.ext_of_singleton fun y => ?_
  have : IsMarkovKernel (noiselessBoolCausalSeq ⟨0 + 1, Nat.lt_succ_of_le (le_refl 1)⟩) :=
    instIsMarkovKernel_noiselessBoolCausalSeq _
  rw [causalConvolveAux_succ, Kernel.map_apply _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Kernel.compProd_apply MeasurableSet.of_discrete, Kernel.comap_apply, h0,
    Kernel.deterministic_apply, lintegral_dirac' _ Measurable.of_discrete, Kernel.comap_apply,
    noiselessBoolCausalSeq, Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hsnoc : snocPrefix (prefixPrev x, x ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩) = x :=
    snocPrefix_prefixPrev_last x
  by_cases hxy : x = y
  · rw [Set.indicator_of_mem (show _ ∈ _ from by
        change snocPrefix (prefixPrev x, x ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩) = y
        exact hsnoc.trans hxy),
      Set.indicator_of_mem (show id x ∈ _ from hxy), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (show _ ∉ _ from by
        change snocPrefix (prefixPrev x, x ⟨0 + 1, Nat.lt_succ_self (0 + 1)⟩) ≠ y
        rw [hsnoc]; exact hxy),
      Set.indicator_of_notMem (show id x ∉ _ from hxy)]

/-- **Intended-domain non-vacuity witness**: On a 2-step i.i.d. uniform binary source
($\mathcal{X}_t = \mathcal{Y}_t = \mathrm{Bool}$, $n = 1$) with Hamming distortion,
$D_{\max} = 1/2$ and at $D = 1/4 \in (0, D_{\max})$ the feasible causal kernel set is nonempty
and $0 < R_{0,1}^c(1/4) < \infty$. -/
theorem exists_nondegenerate_causal_rd_witness :
    ∃ (μ : Measure (PrefixSpace (fun _ : ℕ => Bool) 1))
      (ρ : DistortionSeq (fun _ : ℕ => Bool) (fun _ : ℕ => Bool) 1) (D D_max : ℝ),
      IsProbabilityMeasure μ ∧ 0 < D ∧ D < D_max ∧
      (∀ y : PrefixSpace (fun _ : ℕ => Bool) 1, D_max ≤ detExpectedDistortion μ ρ y) ∧
      (feasibleCausalKernels μ ρ D).Nonempty ∧
      0 < causalInfoRateDistortion μ ρ D ∧ causalInfoRateDistortion μ ρ D < ∞ := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  let X2 := PrefixSpace (fun _ : ℕ => Bool) 1
  let μ : Measure X2 := Measure.pi (fun _ : Fin 2 => uniformBoolMeasure)
  let ρ : DistortionSeq (fun _ : ℕ => Bool) (fun _ : ℕ => Bool) 1 := fun i x y =>
    if x ⟨i.val, Nat.lt_succ_self i.val⟩ = y ⟨i.val, Nat.lt_succ_self i.val⟩ then (0 : ℝ) else 1
  have hρ_meas : ∀ i : Fin 2, Measurable (Function.uncurry (ρ i)) :=
    fun _ => Measurable.of_discrete
  have hρ_nonneg : ∀ (i : Fin 2) x y, 0 ≤ ρ i x y := fun i x y => by
    dsimp only [ρ]; split_ifs <;> norm_num
  have hρ_le : ∀ (i : Fin 2) x y, ρ i x y ≤ 1 := fun i x y => by
    dsimp only [ρ]; split_ifs <;> norm_num
  have hdet_ge : ∀ y : X2, (1 / 2 : ℝ) ≤ detExpectedDistortion μ ρ y := by
    intro y
    rw [detExpectedDistortion_def]
    have hstep : ∀ i : Fin 2,
        (∫ xᵢ : PrefixSpace (fun _ : ℕ => Bool) i.val,
          ρ i xᵢ (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)
          ∂(μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt)))) = 1 / 2 := by
      intro i
      have hmeas_xi : Measurable (fun xᵢ : PrefixSpace (fun _ : ℕ => Bool) i.val =>
          ρ i xᵢ (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) := Measurable.of_discrete
      rw [integral_map (measurable_prefixTrunc (Nat.le_of_lt_succ i.isLt)).aemeasurable
        hmeas_xi.aestronglyMeasurable]
      have hfn : (fun x : X2 => ρ i (prefixTrunc (Nat.le_of_lt_succ i.isLt) x)
            (prefixTrunc (Nat.le_of_lt_succ i.isLt) y)) =
          ({x : X2 | x i ≠ y i}).indicator (1 : X2 → ℝ) := by
        ext x; dsimp only [ρ]; rw [prefixTrunc_apply, prefixTrunc_apply]
        by_cases hxy : x i = y i <;> simp [hxy]
      rw [hfn, integral_indicator_one MeasurableSet.of_discrete, Measure.real_def]
      have hset : ({x : X2 | x i ≠ y i} : Set X2) =
          Set.univ.pi (fun j : Fin 2 => if j = i then {!(y i)} else Set.univ) := by
        ext x
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun h j _ => ?_, fun h => ?_⟩
        · by_cases hji : j = i
          · subst hji
            simpa [ite_eq_left_iff.mpr (fun hne => absurd rfl hne)] using
              show x j = !(y j) by cases hx : x j <;> cases hy : y j <;> simp_all
          · dsimp only; rw [ite_eq_right_iff.mpr (fun heq => absurd heq hji)]; trivial
        · have hi := h i trivial
          dsimp only at hi
          rw [ite_eq_left_iff.mpr (fun hne => absurd rfl hne), Set.mem_singleton_iff] at hi
          rw [hi]; cases y i <;> decide
      rw [hset, Measure.pi_pi]
      have huniv_s : uniformBoolMeasure {false, true} = 1 := by
        have heq : ({false, true} : Set Bool) = Set.univ := by ext b; cases b <;> simp
        rw [heq, uniformBoolMeasure_univ_eq]
      fin_cases i <;> simp [Fin.prod_univ_two, uniformBoolMeasure_singleton, huniv_s]
    rw [Fin.sum_univ_two, hstep 0, hstep 1]; norm_num
  let κ := causalConvolve noiselessBoolCausalSeq
  have hκ_mem : κ ∈ CausalChannelSet (fun _ : ℕ => Bool) (fun _ : ℕ => Bool) 1 :=
    causalConvolve_mem_causalChannelSet noiselessBoolCausalSeq
  have hjoint : jointMeasure μ κ = μ.map (fun x : X2 => (x, x)) := by
    rw [jointMeasure_def]; dsimp only [κ]
    rw [causalConvolve_noiselessBoolCausalSeq, Measure.compProd_deterministic measurable_id]; rfl
  have hjoint_fin : IsFiniteMeasure (jointMeasure μ κ) := by rw [jointMeasure_def]; infer_instance
  have hmarg : marginalMeasure μ κ = μ := by
    rw [marginalMeasure_def]; dsimp only [κ]; rw [causalConvolve_noiselessBoolCausalSeq]
    refine Measure.ext_of_singleton fun y => ?_
    rw [Measure.bind_apply MeasurableSet.of_discrete (Kernel.aemeasurable _)]
    simp only [Kernel.deterministic_apply, id_eq, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hind : (fun x : X2 => ({y} : Set X2).indicator (1 : X2 → ℝ≥0∞) x) =
        ({y} : Set X2).indicator 1 := rfl
    rw [hind, lintegral_indicator_one MeasurableSet.of_discrete]
  have hprod : productMeasure μ κ = μ.prod μ := by rw [productMeasure_def, hmarg]
  have hprod_fin : IsFiniteMeasure (productMeasure μ κ) := by rw [hprod]; infer_instance
  have hzero_diag : ∀ x : X2, avgDistortion ρ x x = 0 := by
    intro x; rw [avgDistortion_def, totalDistortion_def, Fin.sum_univ_two]
    have h0 : ρ 0 (prefixTrunc (Nat.le_of_lt_succ (0 : Fin 2).isLt) x)
        (prefixTrunc (Nat.le_of_lt_succ (0 : Fin 2).isLt) x) = 0 := by simp [ρ]
    have h1 : ρ 1 (prefixTrunc (Nat.le_of_lt_succ (1 : Fin 2).isLt) x)
        (prefixTrunc (Nat.le_of_lt_succ (1 : Fin 2).isLt) x) = 0 := by simp [ρ]
    rw [h0, h1]; norm_num
  have hint_exp : Integrable (fun z : X2 × X2 => avgDistortion ρ z.1 z.2) (jointMeasure μ κ) := by
    rw [hjoint, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Function.comp_apply, hzero_diag x]; norm_num
  have hexp_le : expectedDistortion μ κ ρ ≤ 1 / 4 := by
    rw [expectedDistortion_def, hjoint,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      show (fun x : X2 => avgDistortion ρ x x) = fun _ => (0 : ℝ) from funext hzero_diag,
      integral_zero]; norm_num
  have hfeas : κ ∈ feasibleCausalKernels μ ρ (1 / 4) := by
    rw [mem_feasibleCausalKernels_iff]; exact ⟨hκ_mem, hint_exp, hexp_le⟩
  have hμ_sing : ∀ x : X2, μ {x} = ENNReal.ofReal (1 / 4) := by
    intro x
    have hpi : ({x} : Set X2) = Set.univ.pi (fun j : Fin 2 => {x j}) := by
      ext y; simp only [Set.mem_singleton_iff]
      refine ⟨fun h j _ => by rw [h, Set.mem_singleton_iff], fun h => funext fun j => ?_⟩
      simpa only [Set.mem_singleton_iff] using h j trivial
    dsimp only [μ]
    rw [hpi, Measure.pi_pi, Fin.prod_univ_two, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hkl_lt : causalMutualInfo μ κ < ∞ := by
    rw [causalMutualInfo_def, hprod]
    have hpos : ∀ z : X2 × X2, (μ.prod μ) {z} ≠ 0 := by
      intro z
      have hsq : ({z} : Set (X2 × X2)) = {z.1} ×ˢ {z.2} := by ext w; simp [Prod.ext_iff]
      rw [hsq, Measure.prod_prod, hμ_sing z.1, hμ_sing z.2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hpos]; exact ENNReal.ofReal_lt_top
  refine ⟨μ, ρ, 1 / 4, 1 / 2, inferInstance, by norm_num, by norm_num, hdet_ge, ⟨κ, hfeas⟩, ?_,
    ?_⟩
  · exact causalInfoRateDistortion_pos_of_lt_min
      μ ρ hρ_meas zero_lt_one hρ_nonneg hρ_le hdet_ge (by norm_num)
  · rw [causalInfoRateDistortion_def, Nat.cast_one]
    calc
      (⨅ κ' ∈ feasibleCausalKernels μ ρ (1 / 4), causalMutualInfo μ κ' / (1 + 1 : ℝ≥0∞))
        ≤ causalMutualInfo μ κ / (1 + 1 : ℝ≥0∞) :=
          iInf_le_of_le κ (iInf_le_of_le hfeas le_rfl)
      _ ≤ causalMutualInfo μ κ / 1 := ENNReal.div_le_div_left (by norm_num) _
      _ = causalMutualInfo μ κ := div_one _
      _ < ∞ := hkl_lt

end NonVacuity

end Papers.arxiv_1202_0895

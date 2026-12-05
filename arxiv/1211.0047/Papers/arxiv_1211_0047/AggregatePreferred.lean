module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Bhowmik, Jiling Cao, Nicholas C.
   Yannelis, "Aggregate Preferred Correspondence and the Existence of a MREE", arXiv:1211.0047,
   https://arxiv.org/abs/1211.0047v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.AumannLyapunov
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Papers.arxiv_1211_0047.Model

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import PaperLib.MeasureTheory.Integral.AumannCompact
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Properties of the Aggregate Preferred Correspondence

This file formalizes the descriptive, topological, and measure-theoretic properties of the
aggregate preferred correspondence $\int_T C^X(\cdot, \cdot, \cdot)\,d\mu$ in Lean with standard
axioms: Effros measurability of $B$, $X$, and $C^X$, nonempty compact values, Hausdorff continuity
in prices on $\Delta$, Effros measurability in states of nature via countably generated
sub-$\sigma$-algebras and separable $L^1$ conditional expectations, and Carathéodory joint
measurability into $\mathscr{K}_0(\mathbb{R}^\ell_+)$ and $\mathscr{K}_0(\mathbb{R}^\ell)$.

## Main declarations

- `instMeasurableSpaceNonemptyCompacts`, `instBorelSpaceNonemptyCompacts`: scoped Hausdorff Borel
  structure on `TopologicalSpace.NonemptyCompacts`.
- `aggregatePreferredSet`, `aggregatePreferredCompacts`, `aggregatePreferredConsumptionCompacts`:
  $\int_T C^X(\cdot, \omega, p)\,d\mu$ and its bundled `NonemptyCompacts` maps.
- `isEffrosMeasurable_budgetSet`, `isEffrosMeasurable_truncationBox`,
  `isEffrosMeasurable_preferredSet_prod`, `isEffrosMeasurable_preferredSet`,
  `aggregatePreferredSet_nonempty`, `isCompact_aggregatePreferredSet`: Effros measurability and
  compactness of the Aumann integral.
- `tendsto_hausdorffDist_aggregatePreferredSet`, `continuous_aggregatePreferredCompacts_right`,
  `continuous_aggregatePreferredConsumptionCompacts_right`: Hausdorff continuity in prices.
- `isEffrosMeasurable_aggregatePreferredSet`, `measurable_aggregatePreferredConsumptionCompacts`,
  `measurable_aggregatePreferredCompacts`: state and joint $\mathscr{F} \otimes
  \mathfrak{B}(\Delta)$-measurability.

## Source correspondence

- `main.tex`, Section 2 (lines 336–351), Section 3
  (`\label{sec:aggregate}`, lines 353–847: `\label{prop:budcaratheodory}`, and
  `\label{coro:jointmea}`), and Appendix (lines 1073–1180).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1211_0047

/-! ### Hausdorff Borel Structure and Hyperspace Measurability Helpers -/

/-- Borel $\sigma$-algebra on `TopologicalSpace.NonemptyCompacts α` endowed with the Hausdorff
metric topology. -/
scoped instance instMeasurableSpaceNonemptyCompacts (α : Type*) [MetricSpace α] :
    MeasurableSpace (TopologicalSpace.NonemptyCompacts α) := borel _

/-- `TopologicalSpace.NonemptyCompacts α` is a `BorelSpace` for its Hausdorff metric topology. -/
scoped instance instBorelSpaceNonemptyCompacts (α : Type*) [MetricSpace α] :
    BorelSpace (TopologicalSpace.NonemptyCompacts α) := ⟨rfl⟩

section HyperspaceHelpers
private lemma isEffrosMeasurable_of_castaing_seq {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {Φ : X → Set Y}
    {σ : ℕ → X → Y} (hσ_meas : ∀ k, Measurable (σ k))
    (hσ_dense : ∀ x, Φ x = closure (Set.range (fun k ↦ σ k x))) : IsEffrosMeasurable Φ := by
  intro U hU
  have heq : SetValuedMap.preimage Φ U = ⋃ k : ℕ, σ k ⁻¹' U := by
    ext x; simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, mem_preimage]
    rw [hσ_dense x, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, hkU⟩ ↦ ⟨k, hkU⟩, fun ⟨k, hkU⟩ ↦ ⟨σ k x, ⟨k, rfl⟩, hkU⟩⟩
  exact heq ▸ MeasurableSet.iUnion fun k ↦ hσ_meas k hU.measurableSet
private lemma measurableSet_subsets_of_isEffrosMeasurable {X α : Type*} [MeasurableSpace X]
    [MetricSpace α] {F : X → NonemptyCompacts α}
    (hF : IsEffrosMeasurable (fun x ↦ (F x : Set α))) {W : Set α} (hW : IsOpen W) :
    MeasurableSet {x : X | (F x : Set α) ⊆ W} := by
  let O : ℕ → Set α := fun n ↦ {y : α | (2⁻¹ : ℝ≥0∞) ^ (n + 1) < Metric.infEDist y Wᶜ}
  let C : ℕ → Set α := fun n ↦ {y : α | (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ Metric.infEDist y Wᶜ}
  have hO_open : ∀ n, IsOpen (O n) := fun _ ↦ isOpen_lt continuous_const Metric.continuous_infEDist
  have hC_closed : ∀ n, IsClosed (C n) := fun _ ↦
    isClosed_le continuous_const Metric.continuous_infEDist
  have hO_mono : Monotone O := fun m n hmn _ hy ↦ lt_of_le_of_lt
    (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two) (Nat.add_le_add_right hmn 1))
    hy
  have hC_sub_W : ∀ n, C n ⊆ W := fun n y hy ↦ by
    by_contra hyW
    have h0 : Metric.infEDist y Wᶜ = 0 := Metric.infEDist_zero_of_mem (Set.mem_compl hyW)
    exact (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) (n + 1)).not_ge (h0 ▸ hy)
  have hW_sub_O : W ⊆ ⋃ n : ℕ, O n := fun y hy ↦ by
    have hpos : 0 < Metric.infEDist y Wᶜ := by
      rw [Metric.infEDist_pos_iff_notMem_closure, hW.isClosed_compl.closure_eq]; simpa using hy
    have hlim : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).comp (tendsto_add_atTop_nat 1)
    exact mem_iUnion.mpr ((tendsto_order.mp hlim).2 _ hpos).exists
  have heq : {x : X | (F x : Set α) ⊆ W} =
      ⋃ n : ℕ, (SetValuedMap.preimage (fun x ↦ (F x : Set α)) (C n)ᶜ)ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, SetValuedMap.mem_preimage_iff,
      Set.not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_compl_right_iff_subset]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (hC_sub_W n)⟩
    obtain ⟨n, hn⟩ := (F x).isCompact.elim_directed_cover O hO_open (hx.trans hW_sub_O)
      hO_mono.directed_le
    refine ⟨n, hn.trans fun y hy ↦ ?_⟩; dsimp only [O, C, mem_ofPred_eq] at hy ⊢; exact le_of_lt hy
  exact heq ▸ MeasurableSet.iUnion fun n ↦ (hF (C n)ᶜ (hC_closed n).isOpen_compl).compl

private lemma measurable_nonemptyCompacts_iff_isEffrosMeasurable {X α : Type*} [MeasurableSpace X]
    [MetricSpace α] [SecondCountableTopology α] {F : X → NonemptyCompacts α} :
    Measurable F ↔ IsEffrosMeasurable (fun x ↦ (F x : Set α)) := by
  refine ⟨fun hF U hU ↦ hF (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).measurableSet,
    fun hF ↦ Measurable.of_le_map ?_⟩
  rw [BorelSpace.measurable_eq (α := NonemptyCompacts α),
    NonemptyCompacts.isTopologicalBasis.borel_eq_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨u, ⟨hu_fin, -, hu_open⟩, rfl⟩
  change MeasurableSet (F ⁻¹' {K : NonemptyCompacts α | ↑K ⊆ ⋃₀ u ∧ ∀ U ∈ u, (↑K ∩ U).Nonempty})
  have hpre : F ⁻¹' {K : NonemptyCompacts α | ↑K ⊆ ⋃₀ u ∧ ∀ U ∈ u, (↑K ∩ U).Nonempty} =
      {x : X | (F x : Set α) ⊆ ⋃₀ u} ∩
        ⋂ U ∈ u, SetValuedMap.preimage (fun x ↦ (F x : Set α)) U := by
    ext x; simp [SetValuedMap.mem_preimage_iff]
  exact hpre ▸ (measurableSet_subsets_of_isEffrosMeasurable hF (isOpen_sUnion hu_open)).inter
    (hu_fin.measurableSet_biInter fun U hU ↦ hF U (hu_open U hU))

private lemma tendsto_nonemptyCompacts_of_seqLimits {α : Type*} [MetricSpace α]
    {M : Set α} (hM : IsCompact M) {K : ℕ → NonemptyCompacts α} {K₀ : NonemptyCompacts α}
    (hsub : ∀ n, (K n : Set α) ⊆ M)
    (hlimsup : seqSetLimsup (fun n ↦ (K n : Set α)) ⊆ (K₀ : Set α))
    (hliminf : (K₀ : Set α) ⊆ seqSetLiminf (fun n ↦ (K n : Set α))) :
    Tendsto K atTop (𝓝 K₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
    Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨L, -, ψ, hψ_mono, hψ_conv⟩ :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact hM).isSeqCompact fun k ↦ hsub (φ k)
  let θ : ℕ → ℕ := φ ∘ ψ
  have hθ_mono : StrictMono θ := hφ_mono.comp hψ_mono
  have hcomp_conv := NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp hψ_conv
  have hsub_liminf : seqSetLiminf (fun n ↦ (K n : Set α)) ⊆
      seqSetLiminf (fun r ↦ (K (θ r) : Set α)) := fun x hx U hU ↦
    hθ_mono.tendsto_atTop.eventually (hx U hU)
  have hsub_limsup : seqSetLimsup (fun r ↦ (K (θ r) : Set α)) ⊆
      seqSetLimsup (fun n ↦ (K n : Set α)) := fun x hx ↦ by
    obtain ⟨η, u, hη, hu, hmem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hx
    exact mem_seqSetLimsup_iff_exists_subseq.mpr ⟨θ ∘ η, u, hθ_mono.comp hη, hu, hmem⟩
  have hL_eq : L = K₀ := NonemptyCompacts.ext <| Subset.antisymm
    ((Compacts.seqSetLimsup_eq_of_tendsto hcomp_conv) ▸ hsub_limsup.trans hlimsup)
    ((Compacts.seqSetLiminf_eq_of_tendsto hcomp_conv) ▸ hliminf.trans hsub_liminf)
  exact hε.not_ge (ge_of_tendsto' (tendsto_iff_dist_tendsto_zero.mp (hL_eq ▸ hψ_conv))
    fun r ↦ hφ_ge (ψ r))

private lemma isEffrosMeasurable_preimage_consumptionSet {X : Type*} [MeasurableSpace X]
    {ℓ : ℕ} {Φ : X → Set (CommoditySpace ℓ)} (hsub : ∀ x, Φ x ⊆ ConsumptionSet ℓ)
    (hΦ : IsEffrosMeasurable Φ) :
    IsEffrosMeasurable (fun x ↦ Subtype.val ⁻¹' Φ x : X → Set (ConsumptionSet ℓ)) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  have heq : SetValuedMap.preimage
        (fun x ↦ Subtype.val ⁻¹' Φ x : X → Set (ConsumptionSet ℓ)) (Subtype.val ⁻¹' V) =
      SetValuedMap.preimage Φ V := by
    ext x; simp only [SetValuedMap.mem_preimage_iff]
    exact ⟨fun ⟨y, hyΦ, hyV⟩ ↦ ⟨y.1, hyΦ, hyV⟩, fun ⟨y, hyΦ, hyV⟩ ↦ ⟨⟨y, hsub x hyΦ⟩, hyΦ, hyV⟩⟩
  exact heq ▸ hΦ V hV

end HyperspaceHelpers

/-! ### Commodity Space, Rational Grid, and Partition Conditional-Expectation Helpers -/

section CommodityHelpers
private def coordCLM {ℓ : ℕ} (h : Fin ℓ) : CommoditySpace ℓ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ℓ ↦ ℝ) h).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ ↦ ℝ)).toContinuousLinearMap

private lemma integral_commoditySpace_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ℓ : ℕ} {f : α → CommoditySpace ℓ} (hf : Integrable f μ) (h : Fin ℓ) :
    (∫ a, f a ∂μ) h = ∫ a, f a h ∂μ := ((coordCLM h).integral_comp_comm hf).symm

private lemma norm_le_of_mem_consumptionSet_of_le {ℓ : ℕ} {x y : CommoditySpace ℓ}
    (hx : x ∈ ConsumptionSet ℓ) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  have hy : y ∈ ConsumptionSet ℓ := fun h ↦ (hx h).trans (hxy h)
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun h _ ↦ sq_le_sq.mpr ?_
    have hxh : 0 ≤ x.ofLp h := hx h; have hyh : 0 ≤ y.ofLp h := hy h
    rw [abs_of_nonneg hxh, abs_of_nonneg hyh]; exact hxy h
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_const_toLp_of_nonneg {ℓ : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ‖(WithLp.toLp 2 (fun _ : Fin ℓ ↦ c) : CommoditySpace ℓ)‖ = Real.sqrt ℓ * c := by
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin ℓ ↦ c) : CommoditySpace ℓ)‖ ^ 2 =
      (Real.sqrt ℓ * c) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; simp
  have hrhs : 0 ≤ Real.sqrt ℓ * c := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin ℓ ↦ c) : CommoditySpace ℓ)]

private lemma countable_fin_fun_rat : ∀ ℓ : ℕ, Countable (Fin ℓ → ℚ)
  | 0 => inferInstance
  | n + 1 =>
    have := countable_fin_fun_rat n
    Countable.of_equiv (ℚ × (Fin n → ℚ)) (Fin.consEquiv (fun _ ↦ ℚ))

private abbrev QGrid (ℓ : ℕ) : Type := {q : Fin ℓ → ℚ // ∀ h, 0 ≤ q h}
private instance instNonemptyQGrid {ℓ : ℕ} : Nonempty (QGrid ℓ) := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
private instance instCountableQGrid {ℓ : ℕ} : Countable (QGrid ℓ) := by
  have := countable_fin_fun_rat ℓ; infer_instance
private def qVec {ℓ : ℕ} (q : QGrid ℓ) : CommoditySpace ℓ := WithLp.toLp 2 (fun h ↦ (q.1 h : ℝ))
private lemma qVec_mem_consumptionSet {ℓ : ℕ} (q : QGrid ℓ) : qVec q ∈ ConsumptionSet ℓ := by
  rw [mem_consumptionSet_iff]; exact fun h ↦ Rat.cast_nonneg.mpr (q.2 h)

private lemma exists_qVec_le_dist_lt {ℓ : ℕ} {x : CommoditySpace ℓ} (hx : x ∈ ConsumptionSet ℓ)
    {ε : ℝ} (hε : 0 < ε) : ∃ q : QGrid ℓ, qVec q ≤ x ∧ dist (qVec q) x < ε := by
  let δ : ℝ := ε / ((ℓ : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcoord : ∀ h : Fin ℓ, ∃ r : ℚ, 0 ≤ r ∧ (r : ℝ) ≤ x.ofLp h ∧ |(r : ℝ) - x.ofLp h| ≤ δ :=
    fun h ↦ by
      have hxh : (0 : ℝ) ≤ x.ofLp h := hx h
      rcases eq_or_lt_of_le hxh with h0 | hpos
      · exact ⟨0, le_rfl, by simp [← h0], by simpa [← h0] using hδ.le⟩
      · obtain ⟨r, hlow, hhigh⟩ :=
          exists_rat_btwn (max_lt hpos (by linarith : x.ofLp h - δ < x.ofLp h))
        refine ⟨r, Rat.cast_nonneg.mp ((le_max_left 0 _).trans hlow.le), hhigh.le,
          abs_sub_le_iff.mpr ⟨by linarith [hhigh],
            by linarith [(le_max_right 0 (x.ofLp h - δ)).trans_lt hlow]⟩⟩
  choose q hq0 hq_le hq_dist using hcoord
  let qg : QGrid ℓ := ⟨q, hq0⟩
  refine ⟨qg, hq_le, ?_⟩
  have hsq : dist (qVec qg) x ^ 2 ≤ (Real.sqrt ℓ * δ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
    calc ∑ h : Fin ℓ, dist (qVec qg h) (x h) ^ 2
        ≤ ∑ _h : Fin ℓ, δ ^ 2 := Finset.sum_le_sum fun h _ ↦ by
          rw [Real.dist_eq]; exact sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_abs]; exact hq_dist h)
      _ = (ℓ : ℝ) * δ ^ 2 := by simp
  have hdist_le : dist (qVec qg) x ≤ Real.sqrt ℓ * δ := by
    have hrhs : 0 ≤ Real.sqrt ℓ * δ := by positivity
    nlinarith [dist_nonneg (x := qVec qg) (y := x)]
  have hsqrt_lt : Real.sqrt ℓ < (ℓ : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have hsq' : Real.sqrt ℓ ^ 2 < ((ℓ : ℝ) + 1) ^ 2 := by rw [Real.sq_sqrt hnn]; nlinarith
    nlinarith [Real.sqrt_nonneg ℓ]
  exact (hdist_le.trans_lt (mul_lt_mul_of_pos_right hsqrt_lt hδ)).trans_eq
    (mul_div_cancel₀ ε (by positivity))

private lemma inner_le_of_nonneg_of_le {ℓ : ℕ} {p x y : CommoditySpace ℓ}
    (hp : p ∈ ConsumptionSet ℓ) (hxy : x ≤ y) : inner ℝ p x ≤ inner ℝ p y := by
  rw [inner_commoditySpace_eq_sum, inner_commoditySpace_eq_sum]
  exact Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hxy h) (hp h)
end CommodityHelpers

section PartitionReduction
private lemma prod_measurableSpace_mono_left {α β : Type*} {m₁ m₂ : MeasurableSpace α}
    (hm : m₁ ≤ m₂) (mβ : MeasurableSpace β) :
    @Prod.instMeasurableSpace α β m₁ mβ ≤ @Prod.instMeasurableSpace α β m₂ mβ :=
  sup_le_sup_right (MeasurableSpace.comap_mono hm) _

private lemma exists_countable_sets_measurableSet_prod {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] {S : Set (T × Ω)} (hS : MeasurableSet S) :
    ∃ A : Set (Set T), A.Countable ∧ (∀ s ∈ A, MeasurableSet s) ∧
      @MeasurableSet (T × Ω) (@Prod.instMeasurableSpace T Ω (MeasurableSpace.generateFrom A) mΩ)
        S := by
  let mP : Set (Set T) → MeasurableSpace (T × Ω) := fun A ↦
    @Prod.instMeasurableSpace T Ω (MeasurableSpace.generateFrom A) mΩ
  change ∃ A : Set (Set T), A.Countable ∧ (∀ s ∈ A, MeasurableSet s) ∧ @MeasurableSet _ (mP A) S
  rw [← generateFrom_prod] at hS
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC R hR _ =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hR
    refine ⟨{s}, countable_singleton s, fun _ h ↦ h ▸ hs, ?_⟩
    change @MeasurableSet (T × Ω) (mP {s}) (s ×ˢ t); rw [Set.prod_eq]
    exact @MeasurableSet.inter (T × Ω) (mP {s}) _ _
      (@measurable_fst T Ω (MeasurableSpace.generateFrom {s}) mΩ _
        (MeasurableSpace.measurableSet_generateFrom (mem_singleton s)))
      (@measurable_snd T Ω (MeasurableSpace.generateFrom {s}) mΩ _ ht)
  | empty =>
    exact ⟨∅, countable_empty, fun _ h ↦ False.elim h, @MeasurableSet.empty (T × Ω) (mP ∅)⟩
  | compl R _ ih =>
    obtain ⟨A, hAc, hAm, hR⟩ := ih; exact ⟨A, hAc, hAm, @MeasurableSet.compl (T × Ω) R (mP A) hR⟩
  | iUnion R _ ih =>
    choose A hAc hAm hR using ih
    refine ⟨⋃ n : ℕ, A n, countable_iUnion hAc, fun s ⟨_, ⟨n, rfl⟩, hs⟩ ↦ hAm n s hs, ?_⟩
    exact @MeasurableSet.iUnion (T × Ω) ℕ (mP (⋃ n, A n)) _ R fun n ↦
      prod_measurableSpace_mono_left (MeasurableSpace.generateFrom_mono (subset_iUnion A n)) mΩ _
        (hR n)

private lemma exists_countablyGenerated_subalgebra_of_seq {T Ω Y : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : ℕ → T × Ω → Y} (hg : ∀ k, Measurable (g k)) :
    ∃ m₀ : MeasurableSpace T, m₀ ≤ mT ∧ @MeasurableSpace.CountablyGenerated T m₀ ∧
      ∀ k, @Measurable (T × Ω) Y (@Prod.instMeasurableSpace T Ω m₀ mΩ) _ (g k) := by
  let B := TopologicalSpace.countableBasis Y
  have : Countable B := (TopologicalSpace.countable_countableBasis Y).to_subtype
  choose A hAc hAm hA_pre using fun (k : ℕ) (b : B) ↦ exists_countable_sets_measurableSet_prod
    (hg k ((TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet))
  let A₀ : Set (Set T) := ⋃ (k : ℕ) (b : B), A k b
  have hA₀_count : A₀.Countable := countable_iUnion fun k ↦ countable_iUnion fun b ↦ hAc k b
  let m₀ : MeasurableSpace T := MeasurableSpace.generateFrom A₀
  have hm₀_le : m₀ ≤ mT := MeasurableSpace.generateFrom_le fun s ⟨_, ⟨k, rfl⟩, _, ⟨b, rfl⟩, hs⟩ ↦
    hAm k b s hs
  refine ⟨m₀, hm₀_le, ⟨⟨A₀, hA₀_count, rfl⟩⟩, fun k ↦ ?_⟩
  refine @Measurable.of_le_map (T × Ω) Y (@Prod.instMeasurableSpace T Ω m₀ mΩ) _ (g k) ?_
  rw [BorelSpace.measurable_eq (α := Y),
    (TopologicalSpace.isBasis_countableBasis Y).borel_eq_generateFrom]
  refine MeasurableSpace.generateFrom_le fun V hV ↦ ?_
  change @MeasurableSet (T × Ω) (@Prod.instMeasurableSpace T Ω m₀ mΩ) (g k ⁻¹' V)
  have hsub : A k ⟨V, hV⟩ ⊆ A₀ :=
    (subset_iUnion (A k) ⟨V, hV⟩).trans (subset_iUnion (fun i ↦ ⋃ b : B, A i b) k)
  exact prod_measurableSpace_mono_left (MeasurableSpace.generateFrom_mono hsub) mΩ _
    (hA_pre k ⟨V, hV⟩)

private def IsMeasurablePartition {T : Type*} [MeasurableSpace T] (N : ℕ)
    (P : Fin (N + 1) → Set T) : Prop :=
  (∀ j, MeasurableSet (P j)) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ j, P j) = Set.univ
private lemma sum_indicator_partition_eq {T E : Type*} [MeasurableSpace T] [AddCommMonoid E]
    {N : ℕ} {Q : Fin (N + 1) → Set T} (hQ : IsMeasurablePartition N Q)
    (F : Fin (N + 1) → T → E) {j₀ : Fin (N + 1)} {t : T} (ht : t ∈ Q j₀) :
    (∑ j : Fin (N + 1), (Q j).indicator (F j) t) = F j₀ t := by
  rw [Finset.sum_eq_single j₀]
  · exact indicator_of_mem ht _
  · exact fun j _ hj_ne ↦ indicator_of_notMem (disjoint_left.mp (hQ.2.1 hj_ne.symm) ht) _
  · exact fun habs ↦ absurd (Finset.mem_univ j₀) habs
private lemma nonempty_measurablePartition (T : Type*) [MeasurableSpace T] (N : ℕ) :
    Nonempty {P : Fin (N + 1) → Set T // IsMeasurablePartition N P} := by
  let P₀ : Fin (N + 1) → Set T := fun j ↦ if (j : ℕ) = 0 then Set.univ else ∅
  refine ⟨⟨P₀, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩⟩
  · dsimp only [P₀]; split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  · dsimp only [P₀, Function.onFun]
    by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · ext t; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨0, by simp [P₀]⟩
private lemma secondCountable_lp_trim {T : Type*} {mT m₀ : MeasurableSpace T} (hm₀ : m₀ ≤ mT)
    (hcg : @MeasurableSpace.CountablyGenerated T m₀) (μ : @Measure T mT)
    [hfin : @IsFiniteMeasure T mT μ] : SecondCountableTopology (Lp ℝ 1 (μ.trim hm₀)) := by
  let : MeasurableSpace T := m₀
  have : IsFiniteMeasure (@Measure.trim T m₀ mT μ hm₀) := @isFiniteMeasure_trim T m₀ mT μ hm₀ hfin
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩; exact Lp.SecondCountableTopology

private lemma setIntegral_sub_le_of_condExp_dist {T E : Type*} {mT m₀ : MeasurableSpace T}
    (hm₀ : m₀ ≤ mT) (μ : @Measure T mT) [hfin : @IsFiniteMeasure T mT μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A B : Set T} (hA : @MeasurableSet T mT A) (hB : @MeasurableSet T mT B)
    {h : T → E} (hh_m₀ : StronglyMeasurable[m₀] h) {M : ℝ} (hh_le : ∀ t, ‖h t‖ ≤ M)
    {hA_lp : MemLp (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]) 1 (μ.trim hm₀)}
    {hB_lp : MemLp (μ[B.indicator (fun _ ↦ (1 : ℝ)) | m₀]) 1 (μ.trim hm₀)} :
    ‖(∫ t in A, h t ∂μ) - ∫ t in B, h t ∂μ‖ ≤
      M * dist (hA_lp.toLp (μ[A.indicator (fun _ ↦ (1 : ℝ)) | m₀]))
        (hB_lp.toLp (μ[B.indicator (fun _ ↦ (1 : ℝ)) | m₀])) := by
  let : MeasurableSpace T := mT
  let indA : T → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let indB : T → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hh_int : Integrable h μ :=
    (integrable_const M).mono' (hh_m₀.mono hm₀).aestronglyMeasurable (.of_forall hh_le)
  have hind_eq : ∀ {S : Set T} (hS : MeasurableSet S),
      (∫ t in S, h t ∂μ) = ∫ t, μ[S.indicator (fun _ ↦ (1 : ℝ)) | m₀] t • h t ∂μ := fun {S} hS ↦ by
    let indS : T → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hprod_eq : S.indicator h = indS • h := by ext t; by_cases ht : t ∈ S <;> simp [indS, ht]
    have hprod_int : Integrable (indS • h) μ :=
      (hh_int.indicator hS).congr (.of_forall fun t ↦ congrFun hprod_eq t)
    rw [← integral_indicator hS, hprod_eq, ← integral_condExp hm₀]
    exact integral_congr_ae <| condExp_smul_of_aestronglyMeasurable_right (m := m₀)
      ((integrable_const (1 : ℝ)).indicator hS) hprod_int hh_m₀.aestronglyMeasurable
  have hw_int : ∀ S : Set T,
      Integrable (fun t ↦ μ[S.indicator (fun _ ↦ (1 : ℝ)) | m₀] t • h t) μ := fun S ↦
    (integrable_condExp.norm.const_mul M).mono'
      ((stronglyMeasurable_condExp.mono hm₀).aestronglyMeasurable.smul
        (hh_m₀.mono hm₀).aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hh_le t) (norm_nonneg _))
  rw [hind_eq hA, hind_eq hB, ← integral_sub (hw_int A) (hw_int B)]
  let d : T → ℝ := μ[indA | m₀] - μ[indB | m₀]
  have hd_m₀ : StronglyMeasurable[m₀] d :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_condExp
  have hd_int : Integrable d μ := integrable_condExp.sub integrable_condExp
  have hsub_smul : (fun t ↦ μ[indA | m₀] t • h t - μ[indB | m₀] t • h t) =
      fun t ↦ d t • h t := by ext t; simp [d, sub_smul]
  rw [hsub_smul]
  have hdist_eq : dist (hA_lp.toLp (μ[indA | m₀])) (hB_lp.toLp (μ[indB | m₀])) =
      ∫ t, ‖d t‖ ∂(μ.trim hm₀) := by
    let : MeasurableSpace T := m₀
    have hd_lp : MemLp d 1 (@Measure.trim T m₀ mT μ hm₀) := hA_lp.sub hB_lp
    rw [dist_eq_norm, ← MemLp.toLp_sub hA_lp hB_lp, Lp.norm_toLp]
    change (eLpNorm d 1 (μ.trim hm₀)).toReal = ∫ t, ‖d t‖ ∂(μ.trim hm₀)
    rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top hd_lp]
    simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
    exact ENNReal.toReal_ofReal (integral_nonneg fun t ↦ norm_nonneg (d t))
  have hdh_int : Integrable (fun t ↦ d t • h t) μ :=
    ((hw_int A).sub (hw_int B)).congr (.of_forall fun t ↦ by simp [d, indA, indB, sub_smul])
  calc ‖∫ t, d t • h t ∂μ‖ ≤ ∫ t, ‖d t • h t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, M * ‖d t‖ ∂μ := integral_mono hdh_int.norm (hd_int.norm.const_mul M) fun t ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hh_le t) (norm_nonneg _)
    _ = M * ∫ t, ‖d t‖ ∂μ := integral_const_mul M _
    _ = M * ∫ t, ‖d t‖ ∂(μ.trim hm₀) := by rw [integral_trim hm₀ hd_m₀.norm]
    _ = M * dist (hA_lp.toLp (μ[indA | m₀])) (hB_lp.toLp (μ[indB | m₀])) := by rw [hdist_eq]

private lemma exists_dense_partition_seq {T Ω : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] {ℓ : ℕ} (μ : Measure T) [IsFiniteMeasure μ]
    {g : ℕ → T × Ω → CommoditySpace ℓ} (hg_meas : ∀ k, Measurable (g k)) (N : ℕ) :
    ∃ partSeq : ℕ → {P : Fin (N + 1) → Set T // IsMeasurablePartition N P},
      ∀ (P : {P : Fin (N + 1) → Set T // IsMeasurablePartition N P}) (ω : Ω) {M ε : ℝ},
        0 ≤ M → (∀ (j : Fin (N + 1)) (t : T), ‖g 0 (t, ω)‖ ≤ M → ‖g j.1 (t, ω)‖ ≤ M) → 0 < ε →
        ∃ m : ℕ, ∀ j : Fin (N + 1),
          ‖(∫ t in P.1 j, {s : T | ‖g 0 (s, ω)‖ ≤ M}.indicator (fun s ↦ g j.1 (s, ω)) t ∂μ) -
            ∫ t in (partSeq m).1 j,
              {s : T | ‖g 0 (s, ω)‖ ≤ M}.indicator (fun s ↦ g j.1 (s, ω)) t ∂μ‖ < ε := by
  obtain ⟨m₀, hm₀, hm₀_cg, hg_m₀⟩ := exists_countablyGenerated_subalgebra_of_seq hg_meas
  let : MeasurableSpace T := mT
  have : SecondCountableTopology (Lp ℝ 1 (μ.trim hm₀)) := secondCountable_lp_trim hm₀ hm₀_cg μ
  have hmemLp : ∀ (P : {P : Fin (N + 1) → Set T // @IsMeasurablePartition T mT N P})
      (j : Fin (N + 1)), MemLp (μ[(P.1 j).indicator (fun _ ↦ (1 : ℝ)) | m₀]) 1 (μ.trim hm₀) :=
    fun P j ↦ memLp_one_iff_integrable.mpr ((integrable_condExp (μ := μ) (m := m₀)
      (f := (P.1 j).indicator (fun _ ↦ (1 : ℝ)))).trim hm₀ stronglyMeasurable_condExp)
  let toCondLp : {P : Fin (N + 1) → Set T // @IsMeasurablePartition T mT N P} →
      (Fin (N + 1) → Lp ℝ 1 (μ.trim hm₀)) :=
    fun P j ↦ (hmemLp P j).toLp (μ[(P.1 j).indicator (fun _ ↦ (1 : ℝ)) | m₀])
  have : SecondCountableTopology (Fin (N + 1) → Lp ℝ 1 (μ.trim hm₀)) := inferInstance
  have : Nonempty {P : Fin (N + 1) → Set T // @IsMeasurablePartition T mT N P} :=
    nonempty_measurablePartition T N
  have : Nonempty (Set.range toCondLp) := (Set.range_nonempty toCondLp).to_subtype
  let dSeq := TopologicalSpace.denseSeq (Set.range toCondLp)
  have hd_dense := TopologicalSpace.denseRange_denseSeq (Set.range toCondLp)
  let partSeq : ℕ → {P : Fin (N + 1) → Set T // @IsMeasurablePartition T mT N P} :=
    fun m ↦ (dSeq m).2.choose
  have hpart_eq : ∀ m, toCondLp (partSeq m) = (dSeq m).1 := fun m ↦ (dSeq m).2.choose_spec
  refine ⟨partSeq, fun P ω {M ε} hM_nn hbound hε ↦ ?_⟩
  let δ : ℝ := ε / (M + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨m, hm⟩ := hd_dense.exists_dist_lt ⟨toCondLp P, P, rfl⟩ hδ
  rw [Subtype.dist_eq, dist_comm, ← hpart_eq m, dist_pi_lt_iff hδ] at hm
  let S_M : Set T := {s : T | ‖g 0 (s, ω)‖ ≤ M}
  refine ⟨m, fun j ↦ ?_⟩
  let hj_fn : T → CommoditySpace ℓ := S_M.indicator (fun s ↦ g j.1 (s, ω))
  have hhj_m₀ : StronglyMeasurable[m₀] hj_fn := by
    let : MeasurableSpace T := m₀
    have hs0 : Measurable (fun s : T ↦ g 0 (s, ω)) :=
      (hg_m₀ 0).comp (measurable_id.prodMk measurable_const)
    have hsj : Measurable (fun s : T ↦ g j.1 (s, ω)) :=
      (hg_m₀ j.1).comp (measurable_id.prodMk measurable_const)
    exact hsj.stronglyMeasurable.indicator ((continuous_norm.measurable.comp hs0) measurableSet_Iic)
  have hhj_le : ∀ t, ‖hj_fn t‖ ≤ M := fun t ↦ by
    dsimp only [hj_fn]; by_cases ht : t ∈ S_M
    · rw [indicator_of_mem ht]; exact hbound j t ht
    · rw [indicator_of_notMem ht, norm_zero]; exact hM_nn
  calc ‖(∫ t in P.1 j, hj_fn t ∂μ) - ∫ t in (partSeq m).1 j, hj_fn t ∂μ‖
      ≤ M * dist (toCondLp P j) (toCondLp (partSeq m) j) :=
        setIntegral_sub_le_of_condExp_dist hm₀ μ (P.2.1 j) ((partSeq m).2.1 j) hhj_m₀ hhj_le
    _ ≤ M * δ := mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hm j).le) hM_nn
    _ < (M + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one M) hδ
    _ = ε := mul_div_cancel₀ ε (by positivity)
end PartitionReduction

namespace DifferentialInfoEconomy

open scoped Papers.arxiv_1211_0047

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ℓ : ℕ}

/-! ### Aggregate Preferred Correspondence -/

section AggregatePreferredDefs

variable [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)

/-- The aggregate preferred set $\int_T C^X(\cdot, \omega, p)\,d\mu$ in state $\omega \in \Omega$
at price vector $p \in \mathbb{R}^\ell$, defined as the almost-everywhere Aumann integral of the
individual preferred correspondence $t \mapsto C^X(t, \omega, p)$. -/
noncomputable def aggregatePreferredSet (ω : Ω) (p : CommoditySpace ℓ) : Set (CommoditySpace ℓ) :=
  MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.preferredSet t ω p)

/-- Definitional formula for `aggregatePreferredSet`. -/
theorem aggregatePreferredSet_def (ω : Ω) (p : CommoditySpace ℓ) :
    E.aggregatePreferredSet ω p =
      MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.preferredSet t ω p) := by rfl

/-- Membership characterization for `aggregatePreferredSet`. -/
@[simp, grind =] theorem mem_aggregatePreferredSet_iff {ω : Ω} {p y : CommoditySpace ℓ} :
    y ∈ E.aggregatePreferredSet ω p ↔
      ∃ f, MeasureTheory.IsAEIntegrableSelection E.μ (fun t ↦ E.preferredSet t ω p) f ∧
        (∫ t, f t ∂E.μ) = y := by rfl

/-- Under $({\bf A}_2)$ and $p \in \Delta$, every individual fiber $C^X(t, \omega, p)$ is nonempty,
so `aggregatePreferredSet` coincides with the everywhere Aumann integral. -/
theorem aggregatePreferredSet_eq_aumannIntegral (hA2 : E.AssumptionA2) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    E.aggregatePreferredSet ω p =
      MeasureTheory.aumannIntegral E.μ (fun t ↦ E.preferredSet t ω p) :=
  MeasureTheory.aeAumannIntegral_eq_aumannIntegral_of_nonempty
    fun t ↦ E.preferredSet_nonempty hA2 t ω hp

/-- Every bundle in `E.aggregatePreferredSet ω p` belongs to the consumption cone
$\mathbb{R}^\ell_+$. -/
theorem aggregatePreferredSet_subset_consumptionSet (ω : Ω) (p : CommoditySpace ℓ) :
    E.aggregatePreferredSet ω p ⊆ ConsumptionSet ℓ := by
  rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  rw [mem_consumptionSet_iff]; intro h; rw [integral_commoditySpace_apply hf_int h]
  exact integral_nonneg_of_ae (hf_mem.mono fun t ht ↦ ht.2.1 h)

/-- Under $({\bf A}_4)$, `E.aggregatePreferredSet ω p` is convex for all $(\omega, p)$. -/
theorem convex_aggregatePreferredSet (hA4 : E.AssumptionA4) (ω : Ω) (p : CommoditySpace ℓ) :
    Convex ℝ (E.aggregatePreferredSet ω p) :=
  MeasureTheory.convex_aeAumannIntegral (.of_forall fun t ↦ E.convex_preferredSet hA4 t ω p)

end AggregatePreferredDefs

/-! ### Effros Measurability of Budget and Truncation Correspondences -/

section BudgetAndTruncationMeasurability

variable (E : DifferentialInfoEconomy T Ω ℓ)

/-- Under $({\bf A}_1)$, for every $\omega \in \Omega$ and $p \in \Delta$, the budget
correspondence $t \mapsto B(t, \omega, p)$ is Effros measurable in `CommoditySpace ℓ`. -/
theorem isEffrosMeasurable_budgetSet (hA1 : E.AssumptionA1) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun t ↦ E.budgetSet t ω p) := by
  intro U hU
  have heq : SetValuedMap.preimage (fun t ↦ E.budgetSet t ω p) U =
      ⋃ (q : QGrid ℓ) (_ : qVec q ∈ U),
        {t : T | inner ℝ p (qVec q) ≤ inner ℝ p (E.endowment t ω)} := by
    ext t; simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
    refine ⟨fun ⟨x, ⟨hx_cons, hxp⟩, hxU⟩ ↦ ?_, fun ⟨q, hqU, hqp⟩ ↦
      ⟨qVec q, ⟨qVec_mem_consumptionSet q, hqp⟩, hqU⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨q, hqx, hdist⟩ := exists_qVec_le_dist_lt hx_cons hε
    exact ⟨q, hball (Metric.mem_ball.mpr hdist), (inner_le_of_nonneg_of_le hp.1 hqx).trans hxp⟩
  rw [heq]
  have hmeas_a : Measurable (fun t : T ↦ inner ℝ p (E.endowment t ω)) :=
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id').measurable.comp
      (hA1.measurable_endowment_left ω)
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_le measurable_const hmeas_a

/-- Under $({\bf A}_1)$, for every $\omega \in \Omega$ and $p \in \Delta$, the budget
correspondence $B(\cdot, \omega, p) : T \rightrightarrows \mathbb{R}^\ell_+$ is Effros measurable
into `ConsumptionSet ℓ`. -/
theorem isEffrosMeasurable_budgetSet_consumptionSet (hA1 : E.AssumptionA1) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable
      (fun t ↦ Subtype.val ⁻¹' E.budgetSet t ω p : T → Set (ConsumptionSet ℓ)) :=
  isEffrosMeasurable_preimage_consumptionSet (fun _ _ hx ↦ hx.1)
    (E.isEffrosMeasurable_budgetSet hA1 ω hp)

/-- Under $({\bf A}_1)$, for every $\omega \in \Omega$ and $p \in \Delta$, the truncation box
correspondence $t \mapsto X(t, \omega, p)$ is Effros measurable in `CommoditySpace ℓ`. -/
theorem isEffrosMeasurable_truncationBox [NeZero ℓ] (hA1 : E.AssumptionA1) (ω : Ω)
    {p : CommoditySpace ℓ} (_hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun t ↦ E.truncationBox t ω p) := by
  intro U hU
  have heq : SetValuedMap.preimage (fun t ↦ E.truncationBox t ω p) U =
      ⋃ (q : QGrid ℓ) (_ : qVec q ∈ U),
        ⋂ h : Fin ℓ, {t : T | qVec q h ≤ E.endowmentBoundScalar t ω p} := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, exists_prop, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨x, ⟨hx_cons, hxb⟩, hxU⟩ ↦ ?_, fun ⟨q, hqU, hqb⟩ ↦
      ⟨qVec q, ⟨qVec_mem_consumptionSet q, hqb⟩, hqU⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨q, hqx, hdist⟩ := exists_qVec_le_dist_lt hx_cons hε
    exact ⟨q, hball (Metric.mem_ball.mpr hdist), fun h ↦ (hqx h).trans (hxb h)⟩
  rw [heq]
  have hmeas_γ : Measurable (fun t : T ↦ E.endowmentBoundScalar t ω p) :=
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun h _ ↦
      (PiLp.continuous_apply 2 _ h).measurable.comp (hA1.measurable_endowment_left ω)
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const hmeas_γ

/-- Under $({\bf A}_1)$, for every $\omega \in \Omega$ and $p \in \Delta$, the truncation box
correspondence $X(\cdot, \omega, p) : T \rightrightarrows \mathbb{R}^\ell_+$ is Effros measurable
into `ConsumptionSet ℓ`. -/
theorem isEffrosMeasurable_truncationBox_consumptionSet [NeZero ℓ] (hA1 : E.AssumptionA1) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable
      (fun t ↦ Subtype.val ⁻¹' E.truncationBox t ω p : T → Set (ConsumptionSet ℓ)) :=
  isEffrosMeasurable_preimage_consumptionSet (fun _ _ hx ↦ hx.1)
    (E.isEffrosMeasurable_truncationBox hA1 ω hp)

end BudgetAndTruncationMeasurability

/-! ### Explicit Joint Castaing Sequence for `preferredSet` and Compactness -/

section PreferredCastaingAndCompactness
section AuxNoNeZero
variable (E : DifferentialInfoEconomy T Ω ℓ)
private noncomputable def indirectUtilityTerm (t : T) (ω : Ω) (p : CommoditySpace ℓ)
    (q : QGrid ℓ) : ℝ := by
  classical
  exact if inner ℝ p (qVec q) ≤ inner ℝ p (E.endowment t ω) then E.utility t ω (qVec q)
    else E.utility t ω 0
private noncomputable def indirectUtility (t : T) (ω : Ω) (p : CommoditySpace ℓ) : ℝ :=
  ⨆ q : QGrid ℓ, E.indirectUtilityTerm t ω p q
private lemma indirectUtilityTerm_mem_image_budgetSet (t : T) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) (q : QGrid ℓ) :
    E.indirectUtilityTerm t ω p q ∈ E.utility t ω '' E.budgetSet t ω p := by
  dsimp only [indirectUtilityTerm]; split_ifs with hle
  · exact ⟨qVec q, ⟨qVec_mem_consumptionSet q, hle⟩, rfl⟩
  · exact ⟨0, E.zero_mem_budgetSet t ω hp.1, rfl⟩
private lemma measurable_indirectUtility_prod (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (p : CommoditySpace ℓ) : Measurable (fun z : T × Ω ↦ E.indirectUtility z.1 z.2 p) := by
  refine Measurable.iSup fun q ↦ ?_; classical
  exact Measurable.ite (measurableSet_le measurable_const
    ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id').measurable.comp hA1.1))
    (hA2.1 (qVec q) (qVec_mem_consumptionSet q)) (hA2.1 0 (zero_mem_consumptionSet ℓ))
private lemma integrable_sum_endowment (ω : Ω) :
    Integrable (fun t ↦ ∑ h : Fin ℓ, E.endowment t ω h) E.μ :=
  integrable_finsetSum Finset.univ fun h _ ↦ (coordCLM h).integrable_comp (E.endowment_integrable ω)
end AuxNoNeZero

variable [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
private lemma exists_strict_upper_step {t : T} {ω : Ω} {p y : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) (hy_box : y ∈ E.truncationBox t ω p)
    (hyb : y < E.endowmentBoundVec t ω p) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ E.truncationBox t ω p, y < z ∧ dist y z < ε := by
  let b := E.endowmentBoundVec t ω p; let lam : ℝ := min (1 / 2) (ε / (2 * (‖b - y‖ + 1)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hε (by positivity))
  have hlam_lt : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z : CommoditySpace ℓ := (1 - lam) • y + lam • b
  have hz_box : z ∈ E.truncationBox t ω p :=
    E.convex_truncationBox t ω p hy_box (E.endowmentBoundVec_mem_truncationBox t ω hp)
      (sub_nonneg.mpr hlam_lt.le) hlam_pos.le (sub_add_cancel 1 lam)
  have hsub_eq : z - y = lam • (b - y) := by dsimp only [z]; module
  obtain ⟨h₀, hh₀⟩ := exists_coord_pos_of_pos (sub_pos.mpr hyb)
  have hyz_lt : y < z := sub_pos.mp <| hsub_eq ▸ pos_iff_mem_consumptionSet_and_ne_zero.mpr
    ⟨smul_mem_consumptionSet hlam_pos.le
      (pos_iff_mem_consumptionSet_and_ne_zero.mp (sub_pos.mpr hyb)).1,
      fun h0 ↦ (mul_pos hlam_pos hh₀).ne' (by simp [h0] : (lam • (b - y)) h₀ = 0)⟩
  refine ⟨z, hz_box, hyz_lt, ?_⟩
  rw [dist_comm, dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg hlam_pos.le]
  exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity)))).trans
    ((by field_simp : (ε / (2 * (‖b - y‖ + 1))) * (‖b - y‖ + 1) = ε / 2).trans_lt
      (half_lt_self hε))
private lemma bddAbove_range_indirectUtilityTerm (hA2 : E.AssumptionA2) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    BddAbove (Set.range (E.indirectUtilityTerm t ω p)) := by
  obtain ⟨y₀, hy₀⟩ := E.demandSet_nonempty hA2 t ω hp
  refine ⟨E.utility t ω y₀, fun _ ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨x, hxB, heq⟩ := E.indirectUtilityTerm_mem_image_budgetSet t ω hp q
  exact hq ▸ heq ▸ hy₀.2.2 x hxB
private lemma indirectUtility_eq_sSup {t : T} {ω : Ω} {p : CommoditySpace ℓ}
    (hA2 : E.AssumptionA2) (hp : p ∈ PriceSimplex ℓ) :
    E.indirectUtility t ω p = sSup (E.utility t ω '' E.budgetSet t ω p) := by
  obtain ⟨y₀, hy₀⟩ := E.demandSet_nonempty hA2 t ω hp
  have hbdd_B : BddAbove (E.utility t ω '' E.budgetSet t ω p) :=
    ⟨E.utility t ω y₀, fun _ ⟨x, hxB, hx⟩ ↦ hx ▸ hy₀.2.2 x hxB⟩
  refine le_antisymm (ciSup_le fun q ↦
    le_csSup hbdd_B (E.indirectUtilityTerm_mem_image_budgetSet t ω hp q))
    (csSup_le ((E.budgetSet_nonempty t ω p).image _) fun _ ⟨x, hxB, hx⟩ ↦ hx ▸ ?_)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hA2.2 t ω) x hxB.1 η hη
  obtain ⟨q, hqx, hdist⟩ := exists_qVec_le_dist_lt hxB.1 hδ
  have hterm : E.indirectUtilityTerm t ω p q = E.utility t ω (qVec q) := by
    dsimp only [indirectUtilityTerm]
    exact ite_eq_left ((inner_le_of_nonneg_of_le hp.1 hqx).trans hxB.2)
  have hlt := abs_sub_lt_iff.mp (hcont (qVec q) (qVec_mem_consumptionSet q) hdist)
  have hle_sup : E.utility t ω (qVec q) ≤ E.indirectUtility t ω p :=
    hterm ▸ le_ciSup (E.bddAbove_range_indirectUtilityTerm hA2 t ω hp) q
  linarith
private lemma mem_upperContourBudgetSet_iff_indirectUtility_le (hA2 : E.AssumptionA2) (t : T)
    (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {y : CommoditySpace ℓ}
    (hy : y ∈ ConsumptionSet ℓ) :
    y ∈ E.upperContourBudgetSet t ω p ↔ E.indirectUtility t ω p ≤ E.utility t ω y := by
  refine ⟨fun hyC ↦ ciSup_le fun q ↦ ?_, fun hle ↦ ⟨hy, fun x hxB ↦ ?_⟩⟩
  · obtain ⟨x, hxB, heq⟩ := E.indirectUtilityTerm_mem_image_budgetSet t ω hp q
    exact heq ▸ hyC.2 x hxB
  · rw [E.indirectUtility_eq_sSup hA2 hp] at hle
    obtain ⟨y₀, hy₀⟩ := E.demandSet_nonempty hA2 t ω hp
    have hbdd_B : BddAbove (E.utility t ω '' E.budgetSet t ω p) :=
      ⟨E.utility t ω y₀, fun _ ⟨z, hzB, hz⟩ ↦ hz ▸ hy₀.2.2 z hzB⟩
    exact (le_csSup hbdd_B ⟨x, hxB, rfl⟩).trans hle
private lemma measurable_endowmentBoundScalar_prod (hA1 : E.AssumptionA1)
    (p : CommoditySpace ℓ) : Measurable (fun z : T × Ω ↦ E.endowmentBoundScalar z.1 z.2 p) :=
  measurable_const.mul <| Finset.measurable_sum Finset.univ fun h _ ↦
    (PiLp.continuous_apply 2 _ h).measurable.comp hA1.1
private lemma measurable_endowmentBoundVec_prod (hA1 : E.AssumptionA1) (p : CommoditySpace ℓ) :
    Measurable (fun z : T × Ω ↦ E.endowmentBoundVec z.1 z.2 p) :=
  (PiLp.continuous_toLp 2 _).measurable.comp <|
    Measurable.of_eval fun _ ↦ E.measurable_endowmentBoundScalar_prod hA1 p

private lemma exists_joint_castaing_preferredSet (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    ∃ g : ℕ → T × Ω → CommoditySpace ℓ,
      (∀ z : T × Ω, g 0 z = E.endowmentBoundVec z.1 z.2 p) ∧ (∀ k, Measurable (g k)) ∧
      (∀ k (z : T × Ω), g k z ∈ E.preferredSet z.1 z.2 p) ∧
      ∀ (t : T) (ω : Ω), E.preferredSet t ω p = closure (Set.range fun k ↦ g k (t, ω)) := by
  classical
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat (QGrid ℓ)
  let g : ℕ → T × Ω → CommoditySpace ℓ := fun k z ↦ match k with
    | 0 => E.endowmentBoundVec z.1 z.2 p
    | m + 1 =>
      if qVec (eQ m) ≤ E.endowmentBoundVec z.1 z.2 p ∧
          E.indirectUtility z.1 z.2 p < E.utility z.1 z.2 (qVec (eQ m)) then
        qVec (eQ m)
      else E.endowmentBoundVec z.1 z.2 p
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    cases k with
    | zero => exact E.measurable_endowmentBoundVec_prod hA1 p
    | succ m =>
      have heq : {z : T × Ω | qVec (eQ m) ≤ E.endowmentBoundVec z.1 z.2 p} =
          ⋂ h : Fin ℓ, {z : T × Ω | qVec (eQ m) h ≤ E.endowmentBoundScalar z.1 z.2 p} := by
        ext z; simp [LE.le]
      have hS₁ := heq ▸ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (E.measurable_endowmentBoundScalar_prod hA1 p)
      have hS₂ := measurableSet_lt (E.measurable_indirectUtility_prod hA1 hA2 p)
        (hA2.1 (qVec (eQ m)) (qVec_mem_consumptionSet (eQ m)))
      exact Measurable.ite (hS₁.inter hS₂) measurable_const
        (E.measurable_endowmentBoundVec_prod hA1 p)
  have hg_mem : ∀ k (z : T × Ω), g k z ∈ E.preferredSet z.1 z.2 p := fun k z ↦ by
    cases k with
    | zero => exact E.endowmentBoundVec_mem_preferredSet hA3 z.1 z.2 hp
    | succ m =>
      dsimp only [g]; split_ifs with hcond
      · exact ⟨(E.mem_upperContourBudgetSet_iff_indirectUtility_le hA2 z.1 z.2 hp
          (qVec_mem_consumptionSet (eQ m))).mpr hcond.2.le,
          qVec_mem_consumptionSet (eQ m), hcond.1⟩
      · exact E.endowmentBoundVec_mem_preferredSet hA3 z.1 z.2 hp
  refine ⟨g, fun _ ↦ rfl, hg_meas, hg_mem, fun t ω ↦ ?_⟩
  refine Subset.antisymm (fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    ((E.isCompact_preferredSet hA2 t ω p).isClosed.closure_subset_iff.mpr <|
      Set.range_subset_iff.mpr fun k ↦ hg_mem k (t, ω))
  rcases eq_or_lt_of_le hy.2.2 with rfl | hyb
  · exact ⟨g 0 (t, ω), ⟨0, rfl⟩, by simp [g, hε]⟩
  · obtain ⟨z, hz_box, hyz_lt, hdist_yz⟩ := E.exists_strict_upper_step hp hy.2 hyb (half_pos hε)
    have hv_lt : E.indirectUtility t ω p < E.utility t ω z :=
      ((E.mem_upperContourBudgetSet_iff_indirectUtility_le hA2 t ω hp hy.2.1).mp hy.1).trans_lt
        (hA3.utility_lt_of_lt hy.2.1 hyz_lt)
    obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousOn_iff.mp (hA2.2 t ω) z hz_box.1
      (E.utility t ω z - E.indirectUtility t ω p) (sub_pos.mpr hv_lt)
    obtain ⟨q, hqz, hq_dist⟩ := exists_qVec_le_dist_lt hz_box.1 (lt_min hδ₀ (half_pos hε))
    obtain ⟨m, rfl⟩ := heQ q
    have hlt_u : E.indirectUtility t ω p < E.utility t ω (qVec (eQ m)) := by
      have habs := abs_sub_lt_iff.mp (hcont (qVec (eQ m)) (qVec_mem_consumptionSet _)
        (hq_dist.trans_le (min_le_left _ _)))
      linarith
    have hgm : g (m + 1) (t, ω) = qVec (eQ m) := by
      dsimp only [g]; exact ite_eq_left ⟨hqz.trans hz_box.2, hlt_u⟩
    refine ⟨g (m + 1) (t, ω), ⟨m + 1, rfl⟩, hgm ▸ (dist_triangle y z _).trans_lt ?_⟩
    exact (add_lt_add hdist_yz (by rw [dist_comm]; exact hq_dist.trans_le (min_le_right _ _)))
      |>.trans_eq (add_halves ε)

/-- Under $({\bf A}_1)$–$({\bf A}_3)$ and $p \in \Delta$, the preferred correspondence
$(t, \omega) \mapsto C^X(t, \omega, p)$ is jointly Effros measurable on $T \times \Omega$. -/
theorem isEffrosMeasurable_preferredSet_prod (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun z : T × Ω ↦ E.preferredSet z.1 z.2 p) := by
  obtain ⟨g, -, hg_meas, -, hg_dense⟩ := E.exists_joint_castaing_preferredSet hA1 hA2 hA3 hp
  exact isEffrosMeasurable_of_castaing_seq hg_meas fun z ↦ hg_dense z.1 z.2

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $\omega \in \Omega$ and $p \in \Delta$, the
preferred correspondence $t \mapsto C^X(t, \omega, p)$ is Effros measurable in `CommoditySpace ℓ`.
-/
theorem isEffrosMeasurable_preferredSet (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun t ↦ E.preferredSet t ω p) := fun U hU ↦
  (measurable_id.prodMk measurable_const)
    (E.isEffrosMeasurable_preferredSet_prod hA1 hA2 hA3 hp U hU)

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $\omega \in \Omega$ and $p \in \Delta$, the
preferred correspondence $C^X(\cdot, \omega, p) : T \rightrightarrows \mathbb{R}^\ell_+$ is Effros
measurable into `ConsumptionSet ℓ`. -/
theorem isEffrosMeasurable_preferredSet_consumptionSet (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable
      (fun t ↦ Subtype.val ⁻¹' E.preferredSet t ω p : T → Set (ConsumptionSet ℓ)) :=
  isEffrosMeasurable_preimage_consumptionSet (fun _ _ hx ↦ hx.2.1)
    (E.isEffrosMeasurable_preferredSet hA1 hA2 hA3 ω hp)

private lemma integrable_endowmentBoundVec (ω : Ω) (p : CommoditySpace ℓ) :
    Integrable (fun t ↦ E.endowmentBoundVec t ω p) E.μ := by
  let ones : CommoditySpace ℓ := WithLp.toLp 2 (fun _ : Fin ℓ ↦ (1 : ℝ))
  have heq : (fun t ↦ E.endowmentBoundVec t ω p) =
      fun t ↦ E.endowmentBoundScalar t ω p • ones := by ext t h; simp [ones]
  exact heq ▸ ((E.integrable_sum_endowment ω).const_mul (minPrice p)⁻¹).smul_const ones

private lemma norm_le_endowmentBoundVec_of_mem_truncationBox {t : T} {ω : Ω}
    {p y : CommoditySpace ℓ} (hy : y ∈ E.truncationBox t ω p) :
    ‖y‖ ≤ ‖E.endowmentBoundVec t ω p‖ :=
  norm_le_of_mem_consumptionSet_of_le hy.1 hy.2

private lemma nonempty_and_isCompact_aggregatePreferredSet (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    (E.aggregatePreferredSet ω p).Nonempty ∧ IsCompact (E.aggregatePreferredSet ω p) := by
  rw [E.aggregatePreferredSet_eq_aumannIntegral hA2 ω hp]
  exact MeasureTheory.nonempty_and_isCompact_aumannIntegral
    (fun t ↦ E.preferredSet_nonempty hA2 t ω hp)
    (.of_forall fun t ↦ (E.isCompact_preferredSet hA2 t ω p).isClosed)
    (E.isEffrosMeasurable_preferredSet hA1 hA2 hA3 ω hp)
    ⟨fun t ↦ ‖E.endowmentBoundVec t ω p‖, (E.integrable_endowmentBoundVec ω p).norm,
      .of_forall fun _ _ hy ↦ E.norm_le_endowmentBoundVec_of_mem_truncationBox hy.2⟩

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $\omega \in \Omega$ and $p \in \Delta$, the
aggregate preferred set $\int_T C^X(\cdot, \omega, p)\,d\mu$ is nonempty. -/
theorem aggregatePreferredSet_nonempty (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    (E.aggregatePreferredSet ω p).Nonempty :=
  (E.nonempty_and_isCompact_aggregatePreferredSet hA1 hA2 hA3 ω hp).1

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $\omega \in \Omega$ and $p \in \Delta$, the
aggregate preferred set $\int_T C^X(\cdot, \omega, p)\,d\mu$ is compact in `CommoditySpace ℓ`. -/
theorem isCompact_aggregatePreferredSet (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    IsCompact (E.aggregatePreferredSet ω p) :=
  (E.nonempty_and_isCompact_aggregatePreferredSet hA1 hA2 hA3 ω hp).2

/-- Bundled aggregate preferred correspondence
$(\omega, p) \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ from $\Omega \times \Delta$ into
$\mathscr{K}_0(\mathbb{R}^\ell)$. -/
noncomputable def aggregatePreferredCompacts (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (q : Ω × PriceSimplex ℓ) :
    TopologicalSpace.NonemptyCompacts (CommoditySpace ℓ) where
  carrier := E.aggregatePreferredSet q.1 q.2.1
  isCompact' := E.isCompact_aggregatePreferredSet hA1 hA2 hA3 q.1 q.2.2
  nonempty' := E.aggregatePreferredSet_nonempty hA1 hA2 hA3 q.1 q.2.2

/-- Definitional carrier formula for `aggregatePreferredCompacts`. -/
@[simp, grind =] theorem coe_aggregatePreferredCompacts (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (q : Ω × PriceSimplex ℓ) :
    (E.aggregatePreferredCompacts hA1 hA2 hA3 q : Set (CommoditySpace ℓ)) =
      E.aggregatePreferredSet q.1 q.2.1 := by rfl

/-- Bundled aggregate preferred correspondence
$(\omega, p) \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ from $\Omega \times \Delta$ into
$\mathscr{K}_0(\mathbb{R}^\ell_+)$ (`ConsumptionSet ℓ`). -/
noncomputable def aggregatePreferredConsumptionCompacts (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (q : Ω × PriceSimplex ℓ) :
    TopologicalSpace.NonemptyCompacts (ConsumptionSet ℓ) where
  carrier := Subtype.val ⁻¹' E.aggregatePreferredSet q.1 q.2.1
  isCompact' := (isClosed_consumptionSet ℓ).isClosedEmbedding_subtypeVal.isCompact_preimage
    (E.isCompact_aggregatePreferredSet hA1 hA2 hA3 q.1 q.2.2)
  nonempty' := by
    obtain ⟨y, hy⟩ := E.aggregatePreferredSet_nonempty hA1 hA2 hA3 q.1 q.2.2
    exact ⟨⟨y, E.aggregatePreferredSet_subset_consumptionSet q.1 q.2.1 hy⟩, hy⟩

/-- Definitional carrier formula for `aggregatePreferredConsumptionCompacts`. -/
@[simp, grind =] theorem coe_aggregatePreferredConsumptionCompacts (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (q : Ω × PriceSimplex ℓ) :
    (E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3 q : Set (ConsumptionSet ℓ)) =
      Subtype.val ⁻¹' E.aggregatePreferredSet q.1 q.2.1 := by rfl

/-- Pushing `aggregatePreferredConsumptionCompacts` forward along the inclusion
$\mathbb{R}^\ell_+ \hookrightarrow \mathbb{R}^\ell$ recovers `aggregatePreferredCompacts`. -/
@[simp] theorem map_aggregatePreferredConsumptionCompacts (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (q : Ω × PriceSimplex ℓ) :
    (E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3 q).map Subtype.val
      continuous_subtype_val = E.aggregatePreferredCompacts hA1 hA2 hA3 q := by
  ext1
  rw [NonemptyCompacts.coe_map, coe_aggregatePreferredConsumptionCompacts,
    coe_aggregatePreferredCompacts, Subtype.image_preimage_coe,
    inter_eq_right.mpr (E.aggregatePreferredSet_subset_consumptionSet q.1 q.2.1)]

end PreferredCastaingAndCompactness

/-! ### Hausdorff Continuity of the Aggregate Preferred Correspondence in Prices -/

section PriceContinuity

variable [NeZero ℓ]

private lemma exists_pos_lower_bound_minPrice {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    {pSeq : ℕ → CommoditySpace ℓ} (hpSeq : ∀ n, pSeq n ∈ PriceSimplex ℓ)
    (hlim : Tendsto pSeq atTop (𝓝 p)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ minPrice p ∧ ∀ n, c ≤ minPrice (pSeq n) := by
  have hp_pos : 0 < minPrice p := minPrice_pos hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (tendsto_order.mp (continuous_minPrice.continuousAt.tendsto.comp hlim)).1
      (minPrice p / 2) (half_lt_self hp_pos) |>.mono fun _ hn ↦ hn.le
  let S : Finset ℝ := insert (minPrice p / 2) ((Finset.range N).image fun n ↦ minPrice (pSeq n))
  let c : ℝ := S.inf' (Finset.insert_nonempty _ _) id
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact half_pos hp_pos
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx_img; exact minPrice_pos (hpSeq n)
  refine ⟨c, hc_pos,
    (Finset.inf'_le id (Finset.mem_insert_self _ _)).trans (half_le_self hp_pos.le), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  · exact (Finset.inf'_le id (Finset.mem_insert_self _ _)).trans (hN n (Nat.le_of_not_lt hn))

variable (E : DifferentialInfoEconomy T Ω ℓ)

/-- Pointwise Kuratowski upper semicontinuity of $p \mapsto C^X(t, \omega, p)$ along sequences in
$\Delta$. -/
theorem seqSetLimsup_preferredSet_subset (hA2 : E.AssumptionA2) (t : T) (ω : Ω)
    {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {pSeq : ℕ → CommoditySpace ℓ}
    (hpSeq : ∀ n, pSeq n ∈ PriceSimplex ℓ) (hlim : Tendsto pSeq atTop (𝓝 p)) :
    seqSetLimsup (fun n ↦ E.preferredSet t ω (pSeq n)) ⊆ E.preferredSet t ω p := by
  intro x hx
  obtain ⟨φ, xSeq, hφ_mono, hx_lim, hx_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hx
  have hp_sub : Tendsto (pSeq ∘ φ) atTop (𝓝[PriceSimplex ℓ] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim.comp hφ_mono.tendsto_atTop, .of_forall fun k ↦ hpSeq (φ k)⟩
  have hγ_lim := (E.continuousOn_endowmentBoundScalar t ω p hp).tendsto.comp hp_sub
  have hx_cons : x ∈ ConsumptionSet ℓ :=
    (isClosed_consumptionSet ℓ).mem_of_tendsto hx_lim (.of_forall fun k ↦ (hx_mem k).2.1)
  have hx_box : x ∈ E.truncationBox t ω p := ⟨hx_cons, fun h ↦ le_of_tendsto_of_tendsto
    ((PiLp.continuous_apply 2 _ h).continuousAt.tendsto.comp hx_lim)
    hγ_lim (.of_forall fun k ↦ (hx_mem k).2.2 h)⟩
  refine ⟨⟨hx_cons, fun z hzB ↦ ?_⟩, hx_box⟩
  by_contra! hlt
  rcases eq_or_ne (E.endowment t ω) 0 with ha0 | ha_ne
  · have hγ0 : E.endowmentBoundScalar t ω p = 0 := by rw [E.endowmentBoundScalar_def]; simp [ha0]
    have hx0 : x = 0 := by ext h; exact le_antisymm ((hx_box.2 h).trans_eq hγ0) (hx_cons h)
    have hz_box : z ∈ E.truncationBox t ω p := E.budgetSet_subset_truncationBox t ω hp hzB
    have hz0 : z = 0 := by ext h; exact le_antisymm ((hz_box.2 h).trans_eq hγ0) (hzB.1 h)
    exact lt_irrefl _ (hx0 ▸ hz0 ▸ hlt)
  · obtain ⟨h₀, hh₀⟩ := exists_coord_pos_of_pos
      (pos_iff_mem_consumptionSet_and_ne_zero.mpr ⟨E.endowment_mem t ω, ha_ne⟩)
    have hpa_pos : 0 < inner ℝ p (E.endowment t ω) := by
      rw [inner_commoditySpace_eq_sum]
      exact lt_of_lt_of_le (mul_pos (hp.2.1 h₀) hh₀)
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp.1 i) (E.endowment_nonneg t ω i))
          (Finset.mem_univ h₀))
    let zSeq : ℕ → CommoditySpace ℓ := fun n ↦ ((n : ℝ) / ((n : ℝ) + 1)) • z
    have hzSeq_cons : ∀ n, zSeq n ∈ ConsumptionSet ℓ :=
      fun n ↦ smul_mem_consumptionSet (by positivity) hzB.1
    have hzSeq_lim : Tendsto zSeq atTop (𝓝 z) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).smul_const z
    have hu_zSeq := (hA2.2 t ω z hzB.1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hzSeq_lim, .of_forall hzSeq_cons⟩)
    obtain ⟨n₀, hy_util⟩ := ((tendsto_order.mp hu_zSeq).1 _ hlt).exists
    let y : CommoditySpace ℓ := zSeq n₀
    have hpy_lt : inner ℝ p y < inner ℝ p (E.endowment t ω) := by
      dsimp only [y, zSeq]; rw [inner_smul_right]
      have hfrac_lt : (n₀ : ℝ) / ((n₀ : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (lt_add_one _)
      have hpz_nn : 0 ≤ inner ℝ p z := by
        rw [inner_commoditySpace_eq_sum]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (hzB.1 i)
      rcases eq_or_lt_of_le hpz_nn with hpz0 | hpz_pos
      · simpa [← hpz0] using hpa_pos
      · exact (mul_lt_of_lt_one_left hpz_pos hfrac_lt).trans_le hzB.2
    have hp_phi := hlim.comp hφ_mono.tendsto_atTop
    have hpy_ev : ∀ᶠ k in atTop,
        inner ℝ (pSeq (φ k)) y ≤ inner ℝ (pSeq (φ k)) (E.endowment t ω) := by
      have h1 := (Continuous.inner (𝕜 := ℝ) continuous_id'
        (continuous_const (y := y))).continuousAt.tendsto.comp hp_phi
      have h2 := (Continuous.inner (𝕜 := ℝ) continuous_id'
        (continuous_const (y := E.endowment t ω))).continuousAt.tendsto.comp hp_phi
      exact (tendsto_order.mp (h2.sub h1)).1 0 (sub_pos.mpr hpy_lt) |>.mono fun _ hk ↦
        (sub_pos.mp hk).le
    have hu_lim := (hA2.2 t ω x hx_cons).tendsto.comp <|
      tendsto_nhdsWithin_iff.mpr ⟨hx_lim, .of_forall fun k ↦ (hx_mem k).2.1⟩
    exact hy_util.not_ge
      (ge_of_tendsto hu_lim (hpy_ev.mono fun k hk ↦ (hx_mem k).1.2 y ⟨hzSeq_cons n₀, hk⟩))

/-- Pointwise Kuratowski lower semicontinuity of $p \mapsto C^X(t, \omega, p)$ along sequences in
$\Delta$. -/
theorem subset_seqSetLiminf_preferredSet (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (t : T)
    (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {pSeq : ℕ → CommoditySpace ℓ}
    (hpSeq : ∀ n, pSeq n ∈ PriceSimplex ℓ) (hlim : Tendsto pSeq atTop (𝓝 p)) :
    E.preferredSet t ω p ⊆ seqSetLiminf (fun n ↦ E.preferredSet t ω (pSeq n)) := by
  intro d hd
  have hγ_lim := (E.continuousOn_endowmentBoundScalar t ω p hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, .of_forall hpSeq⟩)
  rcases eq_or_lt_of_le hd.2.2 with rfl | hlt_b
  · exact mem_seqSetLiminf_iff_exists_tendsto.mpr ⟨fun n ↦ E.endowmentBoundVec t ω (pSeq n),
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ ↦ hγ_lim),
      .of_forall fun n ↦ E.endowmentBoundVec_mem_preferredSet hA3 t ω (hpSeq n)⟩
  · rw [mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt]; intro ε hε
    obtain ⟨d', hd'_box, hdd'_lt, hdist_dd'⟩ :=
      E.exists_strict_upper_step hp hd.2 hlt_b (half_pos hε)
    have hu_strict : E.utility t ω d < E.utility t ω d' := hA3.utility_lt_of_lt hd.2.1 hdd'_lt
    let dSeq : ℕ → CommoditySpace ℓ := fun n ↦
      WithLp.toLp 2 (fun h : Fin ℓ ↦ min (d' h) (E.endowmentBoundScalar t ω (pSeq n)))
    have hdSeq_box : ∀ n, dSeq n ∈ E.truncationBox t ω (pSeq n) := fun n ↦
      ⟨fun h ↦ le_min (hd'_box.1 h) (E.endowmentBoundScalar_nonneg t ω (hpSeq n).1),
        fun _ ↦ min_le_right _ _⟩
    have hdSeq_lim : Tendsto dSeq atTop (𝓝 d') := by
      have hd'_eq : d' = WithLp.toLp 2
          (fun h : Fin ℓ ↦ min (d' h) (E.endowmentBoundScalar t ω p)) := by
        ext h; exact (min_eq_left (hd'_box.2 h)).symm
      exact hd'_eq ▸ (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun _ ↦ tendsto_const_nhds.min hγ_lim)
    have hdSeq_ev_mem : ∀ᶠ n in atTop, dSeq n ∈ E.preferredSet t ω (pSeq n) := by
      by_contra hnot
      obtain ⟨φ, hφ_mono, hφ_not⟩ :=
        Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
      have hex_z : ∀ k, ∃ z ∈ E.budgetSet t ω (pSeq (φ k)),
          E.utility t ω (dSeq (φ k)) < E.utility t ω z := fun k ↦ by
        have hnotC : dSeq (φ k) ∉ E.upperContourBudgetSet t ω (pSeq (φ k)) :=
          fun hC ↦ hφ_not k ⟨hC, hdSeq_box (φ k)⟩
        rw [mem_upperContourBudgetSet_iff, not_and] at hnotC
        have hnot_all := hnotC (hdSeq_box (φ k)).1; push Not at hnot_all; exact hnot_all
      choose z hzB hz_gt using hex_z
      obtain ⟨c, hc_pos, -, hc_seq⟩ := exists_pos_lower_bound_minPrice hp
        (fun k ↦ hpSeq (φ k)) (hlim.comp hφ_mono.tendsto_atTop)
      let R : ℝ := Real.sqrt ℓ * (c⁻¹ * ∑ i : Fin ℓ, E.endowment t ω i)
      have hz_bdd : ∀ k, z k ∈ Metric.closedBall (0 : CommoditySpace ℓ) R := fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hbox := E.budgetSet_subset_truncationBox t ω (hpSeq (φ k)) (hzB k)
        have hγ_le : E.endowmentBoundScalar t ω (pSeq (φ k)) ≤
            c⁻¹ * ∑ i : Fin ℓ, E.endowment t ω i :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hc_seq k))
            (Finset.sum_nonneg fun i _ ↦ E.endowment_nonneg t ω i)
        exact (norm_le_of_mem_consumptionSet_of_le hbox.1 fun h ↦ (hbox.2 h).trans hγ_le).trans_eq
          (norm_const_toLp_of_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le)
            (Finset.sum_nonneg fun i _ ↦ E.endowment_nonneg t ω i)))
      obtain ⟨z₀, -, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_closedBall (0 : CommoditySpace ℓ) R).isSeqCompact hz_bdd
      have hz₀_cons : z₀ ∈ ConsumptionSet ℓ :=
        (isClosed_consumptionSet ℓ).mem_of_tendsto hψ_lim (.of_forall fun r ↦ (hzB (ψ r)).1)
      have hp_psi := hlim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
      have ha_inner := (Continuous.inner (𝕜 := ℝ) continuous_id'
        (continuous_const (y := E.endowment t ω))).continuousAt.tendsto.comp hp_psi
      have hz₀_bud : z₀ ∈ E.budgetSet t ω p := ⟨hz₀_cons, le_of_tendsto_of_tendsto
        ((continuous_inner (𝕜 := ℝ)).continuousAt.tendsto.comp (hp_psi.prodMk_nhds hψ_lim)) ha_inner
        (.of_forall fun r ↦ (hzB (ψ r)).2)⟩
      have hu_d' := (hA2.2 t ω d' hd'_box.1).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hdSeq_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop),
          .of_forall fun r ↦ (hdSeq_box _).1⟩
      have hu_z₀ := (hA2.2 t ω z₀ hz₀_cons).tendsto.comp <|
        tendsto_nhdsWithin_iff.mpr ⟨hψ_lim, .of_forall fun r ↦ (hzB (ψ r)).1⟩
      exact (hu_strict.trans_le
        (le_of_tendsto_of_tendsto hu_d' hu_z₀ (.of_forall fun r ↦ (hz_gt (ψ r)).le))).not_ge
        (hd.1.2 z₀ hz₀_bud)
    have hdSeq_near : ∀ᶠ n in atTop, dist d' (dSeq n) < ε / 2 :=
      (Metric.tendsto_nhds.mp hdSeq_lim (ε / 2) (half_pos hε)).mono fun _ hn ↦ by rwa [dist_comm]
    filter_upwards [hdSeq_ev_mem, hdSeq_near] with n hn_mem hn_dist
    exact ⟨⟨dSeq n, hn_mem⟩, (Metric.infDist_le_dist_of_mem hn_mem).trans_lt <|
      (dist_triangle d d' (dSeq n)).trans_lt
        ((add_lt_add hdist_dd' hn_dist).trans_eq (add_halves ε))⟩

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for each state $\omega \in \Omega$, the bundled map
$p \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ into $\mathscr{K}_0(\mathbb{R}^\ell)$ is continuous
on $\Delta$. -/
theorem continuous_aggregatePreferredCompacts_right (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (ω : Ω) :
    Continuous (fun p : PriceSimplex ℓ ↦ E.aggregatePreferredCompacts hA1 hA2 hA3 (ω, p)) := by
  refine continuous_iff_seqContinuous.mpr fun pSeq p hlim ↦ ?_
  have hlim_val := continuous_subtype_val.continuousAt.tendsto.comp hlim
  obtain ⟨c, hc_pos, -, hc_seq⟩ := exists_pos_lower_bound_minPrice p.2 (fun n ↦ (pSeq n).2) hlim_val
  let ξ : T → ℝ := fun t ↦ Real.sqrt ℓ * (c⁻¹ * ∑ h : Fin ℓ, E.endowment t ω h)
  have hξ_int : Integrable ξ E.μ :=
    ((E.integrable_sum_endowment ω).const_mul c⁻¹).const_mul (Real.sqrt ℓ)
  have hbdd_n : ∀ n t, ∀ y ∈ E.preferredSet t ω (pSeq n), ‖y‖ ≤ ξ t := fun n t y hy ↦ by
    have hγ_le : E.endowmentBoundScalar t ω (pSeq n) ≤ c⁻¹ * ∑ h : Fin ℓ, E.endowment t ω h :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hc_seq n))
        (Finset.sum_nonneg fun h _ ↦ E.endowment_nonneg t ω h)
    exact (E.norm_le_endowmentBoundVec_of_mem_truncationBox hy.2).trans <|
      (norm_const_toLp_of_nonneg (E.endowmentBoundScalar_nonneg t ω (pSeq n).2.1)).trans_le
        (mul_le_mul_of_nonneg_left hγ_le (Real.sqrt_nonneg ℓ))
  let R : ℝ := ∫ t, ξ t ∂E.μ
  have hsub_ball : ∀ n,
      (E.aggregatePreferredCompacts hA1 hA2 hA3 (ω, pSeq n) : Set (CommoditySpace ℓ)) ⊆
        Metric.closedBall 0 R := by
    rintro n y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_integral_le_integral_norm f).trans
      (integral_mono_ae hf_int.norm hξ_int (hf_mem.mono fun t ht ↦ hbdd_n n t (f t) ht))
  have hlimsup := (MeasureTheory.seqSetLimsup_aeAumannIntegral_subset
      (fun n ↦ E.isEffrosMeasurable_preferredSet hA1 hA2 hA3 ω (pSeq n).2) hξ_int
      (fun n ↦ .of_forall (hbdd_n n))).trans <|
    MeasureTheory.aeAumannIntegral_mono fun t ↦
      E.seqSetLimsup_preferredSet_subset hA2 t ω p.2 (fun n ↦ (pSeq n).2) hlim_val
  have hliminf := (MeasureTheory.aeAumannIntegral_mono fun t ↦
      E.subset_seqSetLiminf_preferredSet hA2 hA3 t ω p.2 (fun n ↦ (pSeq n).2) hlim_val).trans <|
    MeasureTheory.aeAumannIntegral_seqSetLiminf_subset
      (fun n ↦ E.isEffrosMeasurable_preferredSet hA1 hA2 hA3 ω (pSeq n).2)
      (fun n ↦ .of_forall fun t ↦ E.preferredSet_nonempty hA2 t ω (pSeq n).2)
      (fun n ↦ .of_forall fun t ↦ (E.isCompact_preferredSet hA2 t ω (pSeq n)).isClosed)
      hξ_int (fun n ↦ .of_forall (hbdd_n n))
  exact tendsto_nonemptyCompacts_of_seqLimits (isCompact_closedBall (0 : CommoditySpace ℓ) R)
    hsub_ball hlimsup hliminf

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for each state $\omega \in \Omega$, the aggregate preferred
correspondence $p \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ is Hausdorff continuous on $\Delta$.
-/
theorem tendsto_hausdorffDist_aggregatePreferredSet (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    Tendsto (fun q ↦ Metric.hausdorffDist (E.aggregatePreferredSet ω q)
        (E.aggregatePreferredSet ω p))
      (𝓝[PriceSimplex ℓ] p) (𝓝 0) := by
  have hcont := (E.continuous_aggregatePreferredCompacts_right hA1 hA2 hA3 ω).continuousAt
    (x := (⟨p, hp⟩ : PriceSimplex ℓ))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at hcont
  rwa [nhdsWithin_eq_map_subtype_coe, tendsto_map'_iff]

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for each state $\omega \in \Omega$, the bundled map
$p \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ into $\mathscr{K}_0(\mathbb{R}^\ell_+)$ is
continuous on $\Delta$. -/
theorem continuous_aggregatePreferredConsumptionCompacts_right (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (ω : Ω) :
    Continuous
      (fun p : PriceSimplex ℓ ↦ E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3 (ω, p)) := by
  rw [(Topology.IsEmbedding.subtypeVal.nonemptyCompacts_map).continuous_iff]
  have hcomp : (NonemptyCompacts.map Subtype.val continuous_subtype_val ∘
      fun p : PriceSimplex ℓ ↦ E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3 (ω, p)) =
      fun p : PriceSimplex ℓ ↦ E.aggregatePreferredCompacts hA1 hA2 hA3 (ω, p) :=
    funext fun p ↦ E.map_aggregatePreferredConsumptionCompacts hA1 hA2 hA3 (ω, p)
  exact hcomp ▸ E.continuous_aggregatePreferredCompacts_right hA1 hA2 hA3 ω

end PriceContinuity

/-! ### Effros Measurability in States of Nature and Joint Measurability -/

section StateAndJointMeasurability

variable [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $p \in \Delta$, the aggregate preferred
correspondence $\omega \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ is Effros measurable in
`CommoditySpace ℓ`. -/
theorem isEffrosMeasurable_aggregatePreferredSet (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun ω ↦ E.aggregatePreferredSet ω p) := by
  classical
  obtain ⟨g, hg0, hg_meas, hg_mem, hg_dense⟩ := E.exists_joint_castaing_preferredSet hA1 hA2 hA3 hp
  choose partSeq hpart_approx using fun N ↦ exists_dense_partition_seq E.μ hg_meas N
  let Φ : ℕ × ℕ → Ω → CommoditySpace ℓ := fun nm ω ↦
    ∑ j : Fin (nm.1 + 1), ∫ t in (partSeq nm.1 nm.2).1 j, g j.1 (t, ω) ∂E.μ
  have hΦ_meas : ∀ nm : ℕ × ℕ, Measurable (Φ nm) := fun nm ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((hg_meas j.1).stronglyMeasurable.integral_prod_left'
        (μ := E.μ.restrict ((partSeq nm.1 nm.2).1 j))).measurable
  have hg_slice_int : ∀ (k : ℕ) (ω : Ω), Integrable (fun t ↦ g k (t, ω)) E.μ := fun k ω ↦
    (E.integrable_endowmentBoundVec ω p).norm.mono'
      ((hg_meas k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun t ↦ E.norm_le_endowmentBoundVec_of_mem_truncationBox (hg_mem k (t, ω)).2)
  have hΦ_mem : ∀ (nm : ℕ × ℕ) (ω : Ω), Φ nm ω ∈ E.aggregatePreferredSet ω p := fun nm ω ↦ by
    let Q := (partSeq nm.1 nm.2).1; have hQ := (partSeq nm.1 nm.2).2
    let sel : T → CommoditySpace ℓ := fun t ↦
      ∑ j : Fin (nm.1 + 1), (Q j).indicator (fun s ↦ g j.1 (s, ω)) t
    have hsel_int := integrable_finsetSum Finset.univ fun j _ ↦
      (hg_slice_int j.1 ω).indicator (hQ.1 j)
    have hsel_mem : ∀ t, sel t ∈ E.preferredSet t ω p := fun t ↦ by
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hQ.2.2.symm ▸ mem_univ t)
      have hsel_eq : sel t = g j₀.1 (t, ω) :=
        sum_indicator_partition_eq hQ (fun j s ↦ g j.1 (s, ω)) hj₀
      exact hsel_eq ▸ hg_mem j₀.1 (t, ω)
    refine ⟨sel, ⟨hsel_int, .of_forall hsel_mem⟩, ?_⟩; dsimp only [sel, Φ]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hg_slice_int j.1 ω).indicator (hQ.1 j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator (hQ.1 j)
  refine isEffrosMeasurable_of_castaing_seq (fun k ↦ hΦ_meas (Nat.unpair k)) fun ω ↦ ?_
  refine Subset.antisymm (fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
    ((E.isCompact_aggregatePreferredSet hA1 hA2 hA3 ω hp).isClosed.closure_subset_iff.mpr <|
      Set.range_subset_iff.mpr fun k ↦ hΦ_mem (Nat.unpair k) ω)
  obtain ⟨f, ⟨hf_int, hf_ae_mem⟩, rfl⟩ := hy
  let f₁ : T → CommoditySpace ℓ := hf_int.aestronglyMeasurable.mk f
  have hf₁_meas : Measurable f₁ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₁_ae_eq : f =ᵐ[E.μ] f₁ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₁_mem : ∀ᵐ t ∂E.μ, f₁ t ∈ E.preferredSet t ω p :=
    (hf_ae_mem.and hf₁_ae_eq).mono fun _ ⟨hm, heq⟩ ↦ heq ▸ hm
  let tol : ℝ := ε / (4 * (E.μ.real Set.univ + 1))
  have htol_pos : 0 < tol := div_pos hε (by positivity)
  let G_ok : Set T := ⋃ k : ℕ, {t : T | dist (g k (t, ω)) (f₁ t) < tol}
  have hd_meas : ∀ k, Measurable (fun t : T ↦ dist (g k (t, ω)) (f₁ t)) := fun k ↦
    ((hg_meas k).comp (measurable_id.prodMk measurable_const)).dist hf₁_meas
  have hG_meas : MeasurableSet G_ok :=
    MeasurableSet.iUnion fun k ↦ measurableSet_lt (hd_meas k) measurable_const
  have hG_ae : ∀ᵐ t ∂E.μ, t ∈ G_ok := hf₁_mem.mono fun t ht ↦ by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Metric.mem_closure_iff.mp (hg_dense t ω ▸ ht)) tol htol_pos
    exact mem_iUnion.mpr ⟨k, by dsimp only [mem_ofPred_eq]; rwa [dist_comm]⟩
  let κ : T → ℕ := fun t ↦ if h : t ∈ G_ok then Nat.find (mem_iUnion.mp h) else 0
  have hκ_level_meas : ∀ k : ℕ, MeasurableSet {t : T | κ t = k} := fun k ↦ by
    cases k with
    | zero =>
      have heq : {t : T | κ t = 0} = G_okᶜ ∪ {t : T | dist (g 0 (t, ω)) (f₁ t) < tol} := by
        ext t; by_cases ht : t ∈ G_ok <;> simp [κ, ht]
      exact heq ▸ hG_meas.compl.union (measurableSet_lt (hd_meas 0) measurable_const)
    | succ r =>
      have heq : {t : T | κ t = r + 1} = {t : T | dist (g (r + 1) (t, ω)) (f₁ t) < tol} ∩
          ⋂ j < r + 1, {t : T | tol ≤ dist (g j (t, ω)) (f₁ t)} := by
        ext t; by_cases ht : t ∈ G_ok
        · simp [κ, ht, Nat.find_eq_iff]
        · simp only [κ, ht, ↓reduceDIte, mem_ofPred_eq, Nat.zero_ne_add_one, mem_inter_iff,
            mem_iInter, false_iff, not_and]
          exact fun hlt _ ↦ absurd (mem_iUnion.mpr ⟨r + 1, hlt⟩) ht
      exact heq ▸ (measurableSet_lt (hd_meas (r + 1)) measurable_const).inter
        (MeasurableSet.biInter (to_countable _) fun j _ ↦
          measurableSet_le measurable_const (hd_meas j))
  let gκ : T → CommoditySpace ℓ := fun t ↦ g (κ t) (t, ω)
  have hgκ_meas : Measurable gκ := fun S hS ↦ by
    have hpre : gκ ⁻¹' S = ⋃ k : ℕ, {t : T | κ t = k} ∩ ((fun t ↦ g k (t, ω)) ⁻¹' S) := by
      ext t; simp only [mem_preimage, gκ, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨κ t, rfl, h⟩, fun ⟨k, hk, hS'⟩ ↦ hk ▸ hS'⟩
    exact hpre ▸ MeasurableSet.iUnion fun k ↦
      (hκ_level_meas k).inter (((hg_meas k).comp (measurable_id.prodMk measurable_const)) hS)
  have hgκ_int : Integrable gκ E.μ := (E.integrable_endowmentBoundVec ω p).norm.mono'
    hgκ_meas.aestronglyMeasurable
    (.of_forall fun t ↦ E.norm_le_endowmentBoundVec_of_mem_truncationBox (hg_mem (κ t) (t, ω)).2)
  have hgκ_near_f : dist (∫ t, f t ∂E.μ) (∫ t, gκ t ∂E.μ) < ε / 4 := by
    rw [dist_comm, dist_eq_norm, integral_congr_ae hf₁_ae_eq,
      ← integral_sub hgκ_int (hf_int.congr hf₁_ae_eq)]
    have hnorm_ae : ∀ᵐ t ∂E.μ, ‖gκ t - f₁ t‖ ≤ tol := hG_ae.mono fun t ht ↦ by
      have hκ_eq : κ t = Nat.find (mem_iUnion.mp ht) := dite_eq_left ht
      have hspec : dist (g (Nat.find (mem_iUnion.mp ht)) (t, ω)) (f₁ t) < tol :=
        Nat.find_spec (mem_iUnion.mp ht)
      rw [← dist_eq_norm]; exact (hκ_eq ▸ hspec).le
    exact ((norm_integral_le_of_norm_le_const hnorm_ae).trans_lt
      (mul_lt_mul_of_pos_left (lt_add_one _) htol_pos)).trans_eq
      (by dsimp only [tol]; field_simp)
  let P_trunc : ∀ N : ℕ, Fin (N + 1) → Set T := fun N j ↦
    if (j : ℕ) = 0 then {t : T | κ t = 0} ∪ {t : T | N < κ t} else {t : T | κ t = j.1}
  have hP_trunc_part : ∀ N : ℕ, IsMeasurablePartition N (P_trunc N) := fun N ↦ by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · dsimp only [P_trunc]; split_ifs
      · exact (hκ_level_meas 0).union <| by
          have heq : {t : T | N < κ t} = ⋃ k > N, {t : T | κ t = k} := by ext t; simp
          exact heq ▸ MeasurableSet.biUnion (to_countable _) fun k _ ↦ hκ_level_meas k
      · exact hκ_level_meas j.1
    · dsimp only [P_trunc, Function.onFun]
      have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
      · exact absurd (hi.trans hj.symm) hij_val
      · simp only [hi, hj, ↓reduceIte, disjoint_left, mem_union, mem_ofPred_eq]
        rintro t (h0 | hgt) hjeq
        · exact hj (hjeq.symm.trans h0)
        · have := j.2; omega
      · simp only [hi, hj, ↓reduceIte, disjoint_left, mem_union, mem_ofPred_eq]
        rintro t hieq (h0 | hgt)
        · exact hi (hieq.symm.trans h0)
        · have := i.2; omega
      · simp only [hi, hj, ↓reduceIte, disjoint_left, mem_ofPred_eq]
        exact fun _ hieq hjeq ↦ hij_val (hieq.symm.trans hjeq)
    · ext t; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hle : κ t ≤ N
      · refine ⟨⟨κ t, Nat.lt_succ_of_le hle⟩, ?_⟩
        dsimp only [P_trunc]; by_cases h0 : κ t = 0 <;> simp [h0]
      · exact ⟨0, by simp [P_trunc, Nat.lt_of_not_ge hle]⟩
  let f_trunc : ℕ → T → CommoditySpace ℓ := fun N t ↦
    ∑ j : Fin (N + 1), (P_trunc N j).indicator (fun s ↦ g j.1 (s, ω)) t
  have hf_trunc_eval : ∀ N t, f_trunc N t = if κ t ≤ N then gκ t else g 0 (t, ω) := fun N t ↦ by
    by_cases hle : κ t ≤ N
    · let j₀ : Fin (N + 1) := ⟨κ t, Nat.lt_succ_of_le hle⟩
      have ht_mem : t ∈ P_trunc N j₀ := by
        dsimp only [P_trunc, j₀]; by_cases h0 : κ t = 0 <;> simp [h0]
      exact (ite_eq_left hle).symm ▸
        sum_indicator_partition_eq (hP_trunc_part N) (fun j s ↦ g j.1 (s, ω)) ht_mem
    · have ht_mem : t ∈ P_trunc N 0 := by simp [P_trunc, Nat.lt_of_not_ge hle]
      exact (ite_eq_right hle).symm ▸
        sum_indicator_partition_eq (hP_trunc_part N) (fun j s ↦ g j.1 (s, ω)) ht_mem
  have hf_trunc_int_tendsto :
      Tendsto (fun N ↦ ∫ t, f_trunc N t ∂E.μ) atTop (𝓝 (∫ t, gκ t ∂E.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖E.endowmentBoundVec t ω p‖)
      (fun N ↦ (integrable_finsetSum Finset.univ fun j _ ↦
        (hg_slice_int j.1 ω).indicator ((hP_trunc_part N).1 j)).aestronglyMeasurable)
      (E.integrable_endowmentBoundVec ω p).norm (fun N ↦ .of_forall fun t ↦ ?_)
      (.of_forall fun t ↦ tendsto_nhds_of_eventually_eq <|
        (eventually_ge_atTop (κ t)).mono fun N hN ↦ by rw [hf_trunc_eval, ite_eq_left hN])
    rw [hf_trunc_eval]; split_ifs
    · exact E.norm_le_endowmentBoundVec_of_mem_truncationBox (hg_mem (κ t) (t, ω)).2
    · rw [hg0 (t, ω)]
  obtain ⟨N, hN_close⟩ := Metric.tendsto_atTop.mp hf_trunc_int_tendsto (ε / 4) (by positivity)
  have hN_err : dist (∫ t, gκ t ∂E.μ) (∫ t, f_trunc N t ∂E.μ) < ε / 4 := by
    rw [dist_comm]; exact hN_close N le_rfl
  let b_norm : T → ℝ := fun t ↦ ‖g 0 (t, ω)‖
  have hb_meas : Measurable b_norm :=
    continuous_norm.measurable.comp ((hg_meas 0).comp (measurable_id.prodMk measurable_const))
  have hb_int : Integrable b_norm E.μ := (E.integrable_endowmentBoundVec ω p).norm.congr
    (.of_forall fun t ↦ (congrArg norm (hg0 (t, ω))).symm)
  let tailSet : ℕ → Set T := fun n ↦ {t : T | (n : ℝ) < b_norm t}
  have htail_meas : ∀ n, MeasurableSet (tailSet n) := fun _ ↦
    measurableSet_lt measurable_const hb_meas
  have htail_anti : Antitone tailSet := fun _ _ hn _ ht ↦ by
    dsimp only [tailSet, mem_ofPred_eq] at ht ⊢; exact lt_of_le_of_lt (Nat.cast_le.mpr hn) ht
  have htail_inter : (⋂ n : ℕ, tailSet n) = ∅ := by
    ext t; simp only [mem_iInter, tailSet, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (b_norm t); exact ⟨n, hn.le⟩
  have htail_μ_zero : Tendsto (E.μ ∘ tailSet) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun n ↦ (htail_meas n).nullMeasurableSet)
      htail_anti ⟨0, measure_ne_top E.μ _⟩
    simpa [htail_inter] using h
  obtain ⟨n₀, hn₀_tail⟩ := Metric.tendsto_atTop.mp
    (hb_int.tendsto_setIntegral_nhds_zero htail_μ_zero) (ε / 6) (by positivity)
  have htail_lt : ∫ t in tailSet n₀, b_norm t ∂E.μ < ε / 6 := by
    have h := hn₀_tail n₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  let M : ℝ := n₀
  let S_M : Set T := {s : T | ‖g 0 (s, ω)‖ ≤ M}
  have hSM_meas : MeasurableSet S_M := measurableSet_le hb_meas measurable_const
  have hSM_compl : S_Mᶜ = tailSet n₀ := by ext t; simp [S_M, tailSet, b_norm, M]
  let P_sub : {P : Fin (N + 1) → Set T // IsMeasurablePartition N P} :=
    ⟨P_trunc N, hP_trunc_part N⟩
  let h_trunc : Fin (N + 1) → T → CommoditySpace ℓ :=
    fun j t ↦ S_M.indicator (fun s ↦ g j.1 (s, ω)) t
  let r_trunc : Fin (N + 1) → T → CommoditySpace ℓ :=
    fun j t ↦ S_Mᶜ.indicator (fun s ↦ g j.1 (s, ω)) t
  obtain ⟨m, hm_int_lt⟩ := hpart_approx N P_sub ω (Nat.cast_nonneg n₀)
    (fun j t ht ↦ (E.norm_le_endowmentBoundVec_of_mem_truncationBox (hg_mem j.1 (t, ω)).2).trans
      (by rwa [← hg0 (t, ω)]))
    (div_pos hε (by positivity : (0 : ℝ) < 6 * ((N : ℝ) + 1)))
  have hsplit_part : ∀ Q : {P : Fin (N + 1) → Set T // IsMeasurablePartition N P},
      dist (∑ j : Fin (N + 1), ∫ t in Q.1 j, g j.1 (t, ω) ∂E.μ)
        (∑ j : Fin (N + 1), ∫ t in Q.1 j, h_trunc j t ∂E.μ) < ε / 6 := fun Q ↦ by
    rw [dist_eq_norm]
    have hh_int : ∀ j, Integrable (h_trunc j) E.μ := fun j ↦ (hg_slice_int j.1 ω).indicator hSM_meas
    have hr_int : ∀ j, Integrable (r_trunc j) E.μ :=
      fun j ↦ (hg_slice_int j.1 ω).indicator hSM_meas.compl
    have hdiff_eq : (∑ j : Fin (N + 1), ∫ t in Q.1 j, g j.1 (t, ω) ∂E.μ) -
        (∑ j : Fin (N + 1), ∫ t in Q.1 j, h_trunc j t ∂E.μ) =
        ∫ t, (∑ j : Fin (N + 1), (Q.1 j).indicator (r_trunc j) t) ∂E.μ := by
      rw [← Finset.sum_sub_distrib,
        integral_finsetSum Finset.univ fun j _ ↦ (hr_int j).indicator (Q.2.1 j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_sub (hg_slice_int j.1 ω).integrableOn (hh_int j).integrableOn,
        integral_indicator (Q.2.1 j)]
      congr 1; ext t; dsimp only [h_trunc, r_trunc]
      by_cases ht : t ∈ S_M <;> simp [ht]
    rw [hdiff_eq]
    refine (norm_integral_le_of_norm_le (hb_int.indicator (htail_meas n₀))
      (.of_forall fun t ↦ ?_)).trans_lt (by rwa [integral_indicator (htail_meas n₀)])
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (Q.2.2.2.symm ▸ mem_univ t)
    rw [sum_indicator_partition_eq Q.2 r_trunc hj₀, ← hSM_compl]; dsimp only [r_trunc]
    by_cases ht : t ∈ S_Mᶜ
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      exact (E.norm_le_endowmentBoundVec_of_mem_truncationBox (hg_mem j₀.1 (t, ω)).2).trans_eq
        (by dsimp only [b_norm]; rw [hg0 (t, ω)])
    · simp [ht]
  have hf_trunc_sum : (∫ t, f_trunc N t ∂E.μ) =
      ∑ j : Fin (N + 1), ∫ t in P_sub.1 j, g j.1 (t, ω) ∂E.μ := by
    dsimp only [f_trunc, P_sub]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (hg_slice_int j.1 ω).indicator ((hP_trunc_part N).1 j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator ((hP_trunc_part N).1 j)
  have hh_diff : dist (∑ j : Fin (N + 1), ∫ t in P_sub.1 j, h_trunc j t ∂E.μ)
      (∑ j : Fin (N + 1), ∫ t in (partSeq N m).1 j, h_trunc j t ∂E.μ) < ε / 6 := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    exact ((norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun j _ ↦ hm_int_lt j)).trans_eq (by simp; field_simp)
  have hΦ_close_trunc : dist (∫ t, f_trunc N t ∂E.μ) (Φ (N, m) ω) < ε / 2 := by
    rw [hf_trunc_sum]; dsimp only [Φ]
    have htri := dist_triangle4 (∑ j : Fin (N + 1), ∫ t in P_sub.1 j, g j.1 (t, ω) ∂E.μ)
      (∑ j : Fin (N + 1), ∫ t in P_sub.1 j, h_trunc j t ∂E.μ)
      (∑ j : Fin (N + 1), ∫ t in (partSeq N m).1 j, h_trunc j t ∂E.μ)
      (∑ j : Fin (N + 1), ∫ t in (partSeq N m).1 j, g j.1 (t, ω) ∂E.μ)
    have h2 : dist (∑ j : Fin (N + 1), ∫ t in (partSeq N m).1 j, h_trunc j t ∂E.μ)
        (∑ j : Fin (N + 1), ∫ t in (partSeq N m).1 j, g j.1 (t, ω) ∂E.μ) < ε / 6 := by
      rw [dist_comm]; exact hsplit_part (partSeq N m)
    exact (htri.trans_lt (add_lt_add (add_lt_add (hsplit_part P_sub) hh_diff) h2)).trans_eq
      (by ring)
  let k_idx := Nat.pair N m
  refine ⟨Φ (Nat.unpair k_idx) ω, ⟨k_idx, rfl⟩, ?_⟩
  rw [Nat.unpair_pair]
  exact ((dist_triangle4 (∫ t, f t ∂E.μ) (∫ t, gκ t ∂E.μ) (∫ t, f_trunc N t ∂E.μ)
    (Φ (N, m) ω)).trans_lt (add_lt_add (add_lt_add hgκ_near_f hN_err) hΦ_close_trunc)).trans_eq
    (by ring)

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $p \in \Delta$, the aggregate preferred
correspondence $\int_T C^X(\cdot, \cdot, p)\,d\mu : \Omega \rightrightarrows \mathbb{R}^\ell_+$ is
Effros measurable into `ConsumptionSet ℓ`. -/
theorem isEffrosMeasurable_aggregatePreferredSet_consumptionSet (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable
      (fun ω ↦ Subtype.val ⁻¹' E.aggregatePreferredSet ω p : Ω → Set (ConsumptionSet ℓ)) :=
  isEffrosMeasurable_preimage_consumptionSet
    (fun ω ↦ E.aggregatePreferredSet_subset_consumptionSet ω p)
    (E.isEffrosMeasurable_aggregatePreferredSet hA1 hA2 hA3 hp)

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $p \in \Delta$, the section
$\omega \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ into $\mathscr{K}_0(\mathbb{R}^\ell)$ is
$\mathscr{F}$-measurable. -/
theorem measurable_aggregatePreferredCompacts_left (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (p : PriceSimplex ℓ) :
    Measurable (fun ω : Ω ↦ E.aggregatePreferredCompacts hA1 hA2 hA3 (ω, p)) := by
  rw [measurable_nonemptyCompacts_iff_isEffrosMeasurable]
  simp_rw [coe_aggregatePreferredCompacts]
  exact E.isEffrosMeasurable_aggregatePreferredSet hA1 hA2 hA3 p.2

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, for every $p \in \Delta$, the section
$\omega \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ into $\mathscr{K}_0(\mathbb{R}^\ell_+)$ is
$\mathscr{F}$-measurable. -/
theorem measurable_aggregatePreferredConsumptionCompacts_left (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (p : PriceSimplex ℓ) :
    Measurable (fun ω : Ω ↦ E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3 (ω, p)) := by
  rw [measurable_nonemptyCompacts_iff_isEffrosMeasurable]
  simp_rw [coe_aggregatePreferredConsumptionCompacts]
  exact E.isEffrosMeasurable_aggregatePreferredSet_consumptionSet hA1 hA2 hA3 p.2

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, the aggregate preferred correspondence
$\int_T C^X(\cdot, \cdot, \cdot)\,d\mu : \Omega \times \Delta \to \mathscr{K}_0(\mathbb{R}^\ell_+)$
is jointly $\mathscr{F} \otimes \mathfrak{B}(\Delta)$-measurable when
$\mathscr{K}_0(\mathbb{R}^\ell_+)$ is endowed with the Hausdorff metric topology. -/
theorem measurable_aggregatePreferredConsumptionCompacts (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) :
    Measurable (E.aggregatePreferredConsumptionCompacts hA1 hA2 hA3) := by
  have : Nonempty (PriceSimplex ℓ) := (priceSimplex_nonempty ℓ).to_subtype
  exact MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq (PriceSimplex ℓ))
    (fun ω ↦ E.continuous_aggregatePreferredConsumptionCompacts_right hA1 hA2 hA3 ω)
    (fun i ↦ E.measurable_aggregatePreferredConsumptionCompacts_left hA1 hA2 hA3
      (TopologicalSpace.denseSeq (PriceSimplex ℓ) i))

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, the aggregate preferred correspondence
$\int_T C^X(\cdot, \cdot, \cdot)\,d\mu : \Omega \times \Delta \to \mathscr{K}_0(\mathbb{R}^\ell)$
is jointly $\mathscr{F} \otimes \mathfrak{B}(\Delta)$-measurable when
$\mathscr{K}_0(\mathbb{R}^\ell)$ is endowed with the Hausdorff metric topology. -/
theorem measurable_aggregatePreferredCompacts (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) :
    Measurable (E.aggregatePreferredCompacts hA1 hA2 hA3) := by
  have : Nonempty (PriceSimplex ℓ) := (priceSimplex_nonempty ℓ).to_subtype
  exact MeasureTheory.measurable_of_continuous_right_of_measurable_denseSeq
    (TopologicalSpace.denseRange_denseSeq (PriceSimplex ℓ))
    (fun ω ↦ E.continuous_aggregatePreferredCompacts_right hA1 hA2 hA3 ω)
    (fun i ↦ E.measurable_aggregatePreferredCompacts_left hA1 hA2 hA3
      (TopologicalSpace.denseSeq (PriceSimplex ℓ) i))

/-- Under $({\bf A}_1)$–$({\bf A}_3)$, the aggregate preferred correspondence
$(\omega, p) \mapsto \int_T C^X(\cdot, \omega, p)\,d\mu$ is jointly Effros measurable on
$\Omega \times \Delta$. -/
theorem isEffrosMeasurable_aggregatePreferredSet_prod (hA1 : E.AssumptionA1)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) :
    MeasureTheory.IsEffrosMeasurable
      (fun q : Ω × PriceSimplex ℓ ↦ E.aggregatePreferredSet q.1 q.2.1) := by
  have hm := measurable_nonemptyCompacts_iff_isEffrosMeasurable.mp
    (E.measurable_aggregatePreferredCompacts hA1 hA2 hA3)
  simpa only [coe_aggregatePreferredCompacts] using hm

end StateAndJointMeasurability

end DifferentialInfoEconomy

export DifferentialInfoEconomy (aggregatePreferredSet aggregatePreferredSet_def
  mem_aggregatePreferredSet_iff aggregatePreferredSet_eq_aumannIntegral
  aggregatePreferredSet_subset_consumptionSet convex_aggregatePreferredSet
  isEffrosMeasurable_budgetSet isEffrosMeasurable_budgetSet_consumptionSet
  isEffrosMeasurable_truncationBox isEffrosMeasurable_truncationBox_consumptionSet
  isEffrosMeasurable_preferredSet_prod isEffrosMeasurable_preferredSet
  isEffrosMeasurable_preferredSet_consumptionSet aggregatePreferredSet_nonempty
  isCompact_aggregatePreferredSet aggregatePreferredCompacts coe_aggregatePreferredCompacts
  aggregatePreferredConsumptionCompacts coe_aggregatePreferredConsumptionCompacts
  map_aggregatePreferredConsumptionCompacts seqSetLimsup_preferredSet_subset
  subset_seqSetLiminf_preferredSet continuous_aggregatePreferredCompacts_right
  tendsto_hausdorffDist_aggregatePreferredSet continuous_aggregatePreferredConsumptionCompacts_right
  isEffrosMeasurable_aggregatePreferredSet isEffrosMeasurable_aggregatePreferredSet_consumptionSet
  measurable_aggregatePreferredCompacts_left measurable_aggregatePreferredConsumptionCompacts_left
  measurable_aggregatePreferredConsumptionCompacts measurable_aggregatePreferredCompacts
  isEffrosMeasurable_aggregatePreferredSet_prod)
end Papers.arxiv_1211_0047

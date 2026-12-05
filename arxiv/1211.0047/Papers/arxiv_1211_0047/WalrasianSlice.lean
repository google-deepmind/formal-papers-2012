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

import PaperLib.MeasureTheory.Integral.AumannCompact
import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Deterministic Slice Walrasian Equilibrium Existence

This file proves the existence of a Walrasian equilibrium for the deterministic slice economy
$\mathscr{E}(\omega)$ in every state of nature $\omega \in \Omega$ in Lean with standard axioms,
over an arbitrary finite agent measure space $(T, \Sigma, \mu)$ (without assuming atomlessness or
measure completeness). Under standing assumptions $({\bf A}_1)$–$({\bf A}_4)$, individual demand
sets $B(t, \omega, p) \cap C(t, \omega, p)$ are already convex for every agent $t \in T$. We
establish completeness-free Effros measurability and Kuratowski sequential upper hemicontinuity of
individual demand, apply Kakutani's fixed-point theorem on truncated price simplices $\Delta_k$ to
the aggregate excess demand correspondence, rule out boundary price limits via Fatou's lemma and
strict monotonicity, and deduce that aggregate initial endowment belongs to the almost-everywhere
Aumann integral of the truncated preferred correspondence $C^X(\cdot, \omega, p)$.

## Main declarations

- `DifferentialInfoEconomy.isEffrosMeasurable_demandSet`: Effros measurability of
  $t \mapsto B(t, \omega, p) \cap C(t, \omega, p)$ on arbitrary $(T, \Sigma)$ under $({\bf A}_1)$
  and $({\bf A}_2)$.
- `DifferentialInfoEconomy.seqSetLimsup_demandSet_subset`: sequential closed-graph inclusion
  $\limsup_{n \to \infty} (B \cap C)(t, \omega, p_n) \subseteq (B \cap C)(t, \omega, p)$ on
  $\Delta$ under $({\bf A}_2)$.
- `DifferentialInfoEconomy.exists_deterministicWalrasianEquilibrium`: existence of a deterministic
  Walrasian equilibrium $(g, p)$ in state $\omega$ under $({\bf A}_1)$–$({\bf A}_4)$.
- `IsDeterministicWalrasianEquilibrium.integral_endowment_mem_aeAumannIntegral_preferredSet` and
  `exists_priceSimplex_integral_endowment_mem_aeAumannIntegral_preferredSet`:
  membership $\int_T a(\cdot, \omega)\,d\mu \in \int_T^{\mathrm{ae}} C^X(\cdot, \omega, p)\,d\mu$
  for equilibrium prices $p \in \Delta$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:model}`, lines 254–263) and
  Section 4 (`\label{thm:Aumann}`, lines 909–914), formalizing Theorem 2 of W. Hildenbrand,
  *Core and Equilibria of a Large Economy* (Princeton University Press, 1974), p. 151, specialized
  to concave continuous monotone utilities on $\mathbb{R}^\ell_+$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1211_0047

namespace DifferentialInfoEconomy

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ℓ : ℕ}

/-! ### Part 1: Effros Measurability and Closed Graph of Individual Demand -/

section DemandMeasurabilityAndClosedGraph

private lemma eq_zero_of_mem_consumptionSet_of_inner_nonpos {p x : CommoditySpace ℓ}
    (hp : StrictlyPositive p) (hx : x ∈ ConsumptionSet ℓ) (hpx : inner ℝ p x ≤ 0) : x = 0 := by
  by_contra hne
  obtain ⟨h, hh⟩ := exists_coord_pos_of_pos (pos_iff_mem_consumptionSet_and_ne_zero.mpr ⟨hx, hne⟩)
  have hpos : 0 < inner ℝ p x := by
    rw [inner_commoditySpace_eq_sum]
    exact lt_of_lt_of_le (mul_pos (hp h) hh)
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp i).le (hx i)) (Finset.mem_univ h))
  exact hpos.not_ge hpx

private noncomputable def denseConsumptionSeq (ℓ : ℕ) : ℕ → ConsumptionSet ℓ :=
  let _ : Nonempty (ConsumptionSet ℓ) := ⟨⟨0, zero_mem_consumptionSet ℓ⟩⟩
  TopologicalSpace.denseSeq (ConsumptionSet ℓ)

private lemma denseRange_denseConsumptionSeq (ℓ : ℕ) :
    DenseRange (denseConsumptionSeq ℓ) := by
  let _ : Nonempty (ConsumptionSet ℓ) := ⟨⟨0, zero_mem_consumptionSet ℓ⟩⟩
  exact TopologicalSpace.denseRange_denseSeq (ConsumptionSet ℓ)

private noncomputable def budgetDenseTerm (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (p : CommoditySpace ℓ) (n : ℕ) (t : T) : ℝ := by
  classical
  exact if inner ℝ p (denseConsumptionSeq ℓ n).1 ≤ inner ℝ p (E.endowment t ω) then
    E.utility t ω (denseConsumptionSeq ℓ n).1
  else
    E.utility t ω 0

private noncomputable def indirectUtility (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (p : CommoditySpace ℓ) (t : T) : ℝ :=
  ⨆ n : ℕ, budgetDenseTerm E ω p n t

private lemma measurable_indirectUtility (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (ω : Ω) (p : CommoditySpace ℓ) :
    Measurable (indirectUtility E ω p) := by
  have hw_meas : Measurable (fun t : T ↦ inner ℝ p (E.endowment t ω)) :=
    (continuous_const.inner continuous_id').measurable.comp (hA1.measurable_endowment_left ω)
  have hu0_meas : Measurable (fun t : T ↦ E.utility t ω 0) :=
    (hA2.1 0 (zero_mem_consumptionSet ℓ)).comp (measurable_id.prodMk measurable_const)
  refine Measurable.iSup fun n ↦ ?_
  have hun_meas : Measurable (fun t : T ↦ E.utility t ω (denseConsumptionSeq ℓ n).1) :=
    (hA2.1 _ (denseConsumptionSeq ℓ n).2).comp (measurable_id.prodMk measurable_const)
  have hS : MeasurableSet {t : T |
      inner ℝ p (denseConsumptionSeq ℓ n).1 ≤ inner ℝ p (E.endowment t ω)} :=
    measurableSet_le measurable_const hw_meas
  exact Measurable.ite hS hun_meas hu0_meas

private lemma budgetDenseTerm_le_of_mem_upperContourBudgetSet (E : DifferentialInfoEconomy T Ω ℓ)
    (t : T) (ω : Ω) {p y : CommoditySpace ℓ} (hp : p ∈ ConsumptionSet ℓ)
    (hy : y ∈ E.upperContourBudgetSet t ω p) (n : ℕ) :
    budgetDenseTerm E ω p n t ≤ E.utility t ω y := by
  dsimp only [budgetDenseTerm]
  split_ifs with hle
  · exact hy.2 _ ⟨(denseConsumptionSeq ℓ n).2, hle⟩
  · exact hy.2 0 (E.zero_mem_budgetSet t ω hp)

private lemma bddAbove_range_budgetDenseTerm [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) :
    BddAbove (Set.range fun n ↦ budgetDenseTerm E ω p n t) := by
  obtain ⟨y, hy⟩ := E.demandSet_nonempty hA2 t ω hp
  refine ⟨E.utility t ω y, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact budgetDenseTerm_le_of_mem_upperContourBudgetSet E t ω hp.1 hy.2 n

private lemma utility_le_indirectUtility_of_mem_budgetSet [NeZero ℓ]
    (E : DifferentialInfoEconomy T Ω ℓ) (hA2 : E.AssumptionA2) (t : T) (ω : Ω)
    {p x : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) (hx : x ∈ E.budgetSet t ω p) :
    E.utility t ω x ≤ indirectUtility E ω p t := by
  have hbdd := bddAbove_range_budgetDenseTerm E hA2 t ω hp
  have hw_nn : 0 ≤ inner ℝ p (E.endowment t ω) := by
    have h0 := (E.zero_mem_budgetSet t ω hp.1).2
    rwa [inner_zero_right] at h0
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · have hx0 : x = 0 :=
      eq_zero_of_mem_consumptionSet_of_inner_nonpos hp.2.1 hx.1 (hx.2.trans hw0.symm.le)
    subst hx0
    have hterm0 : budgetDenseTerm E ω p 0 t = E.utility t ω 0 := by
      dsimp only [budgetDenseTerm]
      split_ifs with hle
      · have hq0 : (denseConsumptionSeq ℓ 0).1 = 0 :=
          eq_zero_of_mem_consumptionSet_of_inner_nonpos hp.2.1 (denseConsumptionSeq ℓ 0).2
            (hle.trans hw0.symm.le)
        rw [hq0]
      · rfl
    exact hterm0 ▸ le_ciSup hbdd 0
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont_at := Metric.continuousWithinAt_iff.mp (hA2.2 t ω x hx.1) ε hε
    obtain ⟨δ, hδ_pos, hδ_ut⟩ := hcont_at
    obtain ⟨k, hk⟩ := exists_nat_gt ((‖x‖ + 1) / (δ / 2))
    let θ : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have hθ_nn : 0 ≤ θ := by positivity
    have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    let xθ : CommoditySpace ℓ := θ • x
    have hxθ_mem : xθ ∈ ConsumptionSet ℓ := smul_mem_consumptionSet hθ_nn hx.1
    have hxθ_dist : dist xθ x < δ / 2 := by
      have hsub : xθ - x = (-(1 / ((k : ℝ) + 1))) • x := by
        have hscal : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp
          ring
        rw [← hscal, sub_smul, one_smul]
      rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      have h1 : (‖x‖ + 1) < ((k : ℝ) + 1) * (δ / 2) := by
        have hk' : (‖x‖ + 1) / (δ / 2) < (k : ℝ) + 1 := by linarith
        exact (div_lt_iff₀ (half_pos hδ_pos)).mp hk'
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_nonneg x]
    have hxθ_inner : inner ℝ p xθ < inner ℝ p (E.endowment t ω) := by
      rw [inner_smul_right]
      have hpx_nn : 0 ≤ inner ℝ p x := by
        rw [inner_commoditySpace_eq_sum]
        exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (hp.1 h) (hx.1 h)
      calc θ * inner ℝ p x
          ≤ θ * inner ℝ p (E.endowment t ω) := mul_le_mul_of_nonneg_left hx.2 hθ_nn
        _ < 1 * inner ℝ p (E.endowment t ω) :=
          mul_lt_mul_of_pos_right hθ_lt1 hw_pos
        _ = inner ℝ p (E.endowment t ω) := one_mul _
    let η : ℝ := inner ℝ p (E.endowment t ω) - inner ℝ p xθ
    have hη_pos : 0 < η := sub_pos.mpr hxθ_inner
    let r : ℝ := min (δ / 2) (η / (‖p‖ + 1))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos hη_pos (by positivity))
    obtain ⟨n, hn_dist⟩ :=
      (denseRange_denseConsumptionSeq ℓ).exists_dist_lt ⟨xθ, hxθ_mem⟩ hr_pos
    have hn_dist' : dist (denseConsumptionSeq ℓ n).1 xθ < r := by
      simpa [Subtype.dist_eq, dist_comm] using hn_dist
    have hn_x : dist (denseConsumptionSeq ℓ n).1 x < δ := by
      calc dist (denseConsumptionSeq ℓ n).1 x
          ≤ dist (denseConsumptionSeq ℓ n).1 xθ + dist xθ x := dist_triangle _ _ _
        _ < r + δ / 2 := add_lt_add hn_dist' hxθ_dist
        _ ≤ δ / 2 + δ / 2 := by gcongr; exact min_le_left _ _
        _ = δ := add_halves δ
    have hn_ut : E.utility t ω x ≤ E.utility t ω (denseConsumptionSeq ℓ n).1 + ε := by
      have hd := hδ_ut (denseConsumptionSeq ℓ n).2 hn_x
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hn_budget :
        inner ℝ p (denseConsumptionSeq ℓ n).1 ≤ inner ℝ p (E.endowment t ω) := by
      have hdiff : inner ℝ p (denseConsumptionSeq ℓ n).1 - inner ℝ p xθ ≤ η := by
        rw [← inner_sub_right]
        calc inner ℝ p ((denseConsumptionSeq ℓ n).1 - xθ)
            ≤ ‖p‖ * ‖(denseConsumptionSeq ℓ n).1 - xθ‖ := real_inner_le_norm _ _
          _ ≤ ‖p‖ * r := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left hn_dist'.le (norm_nonneg p)
          _ ≤ ‖p‖ * (η / (‖p‖ + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg p)
          _ = η * (‖p‖ / (‖p‖ + 1)) := by ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith [norm_nonneg p])) hη_pos.le
          _ = η := mul_one η
      dsimp only [η] at hdiff
      linarith
    have hterm_n : budgetDenseTerm E ω p n t = E.utility t ω (denseConsumptionSeq ℓ n).1 := by
      dsimp only [budgetDenseTerm]
      exact ite_eq_left_iff.mpr fun hc ↦ absurd hn_budget hc
    calc E.utility t ω x
        ≤ budgetDenseTerm E ω p n t + ε := by rwa [hterm_n]
      _ ≤ indirectUtility E ω p t + ε := by gcongr; exact le_ciSup hbdd n

private lemma mem_demandSet_iff_indirectUtility [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    (x : ConsumptionSet ℓ) :
    x.1 ∈ E.demandSet t ω p ↔
      inner ℝ p x.1 ≤ inner ℝ p (E.endowment t ω) ∧
        indirectUtility E ω p t ≤ E.utility t ω x.1 := by
  constructor
  · rintro ⟨hB, hC⟩
    exact ⟨hB.2, ciSup_le (budgetDenseTerm_le_of_mem_upperContourBudgetSet E t ω hp.1 hC)⟩
  · rintro ⟨hB, hU⟩
    refine ⟨⟨x.2, hB⟩, x.2, fun z hz ↦ ?_⟩
    exact (utility_le_indirectUtility_of_mem_budgetSet E hA2 t ω hp hz).trans hU

private noncomputable def demandPenalty (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (p : CommoditySpace ℓ) (t : T) (x : ConsumptionSet ℓ) : ℝ :=
  max 0 (inner ℝ p x.1 - inner ℝ p (E.endowment t ω)) +
    max 0 (indirectUtility E ω p t - E.utility t ω x.1)

private lemma demandPenalty_nonneg (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (p : CommoditySpace ℓ) (t : T) (x : ConsumptionSet ℓ) :
    0 ≤ demandPenalty E ω p t x :=
  add_nonneg (le_max_left 0 _) (le_max_left 0 _)

private lemma demandPenalty_eq_zero_iff [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {p : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    (x : ConsumptionSet ℓ) :
    demandPenalty E ω p t x = 0 ↔ x.1 ∈ E.demandSet t ω p := by
  rw [mem_demandSet_iff_indirectUtility E hA2 t ω hp x, demandPenalty]
  have h1 : 0 ≤ max 0 (inner ℝ p x.1 - inner ℝ p (E.endowment t ω)) := le_max_left 0 _
  have h2 : 0 ≤ max 0 (indirectUtility E ω p t - E.utility t ω x.1) := le_max_left 0 _
  constructor
  · intro h0
    have hm1 : max 0 (inner ℝ p x.1 - inner ℝ p (E.endowment t ω)) = 0 := by linarith
    have hm2 : max 0 (indirectUtility E ω p t - E.utility t ω x.1) = 0 := by linarith
    exact ⟨sub_nonpos.mp ((le_max_right 0 _).trans_eq hm1),
      sub_nonpos.mp ((le_max_right 0 _).trans_eq hm2)⟩
  · rintro ⟨hle1, hle2⟩
    rw [max_eq_left (sub_nonpos.mpr hle1), max_eq_left (sub_nonpos.mpr hle2), add_zero]

private lemma continuous_demandPenalty (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) (p : CommoditySpace ℓ) :
    Continuous (demandPenalty E ω p t) := by
  have hcont_inner : Continuous (fun x : ConsumptionSet ℓ ↦ inner ℝ p x.1) :=
    continuous_const.inner continuous_subtype_val
  have hcont_ut : Continuous (fun x : ConsumptionSet ℓ ↦ E.utility t ω x.1) :=
    (hA2.2 t ω).comp_continuous continuous_subtype_val fun x ↦ x.2
  exact (continuous_const.max (hcont_inner.sub continuous_const)).add
    (continuous_const.max (continuous_const.sub hcont_ut))

private lemma measurable_demandPenalty_left (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (ω : Ω) (p : CommoditySpace ℓ)
    (x : ConsumptionSet ℓ) :
    Measurable (fun t : T ↦ demandPenalty E ω p t x) := by
  have hw_meas : Measurable (fun t : T ↦ inner ℝ p (E.endowment t ω)) :=
    (continuous_const.inner continuous_id').measurable.comp (hA1.measurable_endowment_left ω)
  have hv_meas : Measurable (indirectUtility E ω p) :=
    measurable_indirectUtility E hA1 hA2 ω p
  have hu_meas : Measurable (fun t : T ↦ E.utility t ω x.1) :=
    (hA2.1 x.1 x.2).comp (measurable_id.prodMk measurable_const)
  exact (measurable_const.max (measurable_const.sub hw_meas)).add
    (measurable_const.max (hv_meas.sub hu_meas))

private lemma isCompact_closedBall_consumptionSet (z : ConsumptionSet ℓ) (r : ℝ) :
    IsCompact (Metric.closedBall z r) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' Metric.closedBall z r =
      ConsumptionSet ℓ ∩ Metric.closedBall z.1 r := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_inter_iff]
    exact ⟨fun ⟨hy, hd⟩ ↦ ⟨hy, hd⟩, fun ⟨hy, hd⟩ ↦ ⟨hy, hd⟩⟩
  rw [himg]
  exact (isCompact_closedBall z.1 r).inter_left (isClosed_consumptionSet ℓ)

/-- Under $({\bf A}_1)$ and $({\bf A}_2)$, for every state $\omega \in \Omega$ and price vector
$p \in \Delta$, the individual Walrasian demand correspondence
$t \mapsto B(t, \omega, p) \cap C(t, \omega, p)$ is Effros measurable on $(T, \Sigma)$ without any
completeness or atomlessness assumption on $\mu$. -/
theorem isEffrosMeasurable_demandSet [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    MeasureTheory.IsEffrosMeasurable (fun t ↦ E.demandSet t ω p) := by
  intro U hU
  classical
  let qSeq := denseConsumptionSeq ℓ
  have hq_dense : DenseRange qSeq := denseRange_denseConsumptionSeq ℓ
  let U' : Set (ConsumptionSet ℓ) := Subtype.val ⁻¹' U
  have hU'_open : IsOpen U' := hU.preimage continuous_subtype_val
  let rad : ℕ → ℝ := fun b ↦ 1 / ((b : ℝ) + 1)
  have hrad_pos : ∀ b : ℕ, 0 < rad b := fun _ ↦ by positivity
  have hpre_eq : SetValuedMap.preimage (fun t ↦ E.demandSet t ω p) U =
      ⋃ a : ℕ, ⋃ b : ℕ,
        if Metric.closedBall (qSeq a) (rad b) ⊆ U' then
          ⋂ m : ℕ, ⋃ j : ℕ,
            if qSeq j ∈ Metric.ball (qSeq a) (rad b) then
              {t : T | demandPenalty E ω p t (qSeq j) < rad m}
            else ∅
        else ∅ := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hyD, hyU⟩
      let x : ConsumptionSet ℓ := ⟨y, hyD.1.1⟩
      have hxU' : x ∈ U' := hyU
      have hx_pen : demandPenalty E ω p t x = 0 :=
        (demandPenalty_eq_zero_iff E hA2 t ω hp x).mpr hyD
      obtain ⟨ε, hε, hball_U'⟩ := Metric.isOpen_iff.mp hU'_open x hxU'
      obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
      have hrad_lt : 2 * rad b < ε := by
        have hb' : 2 / ε < (b : ℝ) + 1 := by linarith
        have h1 : 2 < ((b : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hb'
        dsimp only [rad]
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨a, ha⟩ := hq_dense.exists_dist_lt x (hrad_pos b)
      have hcb_U' : Metric.closedBall (qSeq a) (rad b) ⊆ U' := by
        intro z hz
        apply hball_U'
        rw [Metric.mem_ball]
        calc dist z x ≤ dist z (qSeq a) + dist (qSeq a) x := dist_triangle z (qSeq a) x
          _ < rad b + rad b := add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hz)
              (by rwa [dist_comm] : dist (qSeq a) x < rad b)
          _ = 2 * rad b := by ring
          _ < ε := hrad_lt
      refine ⟨a, b, ?_⟩
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcb_U' hc, Set.mem_iInter]
      intro m
      let V : Set (ConsumptionSet ℓ) :=
        Metric.ball (qSeq a) (rad b) ∩ {z | demandPenalty E ω p t z < rad m}
      have hV_open : IsOpen V := isOpen_ball.inter
        (isOpen_lt (continuous_demandPenalty E hA2 t ω p) continuous_const)
      have hxV : x ∈ V := ⟨by simpa [Metric.mem_ball, dist_comm] using ha, by
        change demandPenalty E ω p t x < rad m
        rw [hx_pen]
        exact hrad_pos m⟩
      obtain ⟨j, hjV⟩ := hq_dense.exists_mem_open hV_open ⟨x, hxV⟩
      rw [Set.mem_iUnion]
      exact ⟨j, by rw [ite_eq_left_iff.mpr fun hc ↦ absurd hjV.1 hc]; exact hjV.2⟩
    · rintro ⟨a, b, hmem⟩
      by_cases hcb_U' : Metric.closedBall (qSeq a) (rad b) ⊆ U'
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcb_U' hc, Set.mem_iInter] at hmem
        have hex_j : ∀ m : ℕ, ∃ j : ℕ,
            qSeq j ∈ Metric.ball (qSeq a) (rad b) ∧
              demandPenalty E ω p t (qSeq j) < rad m := by
          intro m
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hmem m)
          by_cases hjb : qSeq j ∈ Metric.ball (qSeq a) (rad b)
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hjb hc] at hj
            exact ⟨j, hjb, hj⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjb] at hj
            exact False.elim hj
        choose idx hidx_ball hidx_pen using hex_j
        have hidx_cb : ∀ m, qSeq (idx m) ∈ Metric.closedBall (qSeq a) (rad b) :=
          fun m ↦ Metric.ball_subset_closedBall (hidx_ball m)
        obtain ⟨xStar, hxStar_cb, ψ, hψ_mono, hx_lim⟩ :=
          (isCompact_closedBall_consumptionSet (qSeq a) (rad b)).tendsto_subseq hidx_cb
        have hpen_lim : Tendsto (fun k ↦ demandPenalty E ω p t (qSeq (idx (ψ k))))
            atTop (𝓝 (demandPenalty E ω p t xStar)) :=
          ((continuous_demandPenalty E hA2 t ω p).tendsto xStar).comp hx_lim
        have hrad_lim : Tendsto (fun k ↦ rad (ψ k)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
        have hpen_le : demandPenalty E ω p t xStar ≤ 0 :=
          le_of_tendsto_of_tendsto' hpen_lim hrad_lim fun k ↦ (hidx_pen (ψ k)).le
        have hpen_eq : demandPenalty E ω p t xStar = 0 :=
          le_antisymm hpen_le (demandPenalty_nonneg E ω p t xStar)
        exact ⟨xStar.1, (demandPenalty_eq_zero_iff E hA2 t ω hp xStar).mp hpen_eq,
          hcb_U' hxStar_cb⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcb_U'] at hmem
        exact False.elim hmem
  rw [hpre_eq]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
  split_ifs
  · refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_demandPenalty_left E hA1 hA2 ω p (qSeq j))
        measurable_const
    · exact MeasurableSet.empty
  · exact MeasurableSet.empty

private lemma tendsto_utility_of_tendsto (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {u : ℕ → CommoditySpace ℓ} {x : CommoditySpace ℓ}
    (hx : x ∈ ConsumptionSet ℓ) (hu_mem : ∀ n, u n ∈ ConsumptionSet ℓ)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ E.utility t ω (u n)) atTop (𝓝 (E.utility t ω x)) :=
  (hA2.2 t ω x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hu_mem⟩)

private lemma eventually_lt_of_tendsto_lt {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hab : a < b) :
    ∀ᶠ n in atTop, f n < g n :=
  ((tendsto_order.mp (hg.sub hf)).1 0 (sub_pos.mpr hab)).mono fun _ h ↦ sub_pos.mp h

/-- Sequential closed-graph property of individual Walrasian demand on $\Delta$: under
$({\bf A}_2)$, if $p_n \to p$ in $\Delta$, then
$\limsup_{n \to \infty} (B \cap C)(t, \omega, p_n) \subseteq (B \cap C)(t, \omega, p)$. -/
theorem seqSetLimsup_demandSet_subset (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (t : T) (ω : Ω) {pSeq : ℕ → CommoditySpace ℓ} {p : CommoditySpace ℓ}
    (hpSeq : ∀ n, pSeq n ∈ PriceSimplex ℓ) (hp : p ∈ PriceSimplex ℓ)
    (htend : Tendsto pSeq atTop (𝓝 p)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ E.demandSet t ω (pSeq n)) ⊆ E.demandSet t ω p := by
  intro y hy
  obtain ⟨φ, ySeq, hφ_mono, hy_lim, hy_mem⟩ :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hy
  let qSeq : ℕ → CommoditySpace ℓ := fun k ↦ pSeq (φ k)
  have hq_mem : ∀ k, qSeq k ∈ PriceSimplex ℓ := fun k ↦ hpSeq (φ k)
  have hq_lim : Tendsto qSeq atTop (𝓝 p) := htend.comp hφ_mono.tendsto_atTop
  have hy_cons : y ∈ ConsumptionSet ℓ :=
    (isClosed_consumptionSet ℓ).mem_of_tendsto hy_lim
      (Eventually.of_forall fun k ↦ (hy_mem k).1.1)
  have hy_budget : inner ℝ p y ≤ inner ℝ p (E.endowment t ω) :=
    le_of_tendsto_of_tendsto' (hq_lim.inner hy_lim) (hq_lim.inner tendsto_const_nhds)
      fun k ↦ (hy_mem k).1.2
  refine ⟨⟨hy_cons, hy_budget⟩, hy_cons, fun w hw ↦ ?_⟩
  have hut_y : Tendsto (fun k ↦ E.utility t ω (ySeq k)) atTop (𝓝 (E.utility t ω y)) :=
    tendsto_utility_of_tendsto E hA2 t ω hy_cons (fun k ↦ (hy_mem k).1.1) hy_lim
  have hw_nn : 0 ≤ inner ℝ p (E.endowment t ω) := by
    have h0 := (E.zero_mem_budgetSet t ω hp.1).2
    rwa [inner_zero_right] at h0
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · have hw_zero : w = 0 :=
      eq_zero_of_mem_consumptionSet_of_inner_nonpos hp.2.1 hw.1 (hw.2.trans hw0.symm.le)
    subst hw_zero
    exact ge_of_tendsto' hut_y fun k ↦
      (hy_mem k).2.2 0 (E.zero_mem_budgetSet t ω (hq_mem k).1)
  · let wSeq : ℕ → CommoditySpace ℓ := fun m ↦ ((1 - 1 / ((m : ℝ) + 1)) : ℝ) • w
    have hwSeq_cons : ∀ m, wSeq m ∈ ConsumptionSet ℓ := fun m ↦ by
      refine smul_mem_consumptionSet ?_ hw.1
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hwSeq_ut_le : ∀ m, E.utility t ω (wSeq m) ≤ E.utility t ω y := by
      intro m
      let θ : ℝ := 1 - 1 / ((m : ℝ) + 1)
      have hθ_nn : 0 ≤ θ := by
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        dsimp only [θ]; linarith
      have hθ_lt1 : θ < 1 := by
        have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
        dsimp only [θ]; linarith
      have hstrict : inner ℝ p (wSeq m) < inner ℝ p (E.endowment t ω) := by
        change inner ℝ p (θ • w) < inner ℝ p (E.endowment t ω)
        rw [inner_smul_right]
        have hpw_nn : 0 ≤ inner ℝ p w := by
          rw [inner_commoditySpace_eq_sum]
          exact Finset.sum_nonneg fun h _ ↦ mul_nonneg (hp.1 h) (hw.1 h)
        calc θ * inner ℝ p w
            ≤ θ * inner ℝ p (E.endowment t ω) := mul_le_mul_of_nonneg_left hw.2 hθ_nn
          _ < 1 * inner ℝ p (E.endowment t ω) := mul_lt_mul_of_pos_right hθ_lt1 hw_pos
          _ = inner ℝ p (E.endowment t ω) := one_mul _
      have hev_lt : ∀ᶠ k in atTop,
          inner ℝ (qSeq k) (wSeq m) < inner ℝ (qSeq k) (E.endowment t ω) :=
        eventually_lt_of_tendsto_lt (hq_lim.inner tendsto_const_nhds)
          (hq_lim.inner tendsto_const_nhds) hstrict
      refine ge_of_tendsto hut_y (hev_lt.mono fun k hk ↦ ?_)
      exact (hy_mem k).2.2 (wSeq m) ⟨hwSeq_cons m, hk.le⟩
    have hθ_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hwSeq_lim : Tendsto wSeq atTop (𝓝 w) := by
      simpa [wSeq] using hθ_lim.smul_const w
    have hwSeq_ut_lim : Tendsto (fun m ↦ E.utility t ω (wSeq m)) atTop (𝓝 (E.utility t ω w)) :=
      tendsto_utility_of_tendsto E hA2 t ω hw.1 hwSeq_cons hwSeq_lim
    exact le_of_tendsto' hwSeq_ut_lim hwSeq_ut_le

end DemandMeasurabilityAndClosedGraph

/-! ### Part 2: Kakutani Approximate Equilibria on Truncated Price Simplices -/

section TruncatedSimplexKakutani

private noncomputable def truncEps (ℓ k : ℕ) : ℝ := (((k : ℝ) + 1) * (ℓ : ℝ))⁻¹

private lemma truncEps_pos (ℓ : ℕ) [NeZero ℓ] (k : ℕ) : 0 < truncEps ℓ k := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  unfold truncEps
  positivity

private lemma truncEps_le_inv_dim (ℓ : ℕ) [NeZero ℓ] (k : ℕ) : truncEps ℓ k ≤ (ℓ : ℝ)⁻¹ := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  unfold truncEps
  exact inv_anti₀ hℓ (by nlinarith)

private lemma tendsto_truncEps_zero (ℓ : ℕ) :
    Tendsto (truncEps ℓ) atTop (𝓝 0) := by
  have heq : truncEps ℓ = fun k : ℕ ↦ (ℓ : ℝ)⁻¹ * (1 / ((k : ℝ) + 1)) := by
    ext k; unfold truncEps; field_simp
  rw [heq]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ℓ : ℝ)⁻¹

private def truncatedSimplex (ℓ k : ℕ) : Set (CommoditySpace ℓ) :=
  {p ∈ ConsumptionSet ℓ | (∀ h : Fin ℓ, truncEps ℓ k ≤ p h) ∧ ∑ h : Fin ℓ, p h = 1}

private noncomputable def uniformPrice (ℓ : ℕ) : CommoditySpace ℓ :=
  WithLp.toLp 2 (fun _ : Fin ℓ ↦ (ℓ : ℝ)⁻¹)

private lemma uniformPrice_mem_truncatedSimplex (ℓ : ℕ) [NeZero ℓ] (k : ℕ) :
    uniformPrice ℓ ∈ truncatedSimplex ℓ k := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  exact ⟨fun _ ↦ inv_nonneg.mpr hℓ.le, fun _ ↦ truncEps_le_inv_dim ℓ k,
    by simp [uniformPrice, hℓ.ne']⟩

private lemma truncatedSimplex_nonempty (ℓ : ℕ) [NeZero ℓ] (k : ℕ) :
    (truncatedSimplex ℓ k).Nonempty :=
  ⟨uniformPrice ℓ, uniformPrice_mem_truncatedSimplex ℓ k⟩

private lemma truncatedSimplex_subset_priceSimplex (ℓ : ℕ) [NeZero ℓ] (k : ℕ) :
    truncatedSimplex ℓ k ⊆ PriceSimplex ℓ :=
  fun _ ⟨hp0, hpe, hps⟩ ↦ ⟨hp0, fun h ↦ (truncEps_pos ℓ k).trans_le (hpe h), hps⟩

private lemma isClosed_truncatedSimplex (ℓ k : ℕ) : IsClosed (truncatedSimplex ℓ k) := by
  have heq : truncatedSimplex ℓ k = ConsumptionSet ℓ ∩
      (⋂ h : Fin ℓ, (fun p : CommoditySpace ℓ ↦ p h) ⁻¹' Set.Ici (truncEps ℓ k)) ∩
      {p : CommoditySpace ℓ | (∑ h : Fin ℓ, p h) = 1} := by
    ext p
    simp [truncatedSimplex, and_assoc]
  rw [heq]
  refine ((isClosed_consumptionSet ℓ).inter ?_).inter ?_
  · exact isClosed_iInter fun h ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ h)
  · exact isClosed_eq (continuous_finsetSum _ fun h _ ↦ PiLp.continuous_apply 2 _ h)
      continuous_const

private lemma isCompact_truncatedSimplex (ℓ : ℕ) [NeZero ℓ] (k : ℕ) :
    IsCompact (truncatedSimplex ℓ k) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_truncatedSimplex ℓ k)
    ((isBounded_priceSimplex ℓ).subset (truncatedSimplex_subset_priceSimplex ℓ k))

private lemma convex_truncatedSimplex (ℓ k : ℕ) : Convex ℝ (truncatedSimplex ℓ k) := by
  rintro p ⟨hp0, hpe, hps⟩ q ⟨hq0, hqe, hqs⟩ a b ha hb hab
  refine ⟨convex_consumptionSet ℓ hp0 hq0 ha hb hab, fun h ↦ ?_, ?_⟩
  · change truncEps ℓ k ≤ a * p h + b * q h
    calc truncEps ℓ k = a * truncEps ℓ k + b * truncEps ℓ k := by rw [← add_mul, hab, one_mul]
      _ ≤ a * p h + b * q h :=
        add_le_add (mul_le_mul_of_nonneg_left (hpe h) ha) (mul_le_mul_of_nonneg_left (hqe h) hb)
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hps, hqs, hab]

private noncomputable def endowmentSum (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω) (t : T) : ℝ :=
  ∑ h : Fin ℓ, E.endowment t ω h

private lemma endowmentSum_nonneg (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω) (t : T) :
    0 ≤ endowmentSum E ω t :=
  Finset.sum_nonneg fun h _ ↦ E.endowment_nonneg t ω h

private lemma integrable_endowmentSum (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω) :
    Integrable (endowmentSum E ω) E.μ :=
  integrable_finsetSum _ fun h _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) h).integrable_comp (E.endowment_integrable ω)

private lemma norm_le_of_mem_demandSet [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (t : T) (ω : Ω) {p y : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ minPrice p) (hy : y ∈ E.demandSet t ω p) :
    ‖y‖ ≤ c⁻¹ * Real.sqrt ℓ * endowmentSum E ω t := by
  have hy_box := E.budgetSet_subset_truncationBox t ω hp hy.1
  have hγ_le : E.endowmentBoundScalar t ω p ≤ c⁻¹ * endowmentSum E ω t :=
    mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hc_le) (endowmentSum_nonneg E ω t)
  have hsq : ‖y‖ ^ 2 ≤ (c⁻¹ * Real.sqrt ℓ * endowmentSum E ω t) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ h : Fin ℓ, y h ^ 2
        ≤ ∑ _h : Fin ℓ, (c⁻¹ * endowmentSum E ω t) ^ 2 :=
          Finset.sum_le_sum fun h _ ↦ pow_le_pow_left₀ (hy_box.1 h) ((hy_box.2 h).trans hγ_le) 2
      _ = (ℓ : ℝ) * (c⁻¹ * endowmentSum E ω t) ^ 2 := by simp
      _ = (c⁻¹ * Real.sqrt ℓ * endowmentSum E ω t) ^ 2 := by
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (endowmentSum_nonneg E ω t))

private noncomputable def excessDemandSet (E : DifferentialInfoEconomy T Ω ℓ) (ω : Ω)
    (p : CommoditySpace ℓ) : Set (CommoditySpace ℓ) :=
  MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.demandSet t ω p) -
    {∫ t, E.endowment t ω ∂E.μ}

private lemma mem_excessDemandSet_iff {E : DifferentialInfoEconomy T Ω ℓ} {ω : Ω}
    {p z : CommoditySpace ℓ} :
    z ∈ excessDemandSet E ω p ↔
      z + (∫ t, E.endowment t ω ∂E.μ) ∈
        MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.demandSet t ω p) := by
  simp only [excessDemandSet, Set.mem_sub, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, _, rfl, hyz⟩ ↦ by rwa [← hyz, sub_add_cancel],
    fun h ↦ ⟨z + ∫ t, E.endowment t ω ∂E.μ, h, _, rfl, add_sub_cancel_right _ _⟩⟩

private lemma excessDemandSet_nonempty [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (ω : Ω) {p : CommoditySpace ℓ}
    (hp : p ∈ PriceSimplex ℓ) :
    (excessDemandSet E ω p).Nonempty := by
  have hne_pt : ∀ t, (E.demandSet t ω p).Nonempty := fun t ↦ E.demandSet_nonempty hA2 t ω hp
  have hcl_pt : ∀ᵐ t ∂E.μ, IsClosed (E.demandSet t ω p) :=
    .of_forall fun t ↦ (E.isCompact_demandSet hA2 t ω hp).isClosed
  have hmeas := E.isEffrosMeasurable_demandSet hA1 hA2 ω hp
  let ξ : T → ℝ := fun t ↦ (minPrice p)⁻¹ * Real.sqrt ℓ * endowmentSum E ω t
  have hξ_int : Integrable ξ E.μ := (integrable_endowmentSum E ω).const_mul _
  have hbdd : ∀ᵐ t ∂E.μ, ∀ y ∈ E.demandSet t ω p, ‖y‖ ≤ ξ t :=
    .of_forall fun t _ hy ↦ norm_le_of_mem_demandSet E t ω hp (minPrice_pos hp) le_rfl hy
  obtain ⟨⟨y, hy⟩, -⟩ :=
    MeasureTheory.nonempty_and_isCompact_aumannIntegral hne_pt hcl_pt hmeas ⟨ξ, hξ_int, hbdd⟩
  rw [← MeasureTheory.aeAumannIntegral_eq_aumannIntegral_of_nonempty hne_pt] at hy
  exact ⟨y - ∫ t, E.endowment t ω ∂E.μ, mem_excessDemandSet_iff.mpr (by simpa using hy)⟩

private lemma convex_excessDemandSet (E : DifferentialInfoEconomy T Ω ℓ)
    (hA4 : E.AssumptionA4) (ω : Ω) (p : CommoditySpace ℓ) :
    Convex ℝ (excessDemandSet E ω p) :=
  (MeasureTheory.convex_aeAumannIntegral (.of_forall fun t ↦ E.convex_demandSet hA4 t ω p)).sub
    (convex_singleton _)

private lemma inner_eq_zero_of_mem_excessDemandSet [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA3 : E.AssumptionA3) (ω : Ω) {p z : CommoditySpace ℓ} (hp : p ∈ PriceSimplex ℓ)
    (hz : z ∈ excessDemandSet E ω p) :
    inner ℝ p z = 0 := by
  obtain ⟨g, ⟨hg_int, hg_mem⟩, hg_eq⟩ := mem_excessDemandSet_iff.mp hz
  have h1 : inner ℝ p (∫ t, g t ∂E.μ) = ∫ t, inner ℝ p (g t) ∂E.μ :=
    (ContinuousLinearMap.integral_comp_comm (innerSL ℝ p) hg_int).symm
  have h2 : inner ℝ p (∫ t, E.endowment t ω ∂E.μ) = ∫ t, inner ℝ p (E.endowment t ω) ∂E.μ :=
    (ContinuousLinearMap.integral_comp_comm (innerSL ℝ p) (E.endowment_integrable ω)).symm
  have hcongr : (fun t ↦ inner ℝ p (g t)) =ᵐ[E.μ] fun t ↦ inner ℝ p (E.endowment t ω) :=
    hg_mem.mono fun t ht ↦ E.inner_eq_of_mem_demandSet hA3 t ω hp ht
  have heq_z : z = (∫ t, g t ∂E.μ) - ∫ t, E.endowment t ω ∂E.μ := eq_sub_of_add_eq hg_eq.symm
  rw [heq_z, inner_sub_right, h1, h2, integral_congr_ae hcongr, sub_self]

private lemma mem_excessDemandSet_of_tendsto_truncatedSimplex [NeZero ℓ]
    (E : DifferentialInfoEconomy T Ω ℓ) (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (ω : Ω)
    (k : ℕ) {pSeq zSeq : ℕ → CommoditySpace ℓ} {p z : CommoditySpace ℓ}
    (hpSeq : ∀ n, pSeq n ∈ truncatedSimplex ℓ k) (hp : p ∈ truncatedSimplex ℓ k)
    (hzSeq : ∀ n, zSeq n ∈ excessDemandSet E ω (pSeq n))
    (htp : Tendsto pSeq atTop (𝓝 p)) (htz : Tendsto zSeq atTop (𝓝 z)) :
    z ∈ excessDemandSet E ω p := by
  let aBar : CommoditySpace ℓ := ∫ t, E.endowment t ω ∂E.μ
  let ySeq : ℕ → CommoditySpace ℓ := fun n ↦ zSeq n + aBar
  have hy_mem : ∀ n, ySeq n ∈
      MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.demandSet t ω (pSeq n)) :=
    fun n ↦ mem_excessDemandSet_iff.mp (hzSeq n)
  have hy_lim : Tendsto ySeq atTop (𝓝 (z + aBar)) := htz.add tendsto_const_nhds
  have h_in_limsup : z + aBar ∈ TopologicalSpace.seqSetLimsup
      (fun n ↦ MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.demandSet t ω (pSeq n))) :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, ySeq, strictMono_id, hy_lim, hy_mem⟩
  let ξ : T → ℝ := fun t ↦ (truncEps ℓ k)⁻¹ * Real.sqrt ℓ * endowmentSum E ω t
  have hξ_int : Integrable ξ E.μ := (integrable_endowmentSum E ω).const_mul _
  have hmeas : ∀ n, MeasureTheory.IsEffrosMeasurable (fun t ↦ E.demandSet t ω (pSeq n)) :=
    fun n ↦ E.isEffrosMeasurable_demandSet hA1 hA2 ω
      (truncatedSimplex_subset_priceSimplex ℓ k (hpSeq n))
  have hbdd : ∀ n, ∀ᵐ t ∂E.μ, ∀ y ∈ E.demandSet t ω (pSeq n), ‖y‖ ≤ ξ t :=
    fun n ↦ .of_forall fun t _ hy ↦ norm_le_of_mem_demandSet E t ω
      (truncatedSimplex_subset_priceSimplex ℓ k (hpSeq n)) (truncEps_pos ℓ k)
      (le_minPrice_iff.mpr (hpSeq n).2.1) hy
  have h_ae_limsup := MeasureTheory.seqSetLimsup_aeAumannIntegral_subset hmeas hξ_int hbdd
    h_in_limsup
  have h_sub_pt : ∀ t, TopologicalSpace.seqSetLimsup (fun n ↦ E.demandSet t ω (pSeq n)) ⊆
      E.demandSet t ω p :=
    fun t ↦ E.seqSetLimsup_demandSet_subset hA2 t ω
      (fun n ↦ truncatedSimplex_subset_priceSimplex ℓ k (hpSeq n))
      (truncatedSimplex_subset_priceSimplex ℓ k hp) htp
  exact mem_excessDemandSet_iff.mpr (MeasureTheory.aeAumannIntegral_mono h_sub_pt h_ae_limsup)

private def priceBestResponse (ℓ k : ℕ) (z : CommoditySpace ℓ) : Set (CommoditySpace ℓ) :=
  {q ∈ truncatedSimplex ℓ k | ∀ q' ∈ truncatedSimplex ℓ k, inner ℝ q' z ≤ inner ℝ q z}

private lemma priceBestResponse_nonempty (ℓ : ℕ) [NeZero ℓ] (k : ℕ) (z : CommoditySpace ℓ) :
    (priceBestResponse ℓ k z).Nonempty := by
  obtain ⟨q, hq_mem, hq_max⟩ := (isCompact_truncatedSimplex ℓ k).exists_isMaxOn
    (truncatedSimplex_nonempty ℓ k) (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
  exact ⟨q, hq_mem, fun q' hq' ↦ hq_max hq'⟩

private lemma convex_priceBestResponse (ℓ k : ℕ) (z : CommoditySpace ℓ) :
    Convex ℝ (priceBestResponse ℓ k z) := by
  rintro q₁ ⟨hq₁, hmax₁⟩ q₂ ⟨hq₂, hmax₂⟩ a b ha hb hab
  refine ⟨convex_truncatedSimplex ℓ k hq₁ hq₂ ha hb hab, fun q' hq' ↦ ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  calc inner ℝ q' z = a * inner ℝ q' z + b * inner ℝ q' z := by rw [← add_mul, hab, one_mul]
    _ ≤ a * inner ℝ q₁ z + b * inner ℝ q₂ z :=
      add_le_add (mul_le_mul_of_nonneg_left (hmax₁ q' hq') ha)
        (mul_le_mul_of_nonneg_left (hmax₂ q' hq') hb)

private lemma exists_truncatedEquilibrium [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (hA4 : E.AssumptionA4)
    (ω : Ω) (k : ℕ) :
    ∃ p ∈ truncatedSimplex ℓ k, ∃ z ∈ excessDemandSet E ω p,
      ∀ q ∈ truncatedSimplex ℓ k, inner ℝ q z ≤ 0 := by
  let aBar : CommoditySpace ℓ := ∫ t, E.endowment t ω ∂E.μ
  let ξ : T → ℝ := fun t ↦ (truncEps ℓ k)⁻¹ * Real.sqrt ℓ * endowmentSum E ω t
  have hξ_int : Integrable ξ E.μ := (integrable_endowmentSum E ω).const_mul _
  have hξ_nn : ∀ t, 0 ≤ ξ t := fun t ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (truncEps_pos ℓ k).le) (Real.sqrt_nonneg ℓ))
      (endowmentSum_nonneg E ω t)
  let R_k : ℝ := (∫ t, ξ t ∂E.μ) + ‖aBar‖
  have hRk_nn : 0 ≤ R_k := add_nonneg (integral_nonneg hξ_nn) (norm_nonneg aBar)
  let Z_k : Set (CommoditySpace ℓ) := Metric.closedBall 0 R_k
  have hED_sub : ∀ p ∈ truncatedSimplex ℓ k, excessDemandSet E ω p ⊆ Z_k := by
    intro p hp z hz
    obtain ⟨g, ⟨hg_int, hg_mem⟩, hg_eq⟩ := mem_excessDemandSet_iff.mp hz
    have hnorm_g : ∀ᵐ t ∂E.μ, ‖g t‖ ≤ ξ t := hg_mem.mono fun t ht ↦
      norm_le_of_mem_demandSet E t ω (truncatedSimplex_subset_priceSimplex ℓ k hp)
        (truncEps_pos ℓ k) (le_minPrice_iff.mpr hp.2.1) ht
    have hint_le : ‖∫ t, g t ∂E.μ‖ ≤ ∫ t, ξ t ∂E.μ :=
      (norm_integral_le_integral_norm g).trans (integral_mono_ae hg_int.norm hξ_int hnorm_g)
    have hz_eq : z = (∫ t, g t ∂E.μ) - aBar := eq_sub_of_add_eq hg_eq.symm
    rw [Metric.mem_closedBall, dist_zero_right, hz_eq]
    exact (norm_sub_le _ _).trans (by dsimp only [R_k]; gcongr)
  let K : Set (CommoditySpace ℓ × CommoditySpace ℓ) := truncatedSimplex ℓ k ×ˢ Z_k
  let Φ : CommoditySpace ℓ × CommoditySpace ℓ → Set (CommoditySpace ℓ × CommoditySpace ℓ) :=
    fun x ↦ priceBestResponse ℓ k x.2 ×ˢ excessDemandSet E ω x.1
  have hK_ne : K.Nonempty := (truncatedSimplex_nonempty ℓ k).prod ⟨0, mem_closedBall_self hRk_nn⟩
  have hK_cpct : IsCompact K := (isCompact_truncatedSimplex ℓ k).prod (isCompact_closedBall 0 R_k)
  have hK_conv : Convex ℝ K := (convex_truncatedSimplex ℓ k).prod (convex_closedBall 0 R_k)
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff_seq]
    intro xSeq ySeq x y hx hy hxSeq hySeq hmem htx hty
    refine ⟨⟨hy.1, fun q' hq' ↦ ?_⟩, ?_⟩
    · exact le_of_tendsto_of_tendsto'
        (tendsto_const_nhds.inner (continuous_snd.tendsto x |>.comp htx))
        ((continuous_fst.tendsto y |>.comp hty).inner (continuous_snd.tendsto x |>.comp htx))
        fun n ↦ (hmem n).1.2 q' hq'
    · exact mem_excessDemandSet_of_tendsto_truncatedSimplex E hA1 hA2 ω k
        (fun n ↦ (hxSeq n).1) hx.1 (fun n ↦ (hmem n).2)
        (continuous_fst.tendsto x |>.comp htx) (continuous_snd.tendsto y |>.comp hty)
  have hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty := fun x hx ↦
    (priceBestResponse_nonempty ℓ k x.2).prod
      (excessDemandSet_nonempty E hA1 hA2 ω (truncatedSimplex_subset_priceSimplex ℓ k hx.1))
  have hΦ_conv : ∀ x ∈ K, Convex ℝ (Φ x) := fun x _ ↦
    (convex_priceBestResponse ℓ k x.2).prod (convex_excessDemandSet E hA4 ω x.1)
  have hΦ_sub : ∀ x ∈ K, Φ x ⊆ K := fun x hx ↦
    Set.prod_mono (fun _ h ↦ h.1) (hED_sub x.1 hx.1)
  obtain ⟨⟨p, z⟩, ⟨hp, _⟩, hq_best, hz_ED⟩ :=
    exists_isKakutaniFixedPtOn_of_isCompact_of_convex hK_ne hK_cpct hK_conv
      hΦ_closed hΦ_ne hΦ_conv hΦ_sub
  have hpz0 : inner ℝ p z = 0 :=
    inner_eq_zero_of_mem_excessDemandSet E hA3 ω (truncatedSimplex_subset_priceSimplex ℓ k hp)
      hz_ED
  exact ⟨p, hp, z, hz_ED, fun q hq ↦ (hq_best.2 q hq).trans_eq hpz0⟩

end TruncatedSimplexKakutani

/-! ### Part 3: Boundary Blow-Up via Fatou's Lemma and Slice Walrasian Equilibrium -/

section EquilibriumExistence

private lemma tendsto_sum_demand_atTop (E : DifferentialInfoEconomy T Ω ℓ)
    (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (t : T) (ω : Ω)
    {pSeq fSeq : ℕ → CommoditySpace ℓ} {pStar : CommoditySpace ℓ} {h₀ : Fin ℓ}
    (hp_lim : Tendsto pSeq atTop (𝓝 pStar)) (hpStar0 : pStar h₀ = 0)
    (hw_pos : 0 < inner ℝ pStar (E.endowment t ω))
    (hf_mem : ∀ m, fSeq m ∈ E.demandSet t ω (pSeq m)) :
    Tendsto (fun m ↦ ∑ h : Fin ℓ, fSeq m h) atTop atTop := by
  by_contra hnot_top
  rw [Filter.tendsto_atTop_atTop] at hnot_top
  push Not at hnot_top
  obtain ⟨B, hB_freq⟩ := hnot_top
  have hfreq : ∃ᶠ m in atTop, ∑ h : Fin ℓ, fSeq m h ≤ B := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨m, hmN, hmlt⟩ := hB_freq N
    exact ⟨m, hmN, hmlt.le⟩
  obtain ⟨θ, hθ_mono, hθ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
  let M : ℝ := max B 0
  let box : Set (CommoditySpace ℓ) :=
    WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) M)
  have hbox_cpct : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hfθ_box : ∀ r, fSeq (θ r) ∈ box := by
    intro r
    refine ⟨(fSeq (θ r)).ofLp, fun h _ ↦ ⟨(hf_mem (θ r)).1.1 h, ?_⟩, rfl⟩
    exact (Finset.single_le_sum (fun i _ ↦ (hf_mem (θ r)).1.1 i) (Finset.mem_univ h)).trans
      ((hθ_le r).trans (le_max_left B 0))
  obtain ⟨xStar, _, σ, hσ_mono, hx_lim⟩ := hbox_cpct.tendsto_subseq hfθ_box
  let qSub : ℕ → CommoditySpace ℓ := fun j ↦ pSeq (θ (σ j))
  let xSub : ℕ → CommoditySpace ℓ := fun j ↦ fSeq (θ (σ j))
  have hqSub_lim : Tendsto qSub atTop (𝓝 pStar) :=
    hp_lim.comp (hθ_mono.comp hσ_mono).tendsto_atTop
  have hxSub_mem : ∀ j, xSub j ∈ E.demandSet t ω (qSub j) := fun j ↦ hf_mem (θ (σ j))
  have hxStar_cons : xStar ∈ ConsumptionSet ℓ :=
    (isClosed_consumptionSet ℓ).mem_of_tendsto hx_lim
      (Eventually.of_forall fun j ↦ (hxSub_mem j).1.1)
  have hxStar_budget : inner ℝ pStar xStar ≤ inner ℝ pStar (E.endowment t ω) :=
    le_of_tendsto_of_tendsto' (hqSub_lim.inner hx_lim) (hqSub_lim.inner tendsto_const_nhds)
      fun j ↦ (hxSub_mem j).1.2
  let e₀ : CommoditySpace ℓ := WithLp.toLp 2 (fun h : Fin ℓ ↦ if h = h₀ then (1 : ℝ) else 0)
  have he₀_cons : e₀ ∈ ConsumptionSet ℓ := fun h ↦ by
    change 0 ≤ if h = h₀ then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have he₀_pos : 0 < e₀ := by
    refine pos_iff_mem_consumptionSet_and_ne_zero.mpr ⟨he₀_cons, fun h0 ↦ ?_⟩
    have h1 : e₀ h₀ = 0 := by simp [h0]
    simp [e₀] at h1
  have hpe₀ : inner ℝ pStar e₀ = 0 := by
    rw [inner_commoditySpace_eq_sum, Finset.sum_eq_single h₀]
    · simp [e₀, hpStar0]
    · intro i _ hih; simp [e₀, hih]
    · intro hh; exact absurd (Finset.mem_univ h₀) hh
  have hxpe₀_cons : xStar + e₀ ∈ ConsumptionSet ℓ := add_mem_consumptionSet hxStar_cons he₀_cons
  have hxpe₀_ut : E.utility t ω xStar < E.utility t ω (xStar + e₀) :=
    hA3 t ω xStar hxStar_cons e₀ he₀_pos
  let yScale : ℕ → CommoditySpace ℓ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • (xStar + e₀)
  have hyScale_cons : ∀ n, yScale n ∈ ConsumptionSet ℓ := fun n ↦ by
    refine smul_mem_consumptionSet ?_ hxpe₀_cons
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hα_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hinv.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast; ring_nf
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hyScale_lim : Tendsto yScale atTop (𝓝 (xStar + e₀)) := by
    simpa [yScale] using hα_lim.smul_const (xStar + e₀)
  have hyScale_ut_lim : Tendsto (fun n ↦ E.utility t ω (yScale n)) atTop
      (𝓝 (E.utility t ω (xStar + e₀))) :=
    tendsto_utility_of_tendsto E hA2 t ω hxpe₀_cons hyScale_cons hyScale_lim
  obtain ⟨n₀, hn₀_ut⟩ :=
    ((tendsto_order.mp hyScale_ut_lim).1 (E.utility t ω xStar) hxpe₀_ut).exists
  let yHat : CommoditySpace ℓ := yScale n₀
  let α₀ : ℝ := 1 - 1 / ((n₀ : ℝ) + 2)
  have hα₀_pos : 0 < α₀ := by
    have hlt : 1 / ((n₀ : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [α₀]; linarith
  have hα₀_lt1 : α₀ < 1 := by
    have hpos : 0 < 1 / ((n₀ : ℝ) + 2) := by positivity
    dsimp only [α₀]; linarith
  have hyHat_strict : inner ℝ pStar yHat < inner ℝ pStar (E.endowment t ω) := by
    change inner ℝ pStar (α₀ • (xStar + e₀)) < inner ℝ pStar (E.endowment t ω)
    rw [inner_smul_right, inner_add_right, hpe₀, add_zero]
    calc α₀ * inner ℝ pStar xStar
        ≤ α₀ * inner ℝ pStar (E.endowment t ω) :=
          mul_le_mul_of_nonneg_left hxStar_budget hα₀_pos.le
      _ < 1 * inner ℝ pStar (E.endowment t ω) := mul_lt_mul_of_pos_right hα₀_lt1 hw_pos
      _ = inner ℝ pStar (E.endowment t ω) := one_mul _
  have hev_budget : ∀ᶠ j in atTop,
      inner ℝ (qSub j) yHat < inner ℝ (qSub j) (E.endowment t ω) :=
    eventually_lt_of_tendsto_lt (hqSub_lim.inner tendsto_const_nhds)
      (hqSub_lim.inner tendsto_const_nhds) hyHat_strict
  have hut_xSub : Tendsto (fun j ↦ E.utility t ω (xSub j)) atTop (𝓝 (E.utility t ω xStar)) :=
    tendsto_utility_of_tendsto E hA2 t ω hxStar_cons (fun j ↦ (hxSub_mem j).1.1) hx_lim
  have hev_ut : ∀ᶠ j in atTop, E.utility t ω (xSub j) < E.utility t ω yHat :=
    (tendsto_order.mp hut_xSub).2 (E.utility t ω yHat) hn₀_ut
  obtain ⟨j, hj_bud, hj_ut⟩ := (hev_budget.and hev_ut).exists
  have hyHat_bud : yHat ∈ E.budgetSet t ω (qSub j) := ⟨hyScale_cons n₀, hj_bud.le⟩
  exact hj_ut.not_ge ((hxSub_mem j).2.2 yHat hyHat_bud)

/-- Existence of a deterministic slice Walrasian equilibrium: under $({\bf A}_1)$–$({\bf A}_4)$,
for every state of nature $\omega \in \Omega$, there exist an integrable consumption allocation
$g : T \to \mathbb{R}^\ell_+$ and a strictly positive normalized price vector $p \in \Delta$
forming a Walrasian equilibrium of the deterministic economy $\mathscr{E}(\omega)$. -/
theorem exists_deterministicWalrasianEquilibrium [NeZero ℓ] (E : DifferentialInfoEconomy T Ω ℓ)
    (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2) (hA3 : E.AssumptionA3) (hA4 : E.AssumptionA4)
    (ω : Ω) :
    ∃ (g : T → CommoditySpace ℓ) (p : CommoditySpace ℓ),
      E.IsDeterministicWalrasianEquilibrium ω g p := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  let aBar : CommoditySpace ℓ := ∫ t, E.endowment t ω ∂E.μ
  choose pSeq hp_trunc zSeq hz_ED hz_var using
    fun k ↦ exists_truncatedEquilibrium E hA1 hA2 hA3 hA4 ω k
  choose gSeq hg_sel hg_eq using fun k ↦ mem_excessDemandSet_iff.mp (hz_ED k)
  have hz_sum_nonpos : ∀ k, ∑ h : Fin ℓ, zSeq k h ≤ 0 := by
    intro k
    have hq0 := hz_var k (uniformPrice ℓ) (uniformPrice_mem_truncatedSimplex ℓ k)
    rw [inner_commoditySpace_eq_sum] at hq0
    have hrew : (∑ h : Fin ℓ, uniformPrice ℓ h * zSeq k h) =
        (ℓ : ℝ)⁻¹ * ∑ h : Fin ℓ, zSeq k h := by
      simp [uniformPrice, ← Finset.mul_sum]
    rw [hrew] at hq0
    exact nonpos_of_mul_nonpos_right hq0 (inv_pos.mpr hℓ_pos)
  have hy_coord_bounds : ∀ k (h : Fin ℓ),
      0 ≤ (zSeq k + aBar) h ∧ (zSeq k + aBar) h ≤ ∑ i : Fin ℓ, aBar i := by
    intro k h
    have hy_eq : zSeq k + aBar = ∫ t, gSeq k t ∂E.μ := (hg_eq k).symm
    have hproj : ∀ i : Fin ℓ, (∫ t, gSeq k t ∂E.μ) i = ∫ t, gSeq k t i ∂E.μ := fun i ↦
      (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) (hg_sel k).1).symm
    have hnn_all : ∀ i : Fin ℓ, 0 ≤ (zSeq k + aBar) i := by
      intro i
      rw [hy_eq, hproj i]
      exact integral_nonneg_of_ae ((hg_sel k).2.mono fun t ht ↦ ht.1.1 i)
    refine ⟨hnn_all h, ?_⟩
    calc (zSeq k + aBar) h
        ≤ ∑ i : Fin ℓ, (zSeq k + aBar) i :=
          Finset.single_le_sum (fun i _ ↦ hnn_all i) (Finset.mem_univ h)
      _ = (∑ i : Fin ℓ, zSeq k i) + ∑ i : Fin ℓ, aBar i := Finset.sum_add_distrib
      _ ≤ ∑ i : Fin ℓ, aBar i := add_le_of_nonpos_left (hz_sum_nonpos k)
  let M_tot : ℝ := ∑ i : Fin ℓ, aBar i
  let P_box : Set (CommoditySpace ℓ) :=
    WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) 1)
  let Z_box : Set (CommoditySpace ℓ) :=
    WithLp.toLp 2 '' Set.pi Set.univ (fun h : Fin ℓ ↦ Set.Icc (-aBar h) (M_tot - aBar h))
  have hPZ_cpct : IsCompact (P_box ×ˢ Z_box) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _))
  have hpz_mem : ∀ k, (pSeq k, zSeq k) ∈ P_box ×ˢ Z_box := by
    intro k
    have hp_pr := truncatedSimplex_subset_priceSimplex ℓ k (hp_trunc k)
    refine ⟨⟨(pSeq k).ofLp, fun h _ ↦ ⟨hp_pr.1 h, coord_le_one_of_mem_priceSimplex hp_pr h⟩, rfl⟩,
      ⟨(zSeq k).ofLp, fun h _ ↦ ?_, rfl⟩⟩
    obtain ⟨h0, hM⟩ := hy_coord_bounds k h
    have hadd : (zSeq k + aBar) h = zSeq k h + aBar h := rfl
    exact ⟨by linarith, by linarith⟩
  obtain ⟨⟨pStar, zStar⟩, _, ψ, hψ_mono, hpz_lim⟩ := hPZ_cpct.tendsto_subseq hpz_mem
  have hp_lim : Tendsto (fun m ↦ pSeq (ψ m)) atTop (𝓝 pStar) :=
    (continuous_fst.tendsto (pStar, zStar)).comp hpz_lim
  have hz_lim : Tendsto (fun m ↦ zSeq (ψ m)) atTop (𝓝 zStar) :=
    (continuous_snd.tendsto (pStar, zStar)).comp hpz_lim
  have hpStar_cons : pStar ∈ ConsumptionSet ℓ :=
    (isClosed_consumptionSet ℓ).mem_of_tendsto hp_lim
      (Eventually.of_forall fun m ↦ (hp_trunc (ψ m)).1)
  have hpStar_sum : ∑ h : Fin ℓ, pStar h = 1 := by
    have hcont : Continuous (fun p : CommoditySpace ℓ ↦ ∑ h : Fin ℓ, p h) :=
      continuous_finsetSum _ fun h _ ↦ PiLp.continuous_apply 2 _ h
    refine tendsto_nhds_unique ((hcont.tendsto pStar).comp hp_lim) ?_
    have hconst : (fun m ↦ ∑ h : Fin ℓ, pSeq (ψ m) h) = fun _ ↦ (1 : ℝ) :=
      funext fun m ↦ (hp_trunc (ψ m)).2.2
    simp [Function.comp_def, hconst]
  have hzStar_simplex : ∀ q ∈ PriceSimplex ℓ, inner ℝ q zStar ≤ 0 := by
    intro q hq
    have hε_lim : Tendsto (fun m ↦ truncEps ℓ (ψ m)) atTop (𝓝 0) :=
      (tendsto_truncEps_zero ℓ).comp hψ_mono.tendsto_atTop
    have hev : ∀ᶠ m in atTop, truncEps ℓ (ψ m) < minPrice q :=
      (tendsto_order.mp hε_lim).2 (minPrice q) (minPrice_pos hq)
    refine le_of_tendsto (tendsto_const_nhds.inner hz_lim) (hev.mono fun m hm ↦ ?_)
    exact hz_var (ψ m) q ⟨hq.1, fun h ↦ hm.le.trans (minPrice_le q h), hq.2.2⟩
  have hzStar_nonpos : ∀ h : Fin ℓ, zStar h ≤ 0 := by
    intro h₀
    let e₀ : CommoditySpace ℓ := WithLp.toLp 2 (fun h : Fin ℓ ↦ if h = h₀ then (1 : ℝ) else 0)
    let qn : ℕ → CommoditySpace ℓ := fun n ↦
      ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • e₀ + (1 / ((n : ℝ) + 2) : ℝ) • uniformPrice ℓ
    have hqn_mem : ∀ n, qn n ∈ PriceSimplex ℓ := by
      intro n
      let α : ℝ := 1 - 1 / ((n : ℝ) + 2)
      let β : ℝ := 1 / ((n : ℝ) + 2)
      have hβ_pos : 0 < β := by positivity
      have hα_pos : 0 < α := by
        have hlt : β < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        dsimp only [α]; linarith
      have hab : α + β = 1 := sub_add_cancel 1 _
      have he₀_cons : e₀ ∈ ConsumptionSet ℓ := fun i ↦ by
        change 0 ≤ if i = h₀ then (1 : ℝ) else 0
        split_ifs <;> norm_num
      have hu_pr : uniformPrice ℓ ∈ PriceSimplex ℓ :=
        truncatedSimplex_subset_priceSimplex ℓ 0 (uniformPrice_mem_truncatedSimplex ℓ 0)
      refine ⟨convex_consumptionSet ℓ he₀_cons hu_pr.1 hα_pos.le hβ_pos.le hab, fun i ↦ ?_, ?_⟩
      · change 0 < α * e₀ i + β * uniformPrice ℓ i
        exact add_pos_of_nonneg_of_pos (mul_nonneg hα_pos.le (he₀_cons i))
          (mul_pos hβ_pos (hu_pr.2.1 i))
      · have he₀_sum : ∑ i : Fin ℓ, e₀ i = 1 := by
          rw [Finset.sum_eq_single h₀]
          · simp [e₀]
          · intro i _ hi; simp [e₀, hi]
          · intro hh; exact absurd (Finset.mem_univ h₀) hh
        change ∑ i : Fin ℓ, (α * e₀ i + β * uniformPrice ℓ i) = 1
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, he₀_sum, hu_pr.2.2, hab]
    have hqn_lim : Tendsto qn atTop (𝓝 e₀) := by
      have hβ_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (hinv.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; push_cast; ring_nf
      have hα_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hβ_lim
      simpa [qn] using (hα_lim.smul_const e₀).add (hβ_lim.smul_const (uniformPrice ℓ))
    have he₀_le : inner ℝ e₀ zStar ≤ 0 :=
      le_of_tendsto' (hqn_lim.inner tendsto_const_nhds) fun n ↦ hzStar_simplex (qn n) (hqn_mem n)
    have he₀_eq : inner ℝ e₀ zStar = zStar h₀ := by
      rw [inner_commoditySpace_eq_sum, Finset.sum_eq_single h₀]
      · simp [e₀]
      · intro i _ hi; simp [e₀, hi]
      · intro hh; exact absurd (Finset.mem_univ h₀) hh
    rwa [he₀_eq] at he₀_le
  have hpStar_pos : StrictlyPositive pStar := by
    intro h₀
    refine lt_of_le_of_ne (hpStar_cons h₀) fun hzero ↦ ?_
    have hpStar0 : pStar h₀ = 0 := hzero.symm
    have hex_h₁ : ∃ h₁ : Fin ℓ, 0 < pStar h₁ := by
      by_contra! hall_le
      have hall0 : ∀ h : Fin ℓ, pStar h = 0 := fun h ↦ le_antisymm (hall_le h) (hpStar_cons h)
      simp [hall0] at hpStar_sum
    obtain ⟨h₁, hh₁_pos⟩ := hex_h₁
    have haBar_inner_pos : 0 < inner ℝ pStar aBar := by
      rw [inner_commoditySpace_eq_sum]
      exact lt_of_lt_of_le (mul_pos hh₁_pos (hA1.2 ω h₁))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hpStar_cons i) (hA1.2 ω i).le)
          (Finset.mem_univ h₁))
    have hint_inner_pos : 0 < ∫ t, inner ℝ pStar (E.endowment t ω) ∂E.μ := by
      have heq : (∫ t, inner ℝ pStar (E.endowment t ω) ∂E.μ) = inner ℝ pStar aBar :=
        ContinuousLinearMap.integral_comp_comm (innerSL ℝ pStar) (E.endowment_integrable ω)
      rwa [heq]
    let wFn : T → ℝ := fun t ↦ inner ℝ pStar (E.endowment t ω)
    have hw_meas : Measurable wFn :=
      (continuous_const.inner continuous_id').measurable.comp (hA1.measurable_endowment_left ω)
    have hw_nn : ∀ t, 0 ≤ wFn t := fun t ↦ by
      dsimp only [wFn]
      rw [inner_commoditySpace_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpStar_cons i) (E.endowment_nonneg t ω i)
    let S : Set T := {t : T | 0 < wFn t}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hw_meas
    have hμS_ne : E.μ S ≠ 0 := by
      intro hnull
      have hae0 : wFn =ᵐ[E.μ] fun _ ↦ (0 : ℝ) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hnull
        exact lt_of_le_of_ne (hw_nn t) (Ne.symm ht)
      have hint0 : ∫ t, wFn t ∂E.μ = 0 := by simp [integral_congr_ae hae0]
      exact hint_inner_pos.ne' hint0
    let f_m : ℕ → T → CommoditySpace ℓ :=
      fun m ↦ (hg_sel (ψ m)).1.aestronglyMeasurable.mk (gSeq (ψ m))
    have hf_meas : ∀ m, Measurable (f_m m) :=
      fun m ↦ (hg_sel (ψ m)).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf_ae : ∀ m, f_m m =ᵐ[E.μ] gSeq (ψ m) :=
      fun m ↦ (hg_sel (ψ m)).1.aestronglyMeasurable.ae_eq_mk.symm
    have hf_int : ∀ m, Integrable (f_m m) E.μ := fun m ↦ (hg_sel (ψ m)).1.congr (hf_ae m).symm
    have hf_mem_ae : ∀ᵐ t ∂E.μ, ∀ m, f_m m t ∈ E.demandSet t ω (pSeq (ψ m)) :=
      eventually_countable_forall.mpr fun m ↦
        (hf_ae m).and (hg_sel (ψ m)).2 |>.mono fun _ ⟨heq, hmem⟩ ↦ heq ▸ hmem
    let u_m : ℕ → T → ℝ≥0∞ := fun m t ↦ ENNReal.ofReal (∑ h : Fin ℓ, f_m m t h)
    have hu_meas : ∀ m, Measurable (u_m m) := fun m ↦
      ENNReal.measurable_ofReal.comp
        (Finset.measurable_sum Finset.univ fun h _ ↦
          (PiLp.continuous_apply 2 _ h).measurable.comp (hf_meas m))
    have hfatou : (∫⁻ t in S, Filter.liminf (fun m ↦ u_m m t) atTop ∂E.μ) ≤
        Filter.liminf (fun m ↦ ∫⁻ t in S, u_m m t ∂E.μ) atTop :=
      MeasureTheory.lintegral_liminf_le hu_meas
    have hliminf_top_ae : (fun t ↦ Filter.liminf (fun m ↦ u_m m t) atTop) =ᵐ[E.μ.restrict S]
        fun _ ↦ (∞ : ℝ≥0∞) := by
      filter_upwards [ae_restrict_of_ae hf_mem_ae, ae_restrict_mem hS_meas] with t hall htS
      have hblow := tendsto_sum_demand_atTop E hA2 hA3 t ω hp_lim hpStar0 htS hall
      have htop : Tendsto (fun m ↦ u_m m t) atTop (𝓝 ∞) :=
        ENNReal.tendsto_ofReal_atTop.comp hblow
      exact htop.liminf_eq
    have hlhs_top : (∫⁻ t in S, Filter.liminf (fun m ↦ u_m m t) atTop ∂E.μ) = ∞ := by
      rw [lintegral_congr_ae hliminf_top_ae, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.top_mul hμS_ne
    have hrhs_bdd : ∀ m, (∫⁻ t in S, u_m m t ∂E.μ) ≤ ENNReal.ofReal M_tot := by
      intro m
      let sFn : T → ℝ := fun t ↦ ∑ h : Fin ℓ, f_m m t h
      have hs_int : Integrable sFn E.μ := integrable_finsetSum _ fun h _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) h).integrable_comp (hf_int m)
      have hs_nn : 0 ≤ᵐ[E.μ] sFn := hf_mem_ae.mono fun t ht ↦
        Finset.sum_nonneg fun h _ ↦ (ht m).1.1 h
      have hs_int_le : ∫ t, sFn t ∂E.μ ≤ M_tot := by
        have heq1 : (∫ t, sFn t ∂E.μ) = ∑ h : Fin ℓ, ∫ t, f_m m t h ∂E.μ :=
          integral_finsetSum _ fun h _ ↦
            (EuclideanSpace.proj (𝕜 := ℝ) h).integrable_comp (hf_int m)
        have heq2 : ∀ h : Fin ℓ, (∫ t, f_m m t h ∂E.μ) = (zSeq (ψ m) + aBar) h := by
          intro h
          calc (∫ t, f_m m t h ∂E.μ)
              = (EuclideanSpace.proj (𝕜 := ℝ) h) (∫ t, f_m m t ∂E.μ) :=
                ContinuousLinearMap.integral_comp_comm
                  (EuclideanSpace.proj (𝕜 := ℝ) h) (hf_int m)
            _ = (EuclideanSpace.proj (𝕜 := ℝ) h) (∫ t, gSeq (ψ m) t ∂E.μ) := by
                rw [integral_congr_ae (hf_ae m)]
            _ = (zSeq (ψ m) + aBar) h := by rw [hg_eq (ψ m)]; rfl
        rw [heq1]
        simp_rw [heq2]
        calc ∑ h : Fin ℓ, (zSeq (ψ m) + aBar) h
            = (∑ h : Fin ℓ, zSeq (ψ m) h) + M_tot := Finset.sum_add_distrib
          _ ≤ M_tot := add_le_of_nonpos_left (hz_sum_nonpos (ψ m))
      calc (∫⁻ t in S, u_m m t ∂E.μ)
          ≤ ∫⁻ t, u_m m t ∂E.μ := setLIntegral_le_lintegral S (u_m m)
        _ = ENNReal.ofReal (∫ t, sFn t ∂E.μ) :=
            (ofReal_integral_eq_lintegral_ofReal hs_int hs_nn).symm
        _ ≤ ENNReal.ofReal M_tot := ENNReal.ofReal_le_ofReal hs_int_le
    have hliminf_le :
        Filter.liminf (fun m ↦ ∫⁻ t in S, u_m m t ∂E.μ) atTop ≤ ENNReal.ofReal M_tot := by
      rw [Filter.liminf_eq]
      exact sSup_le fun a ha ↦ let ⟨m, hm⟩ := ha.exists; hm.trans (hrhs_bdd m)
    rw [hlhs_top] at hfatou
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (hfatou.trans hliminf_le))
  have hpStar_pr : pStar ∈ PriceSimplex ℓ := ⟨hpStar_cons, hpStar_pos, hpStar_sum⟩
  obtain ⟨k₀, hk₀_lt⟩ := ((tendsto_order.mp (tendsto_truncEps_zero ℓ)).2
    (minPrice pStar) (minPrice_pos hpStar_pr)).exists
  have hpStar_k₀ : pStar ∈ truncatedSimplex ℓ k₀ :=
    ⟨hpStar_cons, fun h ↦ hk₀_lt.le.trans (minPrice_le pStar h), hpStar_sum⟩
  have hmin_lim : Tendsto (fun m ↦ minPrice (pSeq (ψ m))) atTop (𝓝 (minPrice pStar)) :=
    (continuous_minPrice.tendsto pStar).comp hp_lim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hmin_lim).1 (truncEps ℓ k₀) hk₀_lt)
  have hp_sub_k₀ : ∀ r, pSeq (ψ (r + M₀)) ∈ truncatedSimplex ℓ k₀ := fun r ↦
    ⟨(hp_trunc (ψ (r + M₀))).1,
      fun h ↦ (hM₀ (r + M₀) (Nat.le_add_left M₀ r)).le.trans (minPrice_le _ h),
      (hp_trunc (ψ (r + M₀))).2.2⟩
  have hzStar_ED : zStar ∈ excessDemandSet E ω pStar :=
    mem_excessDemandSet_of_tendsto_truncatedSimplex E hA1 hA2 ω k₀ hp_sub_k₀ hpStar_k₀
      (fun r ↦ hz_ED (ψ (r + M₀)))
      (hp_lim.comp (tendsto_add_atTop_nat M₀)) (hz_lim.comp (tendsto_add_atTop_nat M₀))
  have hpzStar0 : inner ℝ pStar zStar = 0 :=
    inner_eq_zero_of_mem_excessDemandSet E hA3 ω hpStar_pr hzStar_ED
  have hzStar_zero : zStar = 0 := by
    have hneg_cons : -zStar ∈ ConsumptionSet ℓ := fun h ↦ neg_nonneg.mpr (hzStar_nonpos h)
    have hneg_inner : inner ℝ pStar (-zStar) ≤ 0 := by rw [inner_neg_right, hpzStar0, neg_zero]
    exact neg_eq_zero.mp
      (eq_zero_of_mem_consumptionSet_of_inner_nonpos hpStar_pos hneg_cons hneg_inner)
  rw [hzStar_zero] at hzStar_ED
  have haBar_mem : aBar ∈ MeasureTheory.aumannIntegral E.μ (fun t ↦ E.demandSet t ω pStar) := by
    rw [← MeasureTheory.aeAumannIntegral_eq_aumannIntegral_of_nonempty
      (fun t ↦ E.demandSet_nonempty hA2 t ω hpStar_pr)]
    simpa [aBar] using mem_excessDemandSet_iff.mp hzStar_ED
  obtain ⟨g, ⟨hg_int, hg_mem⟩, hg_int_eq⟩ := MeasureTheory.mem_aumannIntegral_iff.mp haBar_mem
  exact ⟨g, pStar, hpStar_pr, fun t ↦ (hg_mem t).1.1, hg_int, hg_int_eq,
    Eventually.of_forall hg_mem⟩

/-- Every deterministic slice Walrasian equilibrium $(g, p)$ in state $\omega$ has $p \in \Delta$
and $\int_T a(\cdot, \omega)\,d\mu \in \int_T^{\mathrm{ae}} C^X(\cdot, \omega, p)\,d\mu$. -/
theorem IsDeterministicWalrasianEquilibrium.integral_endowment_mem_aeAumannIntegral_preferredSet
    {E : DifferentialInfoEconomy T Ω ℓ} {ω : Ω} {g : T → CommoditySpace ℓ}
    {p : CommoditySpace ℓ} [NeZero ℓ]
    (heq : E.IsDeterministicWalrasianEquilibrium ω g p) :
    p ∈ PriceSimplex ℓ ∧
      (∫ t, E.endowment t ω ∂E.μ) ∈
        MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.preferredSet t ω p) := by
  rcases heq with ⟨hp, _, hg_int, hg_eq, hg_mem⟩
  refine ⟨hp, g, ⟨hg_int, ?_⟩, hg_eq⟩
  filter_upwards [hg_mem] with t ht
  exact ((E.demandSet_eq_budgetSet_inter_preferredSet t ω hp).subset ht).2

/-- Under $({\bf A}_1)$–$({\bf A}_4)$, for every state $\omega \in \Omega$, there exists a price
vector $p \in \Delta$ such that the aggregate initial endowment $\int_T a(\cdot, \omega)\,d\mu$
belongs to $\int_T^{\mathrm{ae}} C^X(\cdot, \omega, p)\,d\mu$. -/
theorem exists_priceSimplex_integral_endowment_mem_aeAumannIntegral_preferredSet [NeZero ℓ]
    (E : DifferentialInfoEconomy T Ω ℓ) (hA1 : E.AssumptionA1) (hA2 : E.AssumptionA2)
    (hA3 : E.AssumptionA3) (hA4 : E.AssumptionA4) (ω : Ω) :
    ∃ p ∈ PriceSimplex ℓ,
      (∫ t, E.endowment t ω ∂E.μ) ∈
        MeasureTheory.aeAumannIntegral E.μ (fun t ↦ E.preferredSet t ω p) := by
  obtain ⟨_, p, heq⟩ := E.exists_deterministicWalrasianEquilibrium hA1 hA2 hA3 hA4 ω
  exact ⟨p, heq.integral_endowment_mem_aeAumannIntegral_preferredSet⟩

end EquilibriumExistence

end DifferentialInfoEconomy

export DifferentialInfoEconomy (isEffrosMeasurable_demandSet seqSetLimsup_demandSet_subset
  exists_deterministicWalrasianEquilibrium
  exists_priceSimplex_integral_endowment_mem_aeAumannIntegral_preferredSet)

namespace IsDeterministicWalrasianEquilibrium

export DifferentialInfoEconomy.IsDeterministicWalrasianEquilibrium
  (integral_endowment_mem_aeAumannIntegral_preferredSet)

end IsDeterministicWalrasianEquilibrium

end Papers.arxiv_1211_0047
